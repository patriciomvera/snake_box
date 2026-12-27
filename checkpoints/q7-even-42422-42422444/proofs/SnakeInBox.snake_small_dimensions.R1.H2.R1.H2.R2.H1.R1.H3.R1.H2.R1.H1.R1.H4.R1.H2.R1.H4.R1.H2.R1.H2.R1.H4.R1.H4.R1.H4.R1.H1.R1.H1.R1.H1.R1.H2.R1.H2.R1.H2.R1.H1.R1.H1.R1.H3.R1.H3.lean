import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 127557309071428) (lf 90117)) (node (lf 6375858207) (lf 1116998268757737483) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 954868679756480564) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564941984) (lf 747674509863337996) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9731907717) (lf 3506545) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 981870486713860124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 9150639002936354357302) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407546245323) (lf 8781541973183208931348) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 100059182333963) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 1008900880973791272) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (node (lf 16712007864) (lf 101165405241370) (lf 16712007864) (lf 16712007864))) (node (node (lf 12416458889) (lf 136348502523956) (lf 12416458889) (lf 12416458889)) (node (lf 100617327796375) (lf 981879282806980652) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 747672310840082440) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 891803991590617126) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884652048) (lf 1117002666804314123) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953868501719538221060) (lf 1117004865827602484) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772442819) (lf 101164465717260) (lf 15772442819) (lf 15772442819))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 900805692213329948) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 8486457139288823463994) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 7231916392896497319958) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 123154631229480) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 864791188308672552) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 9150621008329054142554) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105593) (lf 999900283084193824) (lf 2105593) (lf 2105593))) (node (node (lf 120407194837147) (lf 954863185889493046) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 7379562415175108132908) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867162) (lf 936856483759947784) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162407) (lf 1044946175633473578) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624773776) (lf 1035944469373550603) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295801989) (lf 7822257256844736544822) (lf 14295801989) (lf 14295801989)) (node (lf 65428391780423) (lf 936833394820726804) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7527046286980976582794) (lf 85770967089180) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 7822257242551085383708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 8043699256020504772672) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 24696963120) (lf 7305631313796454940698) (lf 24696963120) (lf 24696963120))) (node (node (lf 46732801122309) (lf 954857684640038923) (lf 46732801122309) (lf 46732801122309)) (node (lf 864788446912544912) (lf 981890277923356712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 909823889604427824) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 936845490522554404) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635340) (lf 864793387331960843) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211743) (lf 9150503889449974857772) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034767) (lf 7305577262904345001996) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457325) (lf 891809489148756016) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8338730055520019054755) (lf 1117015860944044039) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9150485880549023481910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071984270166999238) (lf 828759098391920660) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1695889) (lf 1008892084880637959) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 9150503880653881835548) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 9150620994035402981440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 747682206444732442) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 105562176487476) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 981901273039798312) (lf 12550824099) (lf 12550824099)) (node (lf 14967005335) (lf 936831194992132104) (lf 14967005335) (lf 14967005335)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 6936696433977169445004) (lf 1116994971498381370) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288670369) (lf 864791188308672564) (lf 106115288670369) (lf 106115288670369)) (node (lf 1827023) (lf 936833394283855884) (lf 1827023) (lf 1827023)) (node (lf 3440955) (lf 122059750834270) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 127557309087814) (lf 155655)) (node (lf 10671579287) (lf 954873081225707592) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1053947873035026484) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 765688908372852748) (lf 7181492323) (lf 7181492323))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 819750800901554310) (lf 774704901304713244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044945627757707400) (lf 8265006138411358617658) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407411765419) (lf 127557308678164) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 105562444922920) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 100059182432296) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 9150639015030982262860) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105565) (lf 936856484967907354) (lf 2105565) (lf 2105565))) (node (node (lf 101165137297544) (lf 837769590141796363) (lf 101165137297544) (lf 101165137297544)) (node (lf 101167352037526) (lf 7084369473998944649260) (lf 101167352037526) (lf 101167352037526)) (node (lf 1558297154224275482) (lf 828759097586614280) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 828759099868315690) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 1008918476045942860) (lf 12953329823) (lf 12953329823)) (node (lf 13490495683) (lf 1053958868151468084) (lf 13490495683) (lf 13490495683)) (node (lf 15235326117) (lf 936856484028383244) (lf 15235326117) (lf 15235326117))) (node (node (lf 81000834017453136196747268) (lf 3473789) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58827831861283) (lf 1035913683047710748) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509461699) (lf 8486511182484352008250) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449960495) (lf 127553415659542) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 136347495235595) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 981884780365135912) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 9150639029324633423974) (lf 5704933395) (lf 5704933395)) (node (lf 17249018049) (lf 891800693055733792) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 8265006130714777223212) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305051) (lf 127557308579848) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 909828291610361904) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 3422855203) (lf 1117009264881107028) (lf 3422855203) (lf 3422855203)) (node (lf 12027628456416746422278) (lf 7379562420672666271798) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13208364209366475784230) (lf 828750302298767380) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 385041) (lf 819740903416971292) (lf 385041) (lf 385041)) (node (lf 8633913991695749628042) (lf 7379562406379015110684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323595) (lf 8043735284817523802176) (lf 130306155323595) (lf 130306155323595)) (node (lf 958563) (lf 1044923084815204378) (lf 958563) (lf 958563))) (node (node (lf 14295408787) (lf 1008900880973791243) (lf 14295408787) (lf 14295408787)) (node (lf 105564995960976) (lf 1116998268757737512) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308436063486623764) (lf 13960151157) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 101166076330020) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 954865384644313146) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893935505438) (lf 8634031084182186917932) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1576312652513787934) (lf 8191020978444014092300) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3375413) (lf 1071984266475061296) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 29140078370853) (lf 1053968763756265483) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 8043735279319965663286) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071983720075411622) (lf 101165002375188) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 1035913685531148316) (lf 1302663) (lf 1302663)) (node (lf 103915728511141) (lf 8265123215508996046876) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 8043735289215570313288) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 765696603209416730) (lf 958517) (lf 958517))) (node (node (lf 100615985488019) (lf 116557292929076) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387172460461703188) (lf 1008926169741606952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14899888278) (lf 828747002958528520) (lf 14899888278) (lf 14899888278)) (node (lf 3178773) (lf 101166210334758) (lf 3178773) (lf 3178773))) (node (node (lf 8117414155484147122316) (lf 954868679756480519) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620096901280) (lf 981884780365135924) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 193520556818520) (lf 6125039685380314759180) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162431) (lf 127558248497246) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 15570960472) (lf 286739)) (node (lf 1318945) (lf 1008916274136809479) (lf 1318945) (lf 1318945)) (node (lf 42336097181763) (lf 981894675969933364) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181459491) (lf 7231916387398939181068) (lf 7181459491) (lf 7181459491))) (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 8043555121041219354652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 8043681238323460374586) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071986469458493610) (lf 6272586621870053474326) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940553) (lf 109960491499560) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 112155286732840) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 8486511196778003169364) (lf 114912724066449) (lf 114912724066449)) (node (lf 1810621) (lf 6272631663363885400096) (lf 1810621) (lf 1810621))) (node (node (lf 50029859676187) (lf 900819985864507399) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 8043600165833586163756) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 792708307113869320) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 1044931881982099498) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 12953329821) (lf 1117004865827602443) (lf 12953329821) (lf 12953329821)) (node (lf 117111747322053) (lf 1117012562409111604) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906414757) (lf 936831195797438484) (lf 15906414757) (lf 15906414757))) (node (node (lf 112711552868493) (lf 100064886702087) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 7379517370382741323804) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 9150639005135377612858) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994831) (lf 127557308694550) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013756563) (lf 819749693805658123) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 900822184887795752) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 114358605488140) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 828753601907441700) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 1035927976698888203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 7822320301741961707564) (lf 12685107357) (lf 12685107357)) (node (lf 15101305045) (lf 5903624713299868942348) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 882802288551772208) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 1035947767908483083) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 8265006136212335362102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643271) (lf 6493992585651732906004) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647179) (lf 864776899690758172) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 9150539929242110165056) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 828752501724708890) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 1116987274648551468) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 1008916274136809512) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 5682227753418909384712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 114360215863332) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 981886982677020730) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356162593) (lf 8634058105779951190060) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843423) (lf 6051225687487578062860) (lf 1843423) (lf 1843423)) (node (lf 3506485) (lf 127556503666756) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3506539) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 1117021359777448042) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614661) (lf 9150539923744552026166) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016073) (lf 127555698065428) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695903) (lf 1116978477548142603) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 9150593952646429409308) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8265123239698251857992) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 765696604954247194) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 119852807651339) (lf 10134659209) (lf 10134659209)) (node (lf 34638307680279) (lf 1117015860944044072) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332425) (lf 936836692550352904) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 114361558679590) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 981890277923356683) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1116992771199516724) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 936836692818788364) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 114362765885502) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 53328528777233) (lf 1035937872303685643) (lf 53328528777233) (lf 53328528777233)) (node (lf 42336097181701) (lf 1117002666804314164) (lf 42336097181701) (lf 42336097181701)) (node (lf 1859747) (lf 882806691430170636) (lf 1859747) (lf 1859747))) (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 9150359765465805717532) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 8265060181606887161914) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726093) (lf 6272631657866327261206) (lf 15906726093) (lf 15906726093))) (node (node (lf 7674638256168252833928) (lf 116557561364520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 126450682724392) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 9150639019429028773972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2097390) (lf 891813892027105312) (lf 2097390) (lf 2097390))) (node (node (lf 85231410240267290920763402) (lf 918834388602028086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 7379535393577343860780) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 114361558433800) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 101166478983210) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 981901276328181844) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495621) (lf 1117019159478976564) (lf 13490495621) (lf 13490495621)) (node (lf 129757540286628) (lf 6272586620770541846548) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 112711552966797) (lf 85764591550475) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 8633895967397272535068) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 6125039693076896153626) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 864785695783780396) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288670225) (lf 1116994970222805032) (lf 3288670225) (lf 3288670225)) (node (lf 1728707) (lf 101166210785318) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 765702100767555620) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 1116992771199516679) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 9150485875051465343020) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 6493920523659648335884) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 882802289893998640) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 1117012563684425818) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 7822320307239519846454) (lf 15503794375) (lf 15503794375)) (node (lf 128108608413863) (lf 747678907909849108) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 954848892238331932) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458380) (lf 8043681221830785957916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323533) (lf 9150566950839874437184) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 1252017190627065862) (lf 100059182432267) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3959840787) (lf 954875276826345512) (lf 3959840787) (lf 3959840787)) (node (lf 117112082825364) (lf 6493920521460625080328) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244301) (lf 765703200279183398) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 1053944574500093963) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 9150593961442522431532) (lf 175926222913568) (lf 175926222913568)) (node (lf 1827035) (lf 828747003226963980) (lf 1827035) (lf 1827035)) (node (lf 3424567) (lf 127556637884486) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205138888510980100) (lf 3408241) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540153895) (lf 837755296490520604) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614601) (lf 8486511180285328752694) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630363545429098570) (lf 936856484565254164) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 9060122664) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 837764092583575592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 8634085142770878251080) (lf 14966989007) (lf 14966989007)) (node (lf 206716307144792) (lf 101165405028378) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12416376969) (lf 126453166161972) (lf 12416376969) (lf 12416376969)) (node (lf 11437512784544503578646) (lf 864785690750517292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054346960968) (lf 1044925282630533128) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3293463) (lf 1071957877524906022) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 1035933474257109003) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 1008908577555300404) (lf 6644392003) (lf 6644392003)) (node (lf 123709890896033) (lf 738667308863750156) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473729) (lf 936857587298123844) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 1071971073677705284) (lf 155653)) (node (lf 10805829787) (lf 1116998270033264704) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 981890277923356724) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564843680) (lf 828755799320117260) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 13490004101) (lf 3539313) (lf 13490004101) (lf 13490004101)) (node (lf 100617059360931) (lf 1008892084880736284) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107132035209) (lf 7379562422871689527354) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407546245291) (lf 936859783100186644) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3288604689) (lf 100064886702120) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 1035922479140667432) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 9150566957436944203852) (lf 14966972615) (lf 14966972615)) (node (lf 140754200363192) (lf 127555698114586) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 828750302433935496) (lf 136347495333899) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101167352135846) (lf 1008900880973856812) (lf 101167352135846) (lf 101167352135846)) (node (lf 52232909840411) (lf 1044926382142177288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 114360350081062) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516225552) (lf 954875280248963148) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953868503918561476612) (lf 981901273039798324) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442787) (lf 127555697999884) (lf 15772442787) (lf 15772442787))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841543503907) (lf 954848888547082268) (lf 25841543503907) (lf 25841543503907)) (node (lf 120410282221763) (lf 9150539925943575281722) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 792716003695263766) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 126450682626059) (lf 1812127763) (lf 1812127763)) (node (lf 1071953480082866342) (lf 900819985864507432) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728595) (lf 9150639022727563657306) (lf 1728595) (lf 1728595)) (node (lf 2105569) (lf 127555698163744) (lf 2105569) (lf 2105569))) (node (node (lf 102814874558611) (lf 981884783385329718) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366643826858) (lf 7527136367765052981292) (lf 103366643826858) (lf 103366643826858)) (node (lf 999920078253801626) (lf 936857583271591944) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 127557308858410) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 1053958870097805396) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 8043618185729653817398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 693635712381304852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980775231620) (lf 85765396856843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 8043618171436002656284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 182524098150412) (lf 8265060184905422045248) (lf 182524098150412) (lf 182524098150412)) (node (lf 24696963120) (lf 7453205266386399789082) (lf 24696963120) (lf 24696963120))) (node (node (lf 10182836931262867980292) (lf 954857688331354156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105564995961004) (lf 1008911876090232872) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972369429) (lf 114361021407280) (lf 48933972369429) (lf 48933972369429)) (node (lf 3482023) (lf 1044931881579446308) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 864793392365174842) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 8043735273822407524396) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034719) (lf 7453151215494289850380) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522861) (lf 114361021169712) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 1117015861950873696) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7822338321638029361206) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999206) (lf 792714902438805524) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1302667) (lf 1008892084880637963) (lf 1302667) (lf 1302667)) (node (lf 130304007577771) (lf 8265096193911231774748) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 9150639008433912496192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15168323762) (lf 1044926383350136858) (lf 15168323762) (lf 15168323762))) (node (node (lf 1237139) (lf 105557411659787) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 1008922871206674472) (lf 12550824083) (lf 12550824083)) (node (lf 14161600663) (lf 5903651732698609958920) (lf 14161600663) (lf 14161600663)) (node (lf 3260687) (lf 936845490656772134) (lf 3260687) (lf 3260687))) (node (node (lf 8117288054694580748428) (lf 900825487650652224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197695665) (lf 900819985864507444) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 693631314334793740) (lf 1826975) (lf 1826975)) (node (lf 3473723) (lf 15570960568) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 1071965570348023878) (lf 155659)) (node (lf 14966579355) (lf 954873077803057163) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1116998268757737524) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 1044928581433901068) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 1035923583015338118) (lf 6715389547731715719196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249747592) (lf 9150449853951027707962) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 129207851638955) (lf 1071971070456479764) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940557) (lf 109955994943495) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 102258474123304) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 8265123246295321624660) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105533) (lf 7453376403172240179226) (lf 2105533) (lf 2105533))) (node (node (lf 101165808402568) (lf 837769595577647158) (lf 101165808402568) (lf 101165808402568)) (node (lf 100617260679318) (lf 7379517379178834346028) (lf 100617260679318) (lf 100617260679318)) (node (lf 1558297154224209946) (lf 7231916385199915925512) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 792726997066711082) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 15100813471) (lf 1035940071326973963) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 1117009263874179124) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906709701) (lf 936857583540027404) (lf 15906709701) (lf 15906709701))) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 90067113590792198824411146) (lf 1053928081825628188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 8634085135074296856634) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833839) (lf 936856484699471894) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 136348770959400) (lf 14161191059) (lf 14161191059)) (node (lf 3288719401) (lf 1008906378532012072) (lf 3288719401) (lf 3288719401)) (node (lf 6107586627) (lf 666609718516678668) (lf 6107586627) (lf 6107586627)) (node (lf 17248821441) (lf 1044943975939096608) (lf 17248821441) (lf 17248821441))) (node (node (lf 6862900449933387776138) (lf 1008906378532012043) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816283967642) (lf 8486367059599694495788) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853205) (lf 1071984263790706696) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 114361558761520) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 6644080675) (lf 1117009263874179083) (lf 6644080675) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 7527136373262611120182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 720657308400746516) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647185) (lf 837755301658050588) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 7822284264148849655836) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 8265096213702441074752) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 6125057707475405668378) (lf 958547) (lf 958547))) (node (node (lf 117108525670547) (lf 1008900883859898412) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564995944592) (lf 918844280247222312) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308434414017740820) (lf 114362766237770) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 127555698196516) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638235) (lf 954865381221548043) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893667069982) (lf 9150539918246993887276) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312102422429726) (lf 1044916486805815308) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3391797) (lf 12348751934) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 29140078338053) (lf 1117019159478976519) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 8265096208204882935862) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 909828289731313684) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433735) (lf 1053928084040663068) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 8486484144393913319452) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8265096218100487585864) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7305676349792728727578) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 116553870114827) (lf 12282159251) (lf 12282159251)) (node (lf 11363716796102272647188) (lf 1035947767908483112) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14094483606) (lf 936833394015420424) (lf 14094483606) (lf 14094483606)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615890572) (lf 954868683179196480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620096835744) (lf 1008906378532012084) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1585320401457315872) (lf 6272613637970259607564) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244351) (lf 130857454469230) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 130855843250264) (lf 548883)) (node (lf 35736342749213) (lf 1008916276754251848) (lf 35736342749213) (lf 35736342749213)) (node (lf 46734143692867) (lf 1008916274136809524) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892579) (lf 792710506137124876) (lf 1892579) (lf 1892579))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 26940786663461) (lf 8264916049926136627228) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 8265042167208377647162) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062978719843958954) (lf 828747003898052630) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879587985) (lf 112159514787880) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 116553870114856) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 8634085149367948017748) (lf 123709085556881) (lf 123709085556881)) (node (lf 140753327849660) (lf 828753601639006240) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 50029725442067) (lf 900819990092513334) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711688377) (lf 8264961094718503436332) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 1044931879700398088) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 101166478770218) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (node (lf 15100813469) (lf 1117004867103031372) (lf 15100813469) (lf 15100813469)) (node (lf 13758963909) (lf 1035951066443415604) (lf 13758963909) (lf 13758963909)) (node (lf 129757943185604) (lf 1044917586854330388) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 95118293049477) (lf 102263909990407) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 7822239228152575868956) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 7527172407557188288576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994799) (lf 127553415872534) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 819749699509993516) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 954865381221548072) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 765696606900404250) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 1044926384021225508) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 1035927979182309430) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 8043681230626878980140) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 96762929332272) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 1053962168901124186) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 8633941017687197483062) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108608643239) (lf 936838892378947604) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 900805696709787676) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 8633941003393546321948) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 8265123235300205346880) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 7453223280784909303834) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 1116987273641295883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187603) (lf 1035937872303685672) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 5903588682303826657288) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 1071984265669754916) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 1008908580441292858) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 9150566939844758159404) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 6125012663782550487052) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 1071964475802632260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 774704900767809564) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147973) (lf 8265123229802647207990) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 114359141908500) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 8486484168583169130568) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 7231916395095520575514) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416376981) (lf 119856096297012) (lf 12416376981) (lf 12416376981)) (node (lf 34638307581975) (lf 1117019159478976552) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 6272631650169745866760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 101166210547750) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 981890281211904064) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 864793387331960884) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 1044923083875680268) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 13959364670) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 53330676293661) (lf 1053952273296474184) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128261) (lf 954875276826345524) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772475619) (lf 891813890684928012) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 1333091880732508196) (lf 819740897712701468) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99739700883462732043010058) (lf 9150503897146556252218) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 828753600967917590) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 119852807553035) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 128649974415400) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 8486511200076538052698) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2097374) (lf 909828290536620064) (lf 2097374) (lf 2097374))) (node (node (lf 85232590831888008332066826) (lf 918834388870463542) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 8043618180232095678508) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 127555697967112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 127555698245674) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3342681) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 1008922873824018516) (lf 12953329809) (lf 12953329809)) (node (lf 14295867589) (lf 1117021358502264884) (lf 14295867589) (lf 14295867589)) (node (lf 129757942939812) (lf 6493947549655459119124) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 6346382602072256233604) (lf 85771235426332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 9150404801462079504412) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 8486403099391829803072) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 6272613645666841002010) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122323) (lf 900814488306286603) (lf 46732801122323) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 900825483422728232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 114360350318630) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 1044928583044513828) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1116992772206690358) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 7822338316140471222316) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832738461) (lf 828743704692031500) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 8781532981377116962864) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 1035951068658057312) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 8043681236124437119030) (lf 13893165251) (lf 13893165251)) (node (lf 131407143526567) (lf 6494019607249497178132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 981870489734168604) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 8265042150715703230492) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 8486511185782886891584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13651122103079349665842) (lf 7231871359099246788634) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1252030384766599174) (lf 100064886702132) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12550856883) (lf 981896874993221672) (lf 12550856883) (lf 12550856883)) (node (lf 990909030104334484) (lf 936830095480487944) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260685) (lf 7453250308979743342630) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 1053944576715079738) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171377) (lf 9150620983040286703660) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070879) (lf 693631312589963276) (lf 14967070879) (lf 14967070879)) (node (lf 3522871) (lf 114362766786634) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3441009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 864776894657396764) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 8634085132875273601078) (lf 128106595147913) (lf 128106595147913)) (node (lf 1630363545429098538) (lf 8781532965983954173972) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 3489988619) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 900814488306286632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 9150593976835685220424) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185273) (lf 891813891624452122) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805747849) (lf 128649974415371) (lf 10805747849) (lf 10805747849)) (node (lf 11437512780695877238806) (lf 900814488306352172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248486494280) (lf 6272640657369000624136) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326231) (lf 91265371193382) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 1035933476740448320) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1116994970222805044) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 1044925282898968588) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506497) (lf 936859786321412164) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 1071964470836396100) (lf 286725)) (node (lf 10805829783) (lf 918844284475113544) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 1008911876090232884) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214430625952) (lf 765688906628022284) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 13490069641) (lf 3359091) (lf 13490069641) (lf 13490069641)) (node (lf 127005875298467) (lf 1035913683047612444) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249747652) (lf 7822284280641524072506) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407411962059) (lf 8781559987581718446100) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9731940489) (lf 102263909990440) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 1053936877918584872) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9150593979034708475980) (lf 16040714439) (lf 16040714439)) (node (lf 3113076) (lf 909811792090742810) (lf 3113076) (lf 3113076))) (node (node (lf 87970997764232) (lf 136348770959412) (lf 87970997764232) (lf 87970997764232)) (node (lf 101167352135830) (lf 1053936877918650412) (lf 101167352135830) (lf 101167352135830)) (node (lf 50033349713947) (lf 6494019600652427411464) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 127554489614374) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3440973) (lf 1335431) (lf 1335431)) (node (lf 10805829789) (lf 981896878013235276) (lf 10805829789) (lf 10805829789)) (node (lf 11953868503918762827780) (lf 1008922871206674484) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15638225093) (lf 1071957875780075532) (lf 15638225093) (lf 15638225093))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 981870486713958428) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206375243971) (lf 8265123232001670463546) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 1044931880639922198) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 128652189450280) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 918834384642424872) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 2105537) (lf 936856485370560544) (lf 2105537) (lf 2105537))) (node (node (lf 120407060603027) (lf 981884780365135883) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366643826842) (lf 7822284272944942678060) (lf 103366643826842) (lf 103366643826842)) (node (lf 990912328639266970) (lf 114358336815112) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227943) (lf 127554758049834) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 1053958870366240852) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 6125039689778361270292) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 139275) (lf 85771235524636) (lf 139275) (lf 139275)) (node (lf 8633913991695816810634) (lf 8264979100320919928860) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082885) (lf 8486421113790339317824) (lf 114912724082885) (lf 114912724082885)) (node (lf 24696963120) (lf 936836693758312474) (lf 24696963120) (lf 24696963120))) (node (node (lf 10182981046450943836164) (lf 981879282806915083) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318457409680) (lf 1035933474257109032) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 96764875702320) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 101166076117028) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305586188) (lf 900822189384204346) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576148511) (lf 8265096202707324796972) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 936830095748923404) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 127557308907568) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 29139809902627) (lf 1117015860944044043) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 8265060179407863906358) (lf 48933166964805) (lf 48933166964805)) (node (lf 1044962122311188646) (lf 936845489448812564) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 8486457122796149047324) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 8265060189303468556360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991349) (lf 6494019610548032061466) (lf 991349) (lf 991349))) (node (node (lf 1302679) (lf 105562444922932) (lf 1302679) (lf 1302679)) (node (lf 837769598262853778) (lf 1053958868151468072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14966907031) (lf 6125012661583527231496) (lf 14966907031) (lf 14966907031)) (node (lf 3293455) (lf 792724799788285990) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615939732) (lf 918839882200645643) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197630113) (lf 918834384642424884) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 1044919785340747788) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 130855843856494) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 999913480042299466) (lf 286731)) (node (lf 14966579351) (lf 981894675969933323) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 918844280247222324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024035) (lf 828759097855049740) (lf 6913024035) (lf 6913024035))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 1035927981061849222) (lf 7084324429206577840156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249731208) (lf 7527172404258653405242) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071986469458690250) (lf 1071938082557329428) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805715081) (lf 109960223064104) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 105557411659816) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 8486484175180238897236) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941725) (lf 936859783502839834) (lf 1941725) (lf 1941725))) (node (node (lf 101165808386184) (lf 864791188308672523) (lf 101165808386184) (lf 101165808386184)) (node (lf 12953526455) (lf 7527091331768779194412) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 7305703361494888349704) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473693) (lf 7305703380186586021930) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 123708011454623) (lf 1053954470104891403) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931139) (lf 1008926169741606964) (lf 13758931139) (lf 13758931139)) (node (lf 15906709669) (lf 114358605250572) (lf 15906709669) (lf 15906709669))) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 1116978477548339228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 9150593969139103825978) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 1044942875756363798) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 94561490010123) (lf 10403111059) (lf 10403111059)) (node (lf 4362477615) (lf 1035927976698888232) (lf 4362477615) (lf 4362477615)) (node (lf 6107586579) (lf 747674511809495052) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 127557308776480) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 1008906381418037302) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 8633941012189639344172) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 5534689831825006821388) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 101166881636400) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 1117009265149542484) (lf 2886000675) (lf 2886000675)) (node (lf 12027736542807803314182) (lf 7822284278442500816950) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13208400242012120989734) (lf 936836693355659284) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 253963) (lf 837755301926486044) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 8043645193033766928412) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 8486457142587358347328) (lf 121509793849541) (lf 121509793849541)) (node (lf 958515) (lf 6272631660065350516762) (lf 958515) (lf 958515))) (node (node (lf 10537312389) (lf 1035922479140667403) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 954873077803057192) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 13959602264) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 936856485638996004) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 954865384912748602) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 8265123224305089069100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321435) (lf 8781316788803793485836) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 15570763838) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 1117019159478976523) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061188665412) (lf 8486457137089800208438) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15638257865) (lf 114361558532116) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695879) (lf 1116978477548142599) (lf 1695879) (lf 1695879)) (node (lf 130304007577765) (lf 9150566931048665137180) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 8634031099575349706824) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7453250302382673575962) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 116557561364532) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460461588500) (lf 1053962166686400552) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14899789974) (lf 6272613635771236352008) (lf 14899789974) (lf 14899789974)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 954868679756480523) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1035927976698888244) (lf 1597507) (lf 1597507)) (node (lf 193520556818464) (lf 828750301761896460) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277119) (lf 114362363183166) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 130857454665838) (lf 548899)) (node (lf 53328528793629) (lf 1008916274136809483) (lf 53328528793629) (lf 53328528793629)) (node (lf 46734412128323) (lf 1035937872303685684) (lf 46734412128323) (lf 46734412128323)) (node (lf 1925347) (lf 1044931879968833548) (lf 1925347) (lf 1925347))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 22542605918217) (lf 8486276978811053899804) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174300739) (lf 8633977048683239768122) (lf 58829174300739) (lf 58829174300739)) (node (lf 1071985919098699946) (lf 7453178242589612261398) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14027071633) (lf 116557292929064) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 119852807651368) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 9150593983432754987092) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248936159) (lf 747685504979615776) (lf 17248936159) (lf 17248936159))) (node (node (lf 50031738724379) (lf 900819985864507403) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261814) (lf 8633895976193365557292) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 891813890416492552) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 909828291207708714) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 981901276059746388) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295834821) (lf 1053965465221333044) (lf 14295834821) (lf 14295834821)) (node (lf 129757943185572) (lf 5903651739295679725588) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 112710479093893) (lf 116557561364487) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 8043600157037493141532) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 7822320312737077985344) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 1071984264730230806) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 864785690750451719) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 981886979388424232) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 909811794976522266) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 6494019616045590200356) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1053942375476805643) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 8265042159511796252716) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 6124985642184786214924) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 7305793455477668479024) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 1117012562409111559) (lf 15235063971) (lf 15235063971)) (node (lf 13490512067) (lf 9150449851752004452406) (lf 13490512067) (lf 13490512067)) (node (lf 131407277777095) (lf 828753600833699860) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 954848891969896476) (lf 647215) (lf 647215)) (node (lf 11068262641749675245580) (lf 9150449837458353291292) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 8486484164185122619456) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 738675007189975066) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1116987274916986924) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1053952271081603112) (lf 3959873587) (lf 3959873587)) (node (lf 120960574963908) (lf 6272523563778688778248) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178765) (lf 6494019617145101828134) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1035930175722176523) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028256) (lf 8486511174787770613804) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 6272586616372495335436) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 114362498351174) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 40134926016521) (lf 40134926016521)) (node (lf 94569074278532) (lf 85765396955164) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514274869385) (lf 8486484158687564480566) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 81369766543380) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 94560953106443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 9150638988642703196188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 8634058121173113978952) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161204) (lf 7453277323980437848090) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805764233) (lf 123154631229492) (lf 10805764233) (lf 10805764233)) (node (lf 65425170161687) (lf 1117021358502264872) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865737) (lf 828752500516749320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 1008911876090232843) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 900822184887795764) (lf 6644359235) (lf 6644359235)) (node (lf 123710025113761) (lf 6272631652368769122316) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 15570960446) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 1117002666804314119) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926090784102505085681668) (lf 981896874993221684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 909828289194442764) (lf 15504007363) (lf 15504007363))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 1333088032240467976) (lf 837755296490618908) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291179273090748661770) (lf 8043735281518988918842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941709) (lf 828755799991205910) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 119856096297000) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 136347495333928) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 8634085152666482901082) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17181819102) (lf 114361558630432) (lf 17181819102) (lf 17181819102))) (node (node (lf 85232590957989897410068490) (lf 954863185621057590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 8264979109117012951084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 1071957875511640072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 909820588183765034) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 15101075617) (lf 1008922874092453972) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 7084387493895012302902) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 828747003763834900) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 774704900767711243) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 7084387479601361141788) (lf 129205167055019) (lf 129205167055019)) (node (lf 182524098199620) (lf 8633977051981774651456) (lf 182524098199620) (lf 182524098199620)) (node (lf 1076488969238724782) (lf 828750302701420570) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29139004465157) (lf 900814492802809900) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783085) (lf 918839882200645672) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 792727000757698602) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1116992771199516683) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 8265060173910305767468) (lf 35738356244511) (lf 35738356244511)) (node (lf 8265136760400524181660) (lf 666609714825691148) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391789) (lf 7453376415266868084784) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 1035951066443415563) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 8265042165009354391606) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 765693304674533396) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 981870486713761803) (lf 1302673) (lf 1302673)) (node (lf 1351106279510409228) (lf 8486403079600620503068) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8117504253868195217548) (lf 8634085138372831739968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 7453232287984164061210) (lf 1859795) (lf 1859795))) (node (node (lf 1252030385236402182) (lf 102263641554996) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12282388643) (lf 1008918473160097832) (lf 12282388643) (lf 12282388643)) (node (lf 120960574849172) (lf 666607517547266056) (lf 120960574849172) (lf 120960574849172)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 1116994971229945914) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171361) (lf 9150638997438796218412) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070927) (lf 7305604284502109274124) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 127556906319946) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152082650513412) (lf 3457393) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 88858040197222780681601030) (lf 900805692213231644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035269) (lf 9150593966940080570422) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630363545428901930) (lf 936857584076898324) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473613) (lf 9328558120) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 954857684640038952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 9150639012831959007304) (lf 13893198023) (lf 13893198023)) (node (lf 17181909224) (lf 909828290133966874) (lf 17181909224) (lf 17181909224))) (node (node (lf 12416458901) (lf 128652189450292) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 918828887084269612) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297288) (lf 828753600028393480) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162395) (lf 936856485773213734) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 1053947873035026443) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 900825483422728244) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 828753600296828940) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 114362363347012) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 114362497564742) (lf 548869)) (node (lf 14966595743) (lf 954873077803057159) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 1035933474257109044) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683))) (node (node (lf 900799099506311300) (lf 3391859) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127005875364007) (lf 1116978477548240924) (lf 127005875364007) (lf 127005875364007)) (node (lf 936859236700815496) (lf 8043645209526441345082) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411962027) (lf 114359142121492) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 105557411561483) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 1116987273641295912) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 84668301426714) (lf 2105581) (lf 2105581))) (node (node (lf 101165808402580) (lf 837769595309211702) (lf 101165808402580) (lf 101165808402580)) (node (lf 828762948696850582) (lf 1116987273641361452) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1558297154224275530) (lf 765686707604766728) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 1071984265803972646) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 981896874993221643) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853827) (lf 1035944469373550644) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638225061) (lf 76971720032268) (lf 15638225061) (lf 15638225061))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 1008892084880834588) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 9150566947541339553850) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 127555698081814) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 136348502523944) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 954863182198259752) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933443) (lf 9150639026026098540640) (lf 5704933443) (lf 5704933443)) (node (lf 17249018081) (lf 8781532972581023940640) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 981884783653765174) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366643761306) (lf 8043645201829859950636) (lf 103366643761306) (lf 103366643761306)) (node (lf 999919527894007962) (lf 999913475613114376) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 891813893100847152) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 1117009263874179079) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 9150422830154240180278) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219110) (lf 6272613642368306118676) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253969) (lf 819740903148535836) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 9150422815860589019164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301387) (lf 9150503900445091135552) (lf 121510062301387) (lf 121510062301387)) (node (lf 3014704) (lf 720660608680460314) (lf 3014704) (lf 3014704))) (node (node (lf 10537312403) (lf 981879286095626284) (lf 10537312403) (lf 10537312403)) (node (lf 864788446912544912) (lf 1053947873035026472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623812) (lf 127555160940592) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 114361558663204) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 918836587625283642) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 8486457131592242069548) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1576312652513886238) (lf 666609716570521612) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3309873) (lf 1071971072335527984) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 1117015862219309152) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 9150503894947532996662) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166769830) (lf 792714904183635988) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1695883) (lf 1035913683047514123) (lf 1695883) (lf 1695883)) (node (lf 130303739125901) (lf 9150539909450900865052) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 828755800259641370) (lf 958549) (lf 958549))) (node (node (lf 1499287) (lf 112159514787892) (lf 1499287) (lf 1499287)) (node (lf 1387172460461703204) (lf 1117009263874179112) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14899888326) (lf 6272586614173472079880) (lf 14899888326) (lf 14899888326)) (node (lf 3326223) (lf 1044931881713664038) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939724) (lf 918839886428602432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620096901296) (lf 954863182198259764) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 53332690018337) (lf 6051252709085342334988) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 15570763864) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 127557309120586) (lf 548875)) (node (lf 999887088878043286) (lf 981894679258415176) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1613893) (lf 954873077803057204) (lf 1613893) (lf 1613893)) (node (lf 7181459523) (lf 792710504392294412) (lf 7181459523) (lf 7181459523))) (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 1035927981531652230) (lf 7822194192156302082076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 7822320309438543102010) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 6051225692985136201750) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456905) (lf 109955994943499) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 109955995041832) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 9150566961834990714964) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 114359544774682) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 864791193341919286) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 7822239236948668891180) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287405265141786) (lf 936845488643506184) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490077) (lf 7453277332776530870314) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 1053954472319729740) (lf 10805813393) (lf 10805813393)) (node (lf 14295802051) (lf 1035947767908483124) (lf 14295802051) (lf 14295802051)) (node (lf 15637979301) (lf 6493929535256949604372) (lf 15637979301) (lf 15637979301))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 7084369465202851627036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 9150620990736868098106) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943847) (lf 114359276339222) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013723795) (lf 94567328546860) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 1116992771199516712) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 792710508083281932) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 6272640672762163413028) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 1035927978913873974) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 9150449846254446313516) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 5682263784414951669772) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 127555698294832) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 1008926172627337306) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 8043645207327418089526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777123) (lf 6272631656766815633428) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385035) (lf 864776894657298443) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 8265006121918684200988) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 8634031095177303195712) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 6493992588950267789338) (lf 974947) (lf 974947))) (node (node (lf 14295474325) (lf 1053936880133685292) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 981894675969933352) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785989) (lf 5460866824533992112136) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 936857585150640164) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186389) (lf 981886979388424203) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 8486484153190006341676) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 5903651734897633214476) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 114362364133444) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 10773096719422698307588) (lf 1117019160754192486) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1477229061188648968) (lf 8634031089679745056822) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 136904835915977) (lf 101165002588180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433759) (lf 1116978478555529244) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 8486511165991677591580) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 9150539933640156676168) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 936842191316533274) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764245) (lf 119855827861556) (lf 10805764245) (lf 10805764245)) (node (lf 1499191) (lf 1117012562409111592) (lf 1499191) (lf 1499191)) (node (lf 122059885166742) (lf 828750301493461000) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277077) (lf 909828290939273254) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 954868683447631936) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1053942375476805684) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769312) (lf 720652910354235404) (lf 193520556769312) (lf 193520556769312)) (node (lf 3309887) (lf 108857557303358) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 1035937874518523976) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412161093) (lf 1053952271081603124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 101164465504268) (lf 1859779) (lf 1859779))) (node (node (lf 1400971) (lf 3473785) (lf 1400971) (lf 1400971)) (node (lf 26940786663433) (lf 8633850931400998748188) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 9150485882748046737466) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941739) (lf 1044923084546768918) (lf 1941739) (lf 1941739))) (node (node (lf 14027202705) (lf 116553870016523) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 123151745187880) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322191048) (lf 9150621005030519259220) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17181819102) (lf 101165807681568) (lf 17181819102) (lf 17181819102))) (node (node (lf 50031738707987) (lf 900819990360948790) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 9150404810258172526636) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 909828288926007304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 114361558712362) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3227993) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 981901273039798283) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853765) (lf 1117015860944044084) (lf 117111478853765) (lf 117111478853765)) (node (lf 127558517031076) (lf 6125012668180596998164) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 112711552835717) (lf 85770966990876) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 8264961085922410414108) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 8043681241621995257920) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 6051252716781923729434) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 864785690750451723) (lf 1220629) (lf 1220629)) (node (lf 4362477609) (lf 1008908577555300392) (lf 4362477609) (lf 4362477609)) (node (lf 1794259) (lf 792724801734443046) (lf 1794259) (lf 1794259)) (node (lf 3260675) (lf 828755800930730020) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 1053942377691824182) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 8633977040986658373676) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 6272559594774731063308) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 936856486444302384) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 1117012562409111563) (lf 11476983971) (lf 11476983971)) (node (lf 13893181639) (lf 7527172402059630149686) (lf 13893181639) (lf 13893181639)) (node (lf 131407277777063) (lf 936839991890591764) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 954848888546885643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 7822320292945868685340) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510062301325) (lf 8634058116775067467840) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 6272640667264605274138) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 100064618266676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840803) (lf 1117002666804314152) (lf 3959840803) (lf 3959840803)) (node (lf 120960574963860) (lf 5682263782215928414216) (lf 120960574963860) (lf 120960574963860)) (node (lf 3195149) (lf 828755801064947750) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 1035930178205564986) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047604256) (lf 8634085127377715462188) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 6493947545257412608012) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 108863999901766) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 819740897712603164) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 9150566945342316298294) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076604459) (lf 1071938082557116436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 94567328481320) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 819749693805658152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 9150566955237920948296) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 792718202718519322) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416458903) (lf 126450682724363) (lf 12416458903) (lf 12416458903)) (node (lf 11437512784544503578662) (lf 819749693805723692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 936838891573641224) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 127555698212902) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 1008911878976176192) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 954865381221548084) (lf 5570650179) (lf 5570650179)) (node (lf 141302345490593) (lf 828752500785184780) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 130857453862974) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (node (lf 10625612834976808796176) (lf 1117002667811340360) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953832472922519257092) (lf 1008918473160097844) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15504007331) (lf 114361558466572) (lf 15504007331) (lf 15504007331))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 1333091880732508168) (lf 864776894657495068) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99740291233317385855918090) (lf 8265096210403906191418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941677) (lf 7453250300183650320406) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 123154362794024) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 837769590141796392) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 9150593986731289870426) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1949918) (lf 101165807894560) (lf 1949918) (lf 1949918))) (node (node (lf 102815008792731) (lf 954863182198259723) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 9150422824656682041388) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867210) (lf 74772696776712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309861) (lf 936859784576581674) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 1035944471588290644) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758931077) (lf 7379535399074901999670) (lf 13758931077) (lf 13758931077)) (node (lf 61029808365607) (lf 693635710636474388) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7527046280383705464964) (lf 774704907143184412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 7379535384781250838556) (lf 129205167022243) (lf 129205167022243)) (node (lf 182524098199564) (lf 9150485886046581620800) (lf 182524098199564) (lf 182524098199564)) (node (lf 3014766) (lf 720660606935629850) (lf 3014766) (lf 3014766))) (node (node (lf 46732801187861) (lf 954857684640038919) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 954868679756480552) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 114360618754090) (lf 14698569875) (lf 14698569875)) (node (lf 3416479) (lf 792723698531827748) (lf 3416479) (lf 3416479))) (node (node (lf 1279039888305635348) (lf 1116992772475125814) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356211759) (lf 8486421102795223040044) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 936857585955946544) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 1053965467436007520) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 8633977046484216512566) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 765693306419363860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 981870490002604060) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 9150593972437638709312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 936839992293244954) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 102263909990452) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 1117004865827602472) (lf 12282388627) (lf 12282388627)) (node (lf 14967005383) (lf 6272568599774962565128) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 7231916401692590342182) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 1116994970222805003) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557105825) (lf 837769590141796404) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967070879) (lf 7453178237092054122508) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 13960151128) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205152083120300038) (lf 3482023) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 88859811084653856798556166) (lf 954848888546983964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 9150620988537844842550) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630361895557480490) (lf 891794095985967124) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 100064618266664) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 981879282806915112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 8265096220299510841420) (lf 14966972619) (lf 14966972619)) (node (lf 17181909176) (lf 114361558581274) (lf 17181909176) (lf 17181909176))) (node (node (lf 12416360585) (lf 136347495333895) (lf 12416360585) (lf 12416360585)) (node (lf 101717107859607) (lf 954857684640104492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 936839991085285384) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 936857585284857894) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 1053947875249963072) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 918839882200645684) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 7453232280287582666764) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3547567) (lf 999913479639646276) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c604a820b0ee945be0938034a2db0c641a2516b82e215aa3b1c4590ad5035e06b876310e6213c2e25031812e40c28b4c06b00a2021a2c2c5852065459e3b180d6a2cb11ec0435163822e13dc07a4775822e13e407a473d8e7a029a3b7c31b06911d86439876e8e6b018c06b80630ec222343ba873502ad45861e8821ea2bf023c0af515d90161d228adc88322b31ffc3fe83d8a2af12e428d50c5861643128aac11722a1454e406881b913e206a8a8c097062e03d2259c09909651d7603180d70eba22743a4807b000a431a25bc099096d453e037831901e945368838222a1f307e404690f8a29703848a4c0f306891ea61b987a8a1f3048c1b9815e901f035c3b0888d101e43e28a3c039014d45160708348a287035c3b0874d00f51d9e3b380d6a2830b2c1a2415980c6056289fc12502a544f606e80ef06891cd61b7828886eb018c39a437186ea0dc4819513b8eba035a863d0c704fd221e45288870db544e60318295007a01da3e2c74d0f8943d607f8297060a1ea2868c1ed01ba03bc1e583cf06911ea603190f510a21ea413e8011000a434287ac0630ea21de487a47ed90e61fb289bc0dd01de0d2289ad0ed0f011ee642887b8a1bb025c86e4805911a201240ac7f1102944ce3f788510f091cf639e80d6a263094413a475f8ebe035a897c109068144b6883821ea257018c07c80a300f244a63a68758a24f048c0ab42ab87320aaa860c06f2181449604782aaa2470a6c890c7af112d447e19783d8a23b044c1f091168fbf22943ef511b80c603fc0f8821f02ae43b43cb511982260d2288bc319069143a6049810905d643a288ac3190511444e37a88a38e0a224445288a2a2231f3c3d7c87f0f5d430618c90c0907f229441f47dd866e0f4a3a3c7470fb9224e44a88928ecb1d9406b482b914a20aa887c6e906a20da2886c23907d5442e1a883668ed71dac44f874aa21313ec07a51038dd20d4488147b3913a1eca3d2c88d0f49441e3cb874d911a1d32882c06502b1057e032815ea2070d9c84d839ca1f722bc3ee50ab8dd20d9c85586f48eaf227c3ab50338db61c148198884a1d3015c05d47b5811e019c12690fb055a1e8c3d0c89f0f691cf63ae889d0ea91cee40a80d70e7a1d9a397c7a10f521cbc39d8749102643a2880c76101ad1cd606b875d0ec21cbc39a8749101e43a6874807aa1ff223440750fd8f52214440950fb849a09fa87cc64321ef0fcc22850f580ee000c0ab50f380a2415a878c09921df13d407a50eba1d6035a876c88d0ee943ae3ba888d0ec1057e06b87610e6a1dd40af47c78e761f1a874c0070895439e44e8770a1ab019486a50e580ca00f407f90e380ee430e06b90c30e911e0e4398782a19b43343d050e183ee055a86fc89d0f411dfe44f877ea1bb0944164480b913a202a86dc0d70ec21cd44078448a1b31e4c11041af812a06ba86bc0dd0681435609190d381ae1d8439a877502b11dde3bb88730f4d43460ab8077219f1dc4866c89d0e91432e44f876aa0c3026483050c98e761ea2435c8a510d5431e3d480d70e761d920d9c09503654316126827c836704b40d950c3913a1d72860c24f051121f636087438e8621f285fc021006609d2823c053208d22864508704a17b02540d950bb871a059c1ae8384a17315dc83f50b788621f6e2db85548e8b1d143ed509ba1361f7285ac25904b61b8a337c66f0df942ce0b38386a16302bc27250af832a06fa856c5bf0bd1423684687dca15722443e5c8a50f95428638285ed2142228a854c729071e1bfa853c7fb07a91fce83180348e8f1d1c3f983d4a14b0f541bc90a38fe61f5645787d4a143229442a509f8a5e42762dc814f0aad426e45787c8a0cb0da43e6c70520ca1f3284cc3d5212f1fd439fc73f11461c1284ac34f04f20dda444c8890db520b644a882c907b20f44578786a12704c43715091908a21743f2508f915e20f2846c8af111d1d063a087d906f1422e1d283a706c20b0a844c78b210f22543e6508584be0c7c1615083876a1c4a840c31d05851cb600b8801113a1cb283fc6f320fb17a4290c893112a215a28bc51701c2148283dc01d0062110a83cc25304a20ea22fcc4030bf141de04c84fd080612da381c7270e0541d61d783a88fd322743f450738e4a41c61d98712a0df2044836c8730eed41ae23090698ca21b8a833c0e701da00d2832c895114d418e12982550dc5418627f84b6a0bf1b742b4505d8e521c0a424c89d1091416e06d80e9048141665d783af1915415e0358483010d41562fa905389f2147a828c349209f03bc120504d80d6043c043504b80d6120404345fb82260f841a445f9813213f425745f38bf617e438945f18be617c4389504381320ff4821504989ee01c423883fb08c1410627b9040a08f01ac088847f010d411603584f708f21182821c4c509ea12ba820c4790a3d40fe38283d3114622943fa503d8b760edc389503b8b761c4a81cc493206f161c81ac705107a40ce45788a08d071a0c818c31f058940be12b82c0a05b124c33e502b85ae40a638287c110fe22a2813c6a10b661c4a28ac4930b191436286851501e9409609981aca0471b942bb86f88def1b9437686f68a6b14cc29a8034a0431b9437b86d306cd407e19a86c6a03b0d541dc839aa037095c18e8290a0330cd416b501784f20a6a379c6e50de5) (ReplayFast.packedGroup 6 0x211441388a724961b9c51585b71481493e1d6924d93aa25dc924c351073d490e921924924961a74515524b8122022c25f52498122023c413869714d219fc364888aa4870244045887110521a749215247912621b2922c8a30de5490e25f8a2aa4830234045923f8436070291ec7e111261bca91dc5250b19204e033881321fe4324880800d04fd48e604884ed103148de00e8274a46b1c3c38884daa46716b42d246db8c8e219c36d51cb843e472c051523180b202f2917c3990799477e08a91dea2bb112c8ae807a913b019444e906f02ad48b60de80a2878f0c1c1e883c6a457186c3465229860e0f443b287ef078d489e07e84bb008a1cf2912c5b503d5488e01f8467089648868ae8078a43f013405e521d8a6e167a90dc209025a06aa90cc6a109c5180e2cc90248bff180c38485fea42f028c8e58220a42b41743818240a427043c825c0532095484629b85a90b9a167a907c1270406071c0d551c98d2e4722906c1170689482e831886ea303188c8c052098b721c4a903c5d10bf9481620384050dc5005e3cf8016a4071004221520183b648041efc3e507be1c4a900c1d90be60d241a580f3017214728ffc4f708c147f62978554a32b0bc48ca51398a4a161a866c2452272433413e51fb822e0d228fcc47308c147de1ed8712a3eb1c8c2e8871aa3e701e48f8d129014947be34c8692a3db428c1e951eb8d6a1c5a86cd0e721b147a630a8632a3cf0c6c1a051e586360d128f1c3990791478608b851aa3bf17d412051dd8e4a1c628edc5b70e2547661cc830d0efa1ecc8eb8011055d475e1cc81f9033144ae12382ad225609ba8eac61b0d25474e29790b6a3a30fbc22451cf8d360bf28e6c221014a472e3ab8794a393185434951c78eda1d628e2c77d0335470e1a8839aa0af044482b51c18b6e155a8dfc03900ed46f63a491bba1ce0be28dcc3670f961fd41e951b7a20a1ddc14051b5a0da1cda8d9c4f70a3146c608581df09ae02f28d7c211030946b61aa839d235743ec45051a98c521b8a8d3c3fb0885469634c8254a347206486c51a18a8a05128cfd07904e944d68829135033546763b08736a337009413a5199909e17228cbc50507f611820f1c0bd03c609028cac4d9017d0be60fb812322090bd617c870f05e9095613a82550d25464e09586e2a323042c26a80bea31f1a6c17d518da1da4412200c40107fe1b8a8b2d0cf21c1458e39086fea28f1c8c2e88716a2771f543e4512b8f3a1eda87cc8a721ef216c2f450f588f645a2872c4bd218f20a4453506b8a4a105c2a350518f4e41b487048afa1fa112a39ac06f0e691cf6045873c915b019c86348ab80e241aa397c0690e5d22a60f890e48557023c15548a589e6172a44fc31121f1227627590f6912b022c895488d82264142444c07122c921fe038916282b307c40ac487583e243d2439c08b228d1ed618587b490df016c13a407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa0ccc08d033109f6033827c814f022c05340a9811602a2156c08f0559066e046819a833b02340ce444d80d21132225c0690895028e04580a2893b024424e444980d21122228c06908a1113e034844e8503019c140427f80ce09fa0adc06502b50576032815c82af01940ab449b8122126a24fc091093d029604580a486d71ba41b543698dd20da21b6c6e906d91536373854c8a971b9c2a545498dce15221b3c6e906cd0abe04782ae8deb1b9437a46f98dca1be22a3c6e70a8d219644a888890bb225443247d9912a1f623d6c8950f59208e45288228f7b22943de4789914a1e22399c88d0e6520de44688368f3b22343ce476d911a1db240cc89d22751ffe44e88188ffb1ffc3fe47e78ffe1f9a3e9c7ff0fa51f0e3ff87c28f631ffc3d847918ffe1e4242dc85d10b5211642e884490632174418482990ba20a23c7c85d0f1d21a643f886e90cf21fc433482790fe209a39cc8af0e7121864578868907722bc43047f18fe220ea404c7f11011214642888748f3f21443cf484f90e6213a41cc87310711e6643987988e63227c3984803913e200a3cdc89f0f351c164568704914f22ac382488b91521c12442c8a70e091b6e44586da8e73221436d40178e72005a39bc737002d1cce39980168e631cc400b512d81fe018c896518b873207e418683c6a18b019c86250e182460194870518383de460a88ac06f2229442e374910aa10b025c8425081812e42028c4c05f209541060889040a0ab045482a44af813212ba061c093018502fe04980be851301bc14444b1813212c225ac09909690a460378290851b01bc146428b80de0a2a147c06f051d0b2604b82c88583025c16042c3812e0b0a162c097058940be04b902e858f025c1634683812e1a0a230c07108c102f604980bc8177024c05d40c181260302043c06b010d409604a9024835b02540d641ab812a06aa0d8c09503614136028904ca1e70444879501b80de406a8c3c7230e25461634e8712a25b44b403b5183811a047c0db8198a303188401a517f8d6e0c8a8bec7cf0f8321fc3e041e389b217ca0f0c1e30e2207828bdc6a105ed45e6183810307a20cea813c72b0766409a893c1f900ce0dcc8934771824607dc3a4889d0ee205628bbc3af074d1fbe42887ee8efb22743be5175811603f41698043014545ce17e81090691)) (q (ReplayFast.packedGroup 6 0x1c2438581e6939b2744466931b12be262c1a78137213e27341b487d311361bdc2b99310a6372744466909f139a1b9c4c58093012a07840bb823313a64c6c38586ff2632278298dc093012a07a4384931b0dfe278298dc6e7263315cc9724de1837a06dc6f05317864a1b0a98ac2cb2627039406c83449d931d0c4454eb78ae61494520ca41110939a693e85469be7024c04a8e6e9aa71b9492249d19aa627446f28de993c2262c6f3c6ed1e2d379639486fe9aa7354c4f083931cd2270a6a9c98b0dda257c1a7817302f205dc072802b012a24141448de51aa63c8409f81bb139a358c75c9271052a3adc3178ec89aa724144af80931b62354c6f4813f052a27346f38df321b718bc9384de592be37940db8f209bcb24144af8093012a3c8409f81bd139a374c6a89271052a37443178de49e430da478fc7d311361bd278dce3f037a376a78cc1b7037236f278bc6e5222539a6014817302ee262c072809300560254482828906ca1c8438c91f50e361bf44e9856104361b8c32789d704f237a475c81bb1c8927464e8916313c127464e1898b013202544e881911adf14dc2ec85a693a306d407180d923ea0902459cef91c2e06ec734419181264c4c1df83b9032227421dfce1703723c5a0c8d313032222cc04c809301120efc8fa89d3043637b478d81bb0b06392479081710aca35bc78f8f1901f215dc1f984e921b54c4e04a8ebd1df2086c1dc9311a3ea274a737ce6f1c433c040dd8e20a61f0c7412b828aa61b433c0ab530b86324c0a984c059017d4c1e0b3852f0aaa15a42b5850323f10e6e15388a121f60e6a982c25d04be1b8a981c24f05154c0694183b701794bfe08b851ca3f30fec8fc52fd82260f841a052fb896212dc2d6894ca5f302442758818a5ef0a54122826ca5eb042417080bea5e70f841a152f182264bbe10380f4a5db0c5c1a252eb89ee146a974c25105814b9e2928588a5af01b496b52e591461bda971c335207d4b86923867aa5bf1b0496ec743112d48861f984e908d2488422452db8d2a1a6425752d98afa1fc43a952d780e215b296ac5050e2d4b4e08a81071b894b462c1849aa59f19dc24e52cd8a4a40e2965c85b114d468602491a0a59341dc2fc92c78d321a3a962c46b0a8a15e23b5c46b0a8a1dac03c52c3823a048c6d7476b8ed60512960c5d10ad14afe09890bca57b1cc43a552bb8fea0f52869c06521a54ae60fb918d0f02066295bc05f00694ad612382d122494ace30e86e2a5630c0c12382cd05594abe07980e10516007c043528f89fa4a3a875c1f121d605721a5c109017d0d0e1a580df06854ab684387f6a5570d6c1d152a98b7602e40f552a78b6a1802952c7290e254a8e2d88554a543049c0d5529f886618ca94ec6710df94a6e2aa86dd0c654a662988554a52f1b9c445529582161472949c72925230e4c37f528f88061182946c79103854a2e374888a90432084260528991164a1e3a186c6a50b1ef443c5283821602fa940c059099e0ff4221527f869e1f4c1b3527d9062229a93dc5ab0a62155a93cc5310ab549de045808f248549d60b3856ea4e710d4938c52f0ab149be44588690cfd49b636e86350c66017c1ff8442a4d714bc2ab5269887618e2933c1670709497e15c9074a4a31854346524f84720fa2410c8611041431e42a85e894db059c2b44a698c3200d252ec83111321bca528c841148320b42a4485790aa215c4158a199126152436886f291cf0cdc36346cd8d9a239c87d872114da1b9445049b18c32185c01a48e791ce26c42ec8a5093631b3447385bf0e4229b4372808d012240d42c548e78d9a1c84536872314ba023404888e714a22864520923b0ae6210444989b09433239c52890c70d9a1c84536872314ba1c24046809114d222444d885770aaa155c50c81490ad2159c84f843102ca05cc2fc81ad1df929a6366872114da2756372873e9363239c52890c70d9a1c8453686e50e161bdc4d8924f0dc649444ea871f07461a8c3438a6924c6499a928c08d011e0e7c36986f2a49f0234047834d06b6497a863c6cd0e4229b4372808d0122148c81a858c945708442f748e791ce29a429b86cd0e4229b437287090122022c2cf84a71456431c25f49f98a62167a473c6cd0e4229b4372872314ba1c944fc8709011a024404788a711421e3c43092410cfe239c36b839f13aa49360d3894d8a6e1682491c6a30e2d1b3692886cd108e1f9c42187c1249a1a7c491894ca49b0234045808f0e2649344a682d9066a493c4fc524d811a023c1d7924c92471b3442187c10116023c16c83311245499e048808f0cf908de1d78712844f08dc11380f4a4870cd416c46cd8d9a490a932c13f0385498e434888a8d9b1b3452e9263011a024491d858b0b1a29042df85230ace17f48248554a4c7023404885a90b62294491d8a40a4c30ae4347525f873e275292ec7910e09496e374925991420d4487d839e8d9b1b34921ca5112ef176438d46cda4a2490c36688e70e26023404892590b1a211445386e912ed4966046808f0d961b64450870521f61e441cf924113aa0eb44fc46cda4a2490c04680910d9a495e2c592558b7e1c6a366c08d011e211c84787e711421b341cf871307622752929c2b90745494604680910e3616fc9288a510b5a164c2c88a2b1a6a492e863924aa4a30234048858b1086) (q (ReplayFast.packedGroup 6 0x3b341678ece93f714c42d2498f876a024c04a864f8462079a1dfc3bf0c9e24ac4c2826922050efe32789bf01ca00ac04a898f051224ac1df82691309263e16589098036233601582748c9f26fc1aa895507662614374864f04c61d063e683668c9f024c04b8254877f3b2c1b98e8e84ab1a7c17e419184aa0644484864f0e8237941df88f291671c9438d47458b7e16221dfc093012a22cc77c816f077d1d061c9874511e5193e484819104aa2334014815501ca0364049809700561d041aa898f0e8a23cc45d8365118a193c1bc87d70f960d9c1318269117e23a61a482f48c9f1bbc47487210e321c6c37e85610c9e1b8a4c7d163131e23ca4fbc195116a29624c7c095116a29640ca8ef88e83038c06c88c9137e1d1437f87090e4e44ec1208741134d1d160bb81730e8924260c88255119a00a407180e501b200ac04a88b513ee37740ca8d6f23ea09047cc8a030e421c6438d86fd0dfe15842b2817902e6390c14483650dc6193c71380671212263c4ad821b1c6a358c76084691aa124261dc890904f227ea713c093012a3ae471b81bd1ba5280e4df83b9140535be3928d6e9c1347245384df391161d0c35f4d33812e02541cf8d33235537be153839f0cf621a43f14ddd919223cc1dc88d122524a424fbca59134e27dc1dc86ff072627ca6edc093012e02546ea8ebb037a38e26e7c2fb01ca03641a4419183221c246b7c7190e36158404b80e701ca0264014802b23921af41b28a5f8c261b8a52ecde71191294e44886f4947319b494f49cda4c619ea43ec87d1115237e0ca8a52916b026404a8d6e9167024c04a88b28e8b024c04a8a5f14b91d0604a88c9131e26b40ca821b1d7d064689d8255119a06443a088df0e8a44ec4d3926b139a47d45278a391aae22d47214d578126025c1cc8e090376397a4e6c093139a297c11e8a391cea06ec7134a5f9e32392c0dd8dee939b024c04a8f071c7e376c51c81bd047a3afa3a2c8cd04aa237c4d386ed06aa055404989f3077227341bc8f19073a1f7c3eb4741832249ac12a88cd0e821d148fa80e301b2090452f47458e8a355c8fa8fca9aaf05546ab81950126025471f8ddb037a27347c94d578dda0d5437288d107720de439f87d68e8b1bb41aa81551aae23441dc87449aaf065472181771be51d063a0872b047a25ca52ecf1b1d7d1d060c8926b04aa2334049809514ba05dc6ab8741262239ba3a0d26b02ee355c99386ed06aa06540aa8741116b02540ba817724d60264049808907860f146f985730aee22d4392871b0aca35a477e8dd91c7a3bec01d80f900f213a48614d579e8a239252ec19124d609544668a5f0e4a297252fc8c9262206547214a5d879e49ac0aa80e5012600ac04a8ebd02f20a2498c81951c86297451e89750aea04fc6d78d5714be38d401c80f900f20f148a64a5d832a390c376835524d6297445a896d0e3615942bb8f211aa302640498089012e025409e8139257a373c6ef8dd31aa237546ee82191d8d4af604c8089012e02540de8ebb1d86358c75c8ec101f23b1e03c824d07e64af2721c093012a3b1c7214a5d8ae6297499253198dca239498c88d89d7b4c9c7a281950126025475e8dd9037a38f2993c09511ca28f44ba8195027e38f23a2c3790de61d1444d4741873a1d043f053258126025429285730a923b1e76381bd1bc54c8e014801b02a54c7e3f3839ca63b14942a488311c2f226437b49738ba218020c8c13722761b944668191134e0d54832897283230644466813726390646466825502e64c7c0ca8e1702de04dc0c84e17805205cc46683551c2e095409b86e500360ecc0a9852f0aaa419404a80931bb224bc050843b12cd4c8628f84e0a63f0d5409b86e520ca231270bce1704aa05bc0b98137119a05541f4931d0322231446883b914bd06461aa913b0dca06448328964a63b1b944ad931b86a241924fbc3b913ed44ee04c80950a6e1692894c72511a13d1646c85731e89385e04c816f005205cc12a801b012a054c29785a51c2e256c46281910e4a259270bc13713a223324fbc72513e527461a886e520c921ce01c8079225221ca12ac8cd02aa024c04a89d104aa4c6c4fb87090e16385a75bc96d12ea3adc4b94a5f8dda0d541b4913b06f128e651c8573149d2916522857314bd27de4fb83b504620fa298dc093012a1c343878e1783ce05bc0f449f78dca427c04980971e8a385c1db82fb214a0c947e5903f13ed4c464d08573135927de4f7857313ed429604980950b6a08cc0f34e179e8a427c8528e171f2727bc2b991f513ed385e37683550126025c04a83b9139a3e4c70b837904221f5c3ec81e10f961fdc09b83d306d20b3c49750a5a13e26842b991f513593f2e7cc857313de0ee44d04f9993ee0ee44d64f45812e02547808f9907323f2a4e6c6ed06aa0ee4852425593a223344e6870f0e160edc1da825493a3024c04a817702e6078212ac0990126006c04b86ff137e280c4aa83b91f26385c15382d114e209547a249cda13e23340498095139a0844118816f02ee07a438486ff137e293450186e7077242624e6d09f036a024c04a81e103ce04dc0b981710e1216ec2d786ff1466296452689850a4a02640498097221e1f44418854b082e106c8e48a71092638746cb8f95054e2252466c093012a2744466931b02e605bc4e689e10dfe) (ReplayFast.packedGroup 6 0x9e43528f788f5f26cc37a8891112e1f2c3d7910b12b625e480b88fc91771ca437e48b18c26193e22c866489331ba43a0409d813a0d661ac8de887871b9445143578b7e17b204ec3bf07861cac37f83c313ee0d5c04e83bf12aa23cc24c85b30c9e37ac52c464f92aa27dc4798355032a244c7238a708933024c04a8a33014235cc4588a5887870d5c1aa809d077e026404b835912aa0f0c4fd8a59093228cc489864f14e122c60ca8dd88933039c06c8099012616dc24c8a710d32237a24cc955054e16dc4fd8a591a661c940ca88f3076a46121e1c09d06b225541ab8355077e293437384991162222c43488bb14e20a9c39288c914de1c64351867b0c0e1a7407380d9078628e428f492f8cda18ca1e1c097078523263778609206522ee04c80970d321a4c303861b20661bbc53748b18132025429185252466296224cc0e701b2147424c46db85a6380a24cc3bf013a0d644aa8099012e38241e1c2a71f2d0e6e13c86da86b31ca41df86fe86af02741df8de5137d027e96585ea813b0efc0c8809911760e6c1e18de7119226b4497898f13421b940ca85251142423c430923b0b1213ac0ca88b10126022404b8095122626dc15384991baa3a44699809d013e07fc36b835906ae19ec39886a90ebd24be4fd89a7032a0264049801b012e02547738dd9054e028416889b71336469476849238a5e4b02489c099012e472245fc5bf12450f0e4fb89ad078622fa327c2a709263e521e1c6ed13ee0ed404980950b7207a409b89751e3e443a1cdc093012a0e6c3278913076a0f0a489c39b14b9237e2718d6d09c1193e32788df0bca22fa475c5bb09c1237e32786ed0dca251c46c48bf86aa1b940498095076a08c40f381e10b5e04dc8328e3e8c9f17943728093012a23241da864f2622268445388310462079c0f085af026e35ba327c3b5012602541e1c5b90c9d0e6e45d86e5077e064404b8095117e0e6c4d0870513f61e444d381950a5e0f0c46f8ef1054e26da46fc52f0126025c04a8de31de2028416782d113363bdc76a85b7216e1a641ef904d03150f0e2bb8997216e266c05081c3038204dc1088186873722ec1df81910dda179437280990126022404b8095114e1cfc42d88910de615dc1cd91c911bd0e6e1aa82a707363b9c74e8e031f2a0f141e1809d0372435427585ec91bf06d40498095148a286c4fd852f11be42dc4898dd8917f0efc2b98093012a388450c48bb877e24cc45d894311d622fc37680930052006c04a8d57129624bc0a9813f047a392471e81b91b7535ce2d48dea9aaf1b944a3c573248923ae37683b513ee252c2b986f311222264415885b1456355a45dc933077e06440728093005602544fd8947051235cc45d893306aa1bb40c88095032a3a4c76c837311d535ce4fd894706aa1b9404a85b9117e06547498ed90e0a0dcc98f4a0391221f2c88748bb917e0ed40a781e8877f0e4c1df88bb1406379c4994d6d8862147a6afc8570bd5355e049809503ce07842d781371ba2251a501ca03064a0f8c372873f1aab21e43608a2f8d461c62501c3b31317024c04b869f05f524861a7836891770e4c1df88bb1242262a4fbc3b50126025472149d18dda1bd2490c9050dda257c134891d869e42aa48cc5b124d5244e0508a2e9207421c88548bb87260efc0c88093012e02544e889f71406355445d89031bb64c8c4fd85b7123a244c0ca80a11ba9240e45d80e500560a241f081811206065448e85ab0b524c8c48c89211c0a15cc6ab4d5580560b2c00d82751aaa039401582890596025c04a8ecd1e5e357c6b98f349abf025404b8ecd01ca00ac14492fd1c4d3556072802b05120b2c06c809704d237d46fc8d551af60a641a28f549aab03940498097052a36146af8d5525fa361c6b68373037223226fcc18102fe376c4624df58596039406c8093012e025472f8dd49ae70a5c6b981811be9280e07282cb01b20d145014d67a51a1c12475c8eb073926ce37686eb1365280e1658093003600ac50183991c1e09d46fc4a038596006c0158a02920703940158289012e02547488ed71dca3ba46b383731205361614a82931b09240e14b89029c0b024c04b8e5d1f163d647028d8703760a5c45d4e0f85a20b347074e4b8f9a442a4fbc393077e27444fb8e4a9beb025c79a8df5066222ea713ce271bea23224fbd13b1e2e1bb44fb88c89c970b2c00d802b1cde4c54501ce4b04ea280a737c0e5059603640498097012a37544848ecd1cbf0b4c1a28ee49c97024c04a82d1059a375a6fccdf9059e3cfa723c2a71a6537ae04c80950b9e168a6edc0971bb637ac0dc81bb1c8d37ae6ed8093012e36dc0db8dea9beb024c04b8df503723c42475c7e111261bd246fc8df11d5390e2da823903cd28663728573114e22144188a1893a30ed40498095046242940f081e7026e053c2d789d11c7f1b9475b4e39869e37766ee83689c6b124c33c4e279e723a641b98f2e9bbb1ba43e64dd18a4a15226b7c5490a4a269a4fdc099012a16ac4fd49f7832a269a4c7d211134d0efe0c889e1077e263c4fb88f2931f26fc072802b0512263c1da83550126025c04a870d0b7229343738d6f12aa0bec1f081e1026e41944c24d6f8b5e29642dd8a330132025c8e48a71054e124c7ce8e9f06e63d6a6b1c54906d235463e988329407024c04b80951ba2)))) (q (q (ReplayFast.packedGroup 6 0x49da4bdc71d07d61a8c98b48fb92f623ea9b9c66b0df93556127828892f71ba492548fb8dd21c1c048808f0d2e1a74516926326e50b6681482d88f871f0c374870487070d6c1c1467d8cfa1a7c496833111f519f63838d55145e0244047867d0d2e25ea9bac7070e313556383886b1aa94dce517867ca6e321e4360536f86320a3a9b6c3a507560ebc842536b86fa0a329b4c3e104814d9e127828ca48f491c37953658c2a1a5c31a52dba5b61a3a96ec6c725ba1be29b1c6e1070d4d8608580c0a2f30b348bc4f1b8a020c7c34486bc8e5f3c6c3974d85849a36129afc5370bb2159a9aec5d912994d6e391871aa6b3016c0a94feb9fba3fac33b8f9aa6af16c42ab53558c2619829a9c10f069116660998598a6a31ddc0ae534f809a120c6b9534d848a0c4413e521f820a487a9a5c5310b414d263718401268f187c01a53458caa389a9a1c68925f5420612b9080a6831a6431084a50d194cfe15c82f6a67b08c41da872507d14cee18c828aa6731e6c3d14e3f8c8638fa99bc5bb03d54af60de92bca66b1d643cec79d04dd4cce0e480bca66307240d6532f8a4a151a996c85b0bdd469602091a4a5974b2c2f7532b8b3606b2991c1f126454ca613a8638a39701040de80fb23954c9e83784509bff022c0488dfe916f245445b813f11f14c963918604a647040c86952078e46481a98fc3d90bde216c3fd531983e24c5608e9104a62307fc88252fd898a410c960d27b08854af616980a2a55316e42ae529f866a0f628cdc2e9233507660ec8712a51b173c28f48db8b76236a8c6c11d2319466e00c919aa44706f407d80a494c7243453151f780d601b409b8184a3ab16e493551c7808206ec0a251b98eda1e028d2c1bd23993c8602080fb1e41466636e855aa29b16dc2ae513b86de0572894c37310e9443616980a6a207184c31950f7a3322042760cec121ab0f8c8fb50cf91361be2866c2a7203942de1d881aca1571f4c1b6491f923e41f62df92d6a0e30a5486643db87b647ea7cec52f25453e6678f8920923f247c7c9c5d125ad3e2e0d38a3b86b60e9248fcecf1f162434531846301da036c0358a3b0aea3e747c5890d14c628ec2ba8f9908c603b406d90711f2603b406d806f0c5e147c7c1891f1ea141c6233846301da036c28f8ffc9f333e2c4868a6308c603b406d80711d9e28ec2ba8f98a0cb16dc8fe505d8da60da248fc295123d40ee40890ff20da440400591049f1717947c54f9d8a3e36927c5cf8b08c603b406d851f1f393fce30986349b271b742b54d839b26360a7cec90d00d63e746d24f978ce6184c31c4f958d3e0d127c5cf9708d23e2c7ca4fcb86221ea27cacf9708d2119c7ca8463121a03b406d806f0a3e3e0c7fe862f1ea20a544934f9788c624347cb8f9d8aee15c47678a489f2f03b406d80711f313e567ca8f969f33147c8034f9788c603b406d80710a3e40227cac46908c603b406d8f938a3e40427c5d07d0df13d662338fce9e4306f47904f558a5e47027a2c4a70d193cfe1b9831121d53ce635080b909c91cee39d84509e6b0fcc24d4f2f91221f2c1b34a0394061be2790c0a5238e051278dc015000a457278cc03f00f2107c401874a9e231d2440584489e0f0e3c82e4efb8d3e1c4a77cc39122c53bc61a791b89dd31f2c3fa8ed5866e0f624f1d09707b126a61f79222921b458c94987210dfa0e4476a890d1352278a772c6e91d9b0d3c8194a1780e201b42b549e381d6036c038806f00d63b343388d7f1efe0d242348f63066e278a486c7210dfa247c50b86711219285e2b88ecf122926a650b8ee50cd626a42b88ecf147d3b9631e8279135215c4767899c942f19ac3388a169dab458c1c887210dfa4a4c3388ed49daf1afc87b88809dab03b407580db00de01b403583490a3e36947578f831f860a5c47f83731fe53b3607680db1d993b3e038806d0a5e15aa4d4c9a904f2296a766c6710a3d364e1498d929d970edc9544ec78e421bf2760c0eb01b60d2275fc3ad07d53af62d787129d7735448874eb7852e0a5479e4a17932609e450b4e9d8d3e18ea74cc07100de3a4e30986649d1f01bc03683889ceb1a243458660878f07cc1e34e6fa19e0572397c72f04fd397e85183d49cbb0d6c725c3af074939262d781ea9c8f0fbc23284489c87091471fc31304fd38f683384609c4f14142304e218c361a52707c65926053826358861b0cc138162678e0387fa12ba6fcc11f0376066a6fac30901fa44022ccc599217937ae85a82889bd30ec481d4de58a72102c3714de381b603641fe805d0069361e2cd85f89b0b0c2c1404d7b83fa055a6b9c105010d35be220805b0c71248e391891912e605bc4914d6d90d2210a6b1c8610f91355e1d692aa9a6701b4035823d03092976037828b005603d2522c83d038128e61d68712937f14bc37149b78e5641c24d9c6d10da6358a4d6c6d30de9269e387870722192686387870d03ce079402a80be925f184c497499b8c2a0acc34749978142263e44588270985256e35286090cf1252e1db86a101720bea4a3c429087200d24a1c059018524ce04c809723a924ae13188fd8dd2392a3d7cd7d1ed6119c7b64359877e37940728359013a0ecc1df80e70132024c04b91c90d3e1af417d82fd064a098c3d748df9eae3dbc33b8f788f5f039401582890f5e29bc4df892b14e2) (ReplayFast.packedGroup 6 0x2f2ca80c331251153ee19882d6a9eb53d42bb94faa9ff44c413a8361074553f663e857118c153ee5a68269176153e61a786ed06ed53de36f83a4a9df53bc66554f596c609a45e254f3865e0f4aa78cd1f0a4a34529c7d38f183230dc2b88c2aa71f53c49c78577181d53c66098575184953be2bb8cb4a9db31ac2ba8c5ca643024c04c80d901ce4c82a75d4cf074553a60128261057603d2a73c6f329cb4a1c44b54e3812a0e92858c11521614ec69d880eb05765342994c0330042185c99454e18966537e27f850128e5537630486a50cf5536e6168c1f0a2a30d2a6cc6e52721535e1d283a7012e533aa6ac5bf1165534e04a8097074d53461d894cf006a068c1d254b3a966347aa67c36106c600d2a66c095012607a2a65c61904c153261d380972115531e6718cd92072331aa02d40509c55316271810b0a3d530e18b82c2a1171c9484583a729830c7c38c546386b6518c1c554bf86b61c7ca5ec3a3210a1b8aa5cc6e10e3e0e8c18f94b8a97722848478514a9731b8438d83a30e0e4ec2a5bc43b296b0ff425854b38dd252b468254b1a3a6147aa57c66b0e0108d611a83eaa95b222c2498827097952ae13183a5069a0d9aa54c36704d22da2a53c34f16ba52961348366a947063c28a54a1a81e18daa4fc18f05424deaa4ec5b923f9526e309945aa7af1a749eb54998d3a37a2a4bd40f0c7152568318274a92704fc855549185424aaaa2cd4591aa5523e6408b75291b09a4a12548b8dda4912a44c21b28ce0712a3dc33528f5521e3759112a90b028425f54839792333ca40c335251151fe2b986e9272151f635186c0a8f7086c37489e2a8f30d8430c86e2a53316ac94c547785a60db2a3ac3fd096951ce3908716a8e314bc2b340bb80aa02eaa37c7090e3551b610d85eaa8d704dc9355469a4ba4e6aa33c6e924b9519630f86e2a8c742041d1545f8dba517aa30cf71052e3662a2fc2850cd1517636f83a2a8b70d6c4df54598da63cba853c78f214d515e2d5853100be016c2ad54558dd249fa9d8d3b10585514e374873ea8a30d6c1d5542b864a50aaa27c4090acd42c62dd90b0a76318649d854478fa6511aa26c6e72069512e2928e68a893421ca23c6d306cd51160dd84c0a88702840e25441831e0e9aa1fc02f058550f61a683a8a877007c88a4b6584d22d92a1cc83b111d50de1a786ef0e7150d62228644a8671bac5f654318ae630ca534c63b0c6a10fc534542f86b60e1aa16c59d0dc539a63738e68a85708441ec54298aea1bdaa13c6eb0de950961a78366a15742ac382527fa4fe1c12a11c3ad1475508681482daa83f02844538829098150762b99395827e4e52a0dc057017950661a7940ea82f086c84c5415864a0bdaa09c573272b26cc9ca5411914e1f341b488310db2152a6b1cd630cfd503e1318366a81b13d42585393a726152a922c6e9248949f693e854ca5670d6c959540b880613f4258540999622bd40ca8d22a80f13d428f5405896e13d427245218bd61484379516f813215542ab83fd22dd500e01884b6a54b0ecc95254018e421c6a50fc91f143d4ffe7cb863aa7fb1b943748980a7f70c5c16453f9805e00c416480f3096d4f8e07780f127c5431e41f90c6a7ef044404353f5831e49229f9c4331e714fc628880f4a7df1c9c38953ed844a03d29f5c40b096d4fa6392871694a71824375888714a54c6e374931aa7cf140418f93e2a6f74dec36486cb0cfe35b42c6537b914249bc847937a935b26b41cf53e5a06a48ea9f1c2c9006612da923c6eb248e256a9f0c53b00694f7e0b3856ca7bb15cc2ba8cf8a7b7058c01a53d98fba2dd29ebc433125d4f56104812d03594e5637988910f9620ac9ca53d3822a147a797cf2f0df14f4644886f8a0bb1cfc4428891210e417437a53cf8a02379425b53cda4ba0712881c66b22054f2e43588790d7d21b6377886ca793086c850422984520e4c1f453c78c1249ba9dec13f27794f1601a8363278714ec37153c182d64efe29d8134a77b086c49093bba55a0f62429d08f10a54ee622c935ea76f0d3c46443d7a12e0f5a9dac5ef2767148437c509ba492426c88553b184a218e29d7c4330c714eb621f93ab84e618e2436c86510d94ea637286e718554e9e10180f4a74b10fc27253a380be0bfa875c06521d54e862b8857319f94e7e19b9288a73b0c5c1a44a09923e28229cdc21b037d4e6612b831d05914e5e1018240a72b15249c9c6d906d1359e373813f1acd4e4645186f8a71f15c42b98c18a71b086c965521781f6485a9a1c50126854af608192bca34b03ec8d2538b8a6e29b26fac08b1be94e2607f8220913b07fc44e522f861a48ba9b6c6df26d94da60899368a67f1a6c99f51c7823e471a886c04322194a9e11992a6a5ef00f497b5387822e4baa4b9c72312e54ae609192b8a45b010491642ab861a0aaa452c2011149225601c8894a6d709649b5538584164caa911c04124453ce62dd8f3893371a6c4cd516d821e45b2980c10b260149362d7924ca3bf081c8ef519582164652444c10f11114e0e1d683a4a4a31a5c9284599841616629c0c7270dfd35ce0268d728c07082c30151b180aa46c2842c68721094dfe3908718a05f0c74817537d81e612c2397c6430e5d4dee36a858ca6f31b841d45377811a023c92452778a0e23ee18f80f48cfb23ec33e47c38f86)) (q (ReplayFast.packedGroup 6 0x28444429087036a0e5c4dc88c9148e145420a9039011a16fc2e181990f02298449787070e3529865358ce6948f341c309866d294126e629288a7108a0ec40da839718ce26e44de8515082a124c81c818f0b7e170c50e819918fe1e049e382a50e6528461a6834f1422528c633484d8a4a1ba484f8885210e229c42281b5072e34145328a6117b2543c20a9039031e07ec5088199069a0d9c67287808e5b14b43748885210e2f745c6948e8a5b427c37488a71052118c1d8950918e234645238bcb149634041a78493097a12fc022884d0daa14ac296926f08420a94396484d9a32229c4228515207223240c785bf143a345a135c26b109a51fc5de4bd784a2530a5ded09f0dd22f0c44588850f82421c5eb909f17860ec4955893f054233245de901897af31a41a78367177b09a45b0484d8dd22f344429087295631cc1a794a884d71d04208884d28fe09aa5ddc6130c6d2e361d88a3b031e229ca258845081e4b9c2df94b9297d2d661c6926694230ec41d2493f8762539a135cb590a4a1ba41d888a711422114430893f092640e428a85bf031e53dc51d86110e7209ac50e8bd48c231b3c37686eb0cf231e4351866d0c1f1164330426b8dd2229c42285250a2a02340c790390b7e124c442908711421f541d881b5072e4ae439c8a11069e40cc1b38ddd06f6184413580670c1d284650e8c788e7318249e38739054250f249fc6e9110a421c44587c1177a28445de83b125560a84a738cc3127e40625acc6e9114e222c44288450e86224c5ac89d118f52d9692a858896b32f5c29283b11476063c2c494e70b7e337419a8a21a8fa1c7a50ed4f70cda1164332856721024de2508d4a718c924fe1348b5c909b427c0da884d143a284424986e9114e22844228861127e1c944c886d5145e19e249fc4930dd2221484383971442250449f8b8f069e1bb4a128ddd008e2d6436a852b0a5a49bc0a2824723392d663748885210e5094023834f114e211476686110c1d2886374888511262744374888b0e86407c6264a1da13e1ba41d88a3b2556063c15094e72762520a327c6130cda193a508c6e9179231bc1a78885210e2d941b3484da13e1ba45dd8885210e52ac631834f06ce09a45ac460fa072219428a81fb0c1e151e08f951288231d04208909f271e21346108c19185630c461d85250926151a426c4110e82427ca55938f2752213450892e517d128469d48a11143a4b945f14a1d8a4a105c2a3932f092620c470b8bee94234b945f24991a9aa161a426c411213e52ac9c793a911461bdc5f34411a9561d04208482f8a4a124c2b88547882e151c25e8827105d10461cb81b5213e104450886e913221cfc453870510aa20a441887d3143a33dc63b8d2314aa295c5e98d030ae2105c734854d259617a425e85270a5205040fa84910b96339c4264a1d8dd21c143e988a7108a20c439f87f5036a14945c68a1d274215c481c8bb90b7e179c459929f197d287629286e9072e1524a25813b0282105c20a8c61144228745dc8cfd207214542e181990f02339e399826728492e36374873f10f221545e08ce70ae217a42df88b3203e331a4c8c6e90ae62e344c8873f11221bdc2b986e918b6229c20b88310a8e1b449224991971a14942b986e9072e1cfca2588a70e0a522c448841b082e105441888450fa626544c88c5f1716152428a90390276170c0cc8781204233961338732971b15cc37488a71116522c42d8743171a407c2f494d51895284667d86e90e0a1f4c453884520d615d49ee94ed19ca33c45da8a11142a124c1a786ed0a4a48ec6ee8367207240cc08f814104ce07ec3079512883353542f44411a13e545437488a710524b746388d0f19de34645238bcb149634041a78493097a12fc20c84110dd21c143e98ddd06ce099c168937b023e46748e352dd8dd21cfc44892dd0aee274462c52dd8dd2229c42d948b171e17a42df88b3189a0cd496e55158dd2345463591138dda444aa89c1990f061cda835c6e9114e20c4a458c6518ba41ac6395511a06a4b9aa87cd0529e2347c28a8d26aa1b07940f48107017d52ce0b3838a99f7341467d8d27082e52caa84c3b11a1e346468084931476527ea4f92aaaa07149428a54ff803e00cc22154e79aae0d6ca3188b323ba17842b0831f14be1af2a55c3b12a1551762b086e2a763124c9bd53298ce618ca3a0c741249b176492647418d3a1d042199329076216eca83940501264ec4a2e94ff0c7151761d8945c8e83526439287410dce52aca738c0b29eb52045c354ab8e8216eca81935d076228eca7394ab081e53d2a55c3b10dce221484394f70d3a52ac31c4741aa060ec451d8740aa0b10b431c52e1a5c21bd2a81c3b1034e5424a85840f213e1d04a7394f5271e512c61854f58dce221484394f51cd2512c36c8b6f294a2f4aa7ac6e7110a421ca7e834f2a0a0d9c2b88b5704d22ee2a73c3b12a161d041d8950b213e4e442b98de729d94e4637393908e835264392909f2a061d049c78c0116262f9c19b86ed29cd1d06a8686e529b253d43a0550d8da63c5aa85c16728c554260d395070d3a5424319863b0c3209d2a84c1a72a0e0ec434e94ff1f2d4e962dd869d016a4e92a81d5031855541e2dd869d004202d421f9404a76f1ba463e8d2529e24edc6935505869e1ba45b88bd904d21d02a81c6e916ce) (q (ReplayFast.packedGroup 6 0x54660b1818294a71b945294d89aa323622a8fc35f0069547627c8518aa370c84145551985320a4c6be55179b363ebc14b8f76aa2b251ca89c53b06be1b8aa87c5b90a6a00d40a58556aa1707ac0f48225217954261a88f2ea9fb02e4475438982ce0e22a7bd4fd18e153bea778cbf19a215c466f54efa9de15d42b98cb89b133d7475b8d88a9830d9420054bf8b6a4fba8c9c12923254fb611793eca95316ec90c54a18b5e167aa4cc5390819083e1a8834f188905b60b6820ea91f1b8c097856aa9170cdc3624d439a864a2260ec53f0b41009e1db82b9004e069c1d34027a97e185434d82b90d1e1a4c28094a9095e0ff431980270bf2522c04c83b70d6e1abca4780ad05f60c949a992ff29821c242dc94a1183a123c35183b70d8a21e441f9499074d53d68889016a9cf1ba443e4c1d8ce20ff460e94db8dd24a2260ecc2d183a304461184170ae23ff2a60c7130e425282a5fc69b29730edca5354ab98160cdc58e54a9a916185434d82b90d26026434783b7017216ec9d6894b094a0bf418d82710692036c08980350346079aa53c5b5230d528e3d98792a943121c3395499831e495aa45c69b2932528415c86150d361a4c347850129160edc04c84af004e523aa50c69b0b7641caa4cc5af20e5523e35b80f5033e0e9aa45c3b7015a0cfc17d547f833216d4a3f54839a0e124c69042278bfa18142ea8226a8ff08cc4b952a78e4e17449534a518a4a29442c4484d909a2282a3ec21113c5518e1d8819f0749144ea6083a28a17144c28580f4a87b16e42ab4d6d9ada14529a3c6e30c3b18749a353f18db216229e3c57329b14ede4e88beaa76316fc38f53a1a11e4b9a9bdc7ff0ea94de62f08716a5cb1b4437a52dd8b7e1a8c38f529185424062923cd510a95491642687c8a33b08d407a515ba8d63772845c0b5266d41ae0c781e49d9b3b3444150218e7e1fd494f4ecd8ffa4a7a70bc3910dfd33f619a82d899f7456c3634ce78c121bbc3528ce584f2191a60dc72126fe2ffe283871a88a7114c20645098a124fc25d1cd6d0cf12df615083a68e83124c25e472d8c66017c13a4199a49a0662135c6711d8d066613594990e420662135d09f0e8209ac3968c35185a307c61285250dce1c845d1472da5261cb45c28c2918120cd4417c6e725111cb6a70882f184630045bf8c1b066a124c3968d4b1a820d1e97f811701e60d1a417c7210dce20bc5c08c03148e1a949b98c2e905f1b9c4178bff16fa331639f887918c70cd45dfd47d26fd20be29286e70e4220bc6318bbf253a2dea631c721253a2ff25dfca4720722ef635185bf28e52eae4208843112621a437a86cf0cf52e8e92a9038971b0cdc5d04b458a7211542064b43866a0cc45a04b3d89fe12ca581c3310d812c062078f9695ff14e43714a6b89ea12ca530d0cb1019291e19a887c909b423c2c4474184d63b1c1358741109a1ca433583b111664dfc2df85e10d7a0c6c1f582110dd242823a0d24d0e81287619b8afe937301640f4474184d61d0439094991d8e19ac37489b90e7e21e450e8a4712ce3352523c6bf203e1a945e74a1d8dd22284430873f0f562874523849312b64a245d583311689291e5d18c4b198a2cf41348331202d287645088610e7e21e450e849312b6407c94483371605287680f8967177d2846351937e93731ba44dc8bad2a022d1a4dcc73f10f2407c9448337160926464a3863292fb0e44380497b869a503a4b3c6a50d7d24fe19a86c0909b09ac3909291109921de21c863690a716fca00484d8dd21ce494447418e420ec41ad946325561c6c9bf908528b90cce41d8876864f0ccc19391668e731ce45d4833716011ce619a833116851bce1988b1c8c2314dc371441189fe12c2135d24d0333427c1d88199275209ac6118c2d186215cc2088725127e2fa437b889711321d0c42d85e90bde16fc108897a88232e04a408c0284d7427c0cc826b1856149461d87411842124c9d494f5181640d44c8426b8e82066484f93a9082209ac308893f0e72213429285730de6124c4c8883f0833215420c46f38ae60ec44b38be521161bb40c786f3112220fca6a92e6909b1c941d8896d183625a48458493046247741f588b30636178435e9171096619b48074739876230a44be85250ae6422c0c788b30b7e17a442985888c2309ac84f86110e5a1ce481a83b1092615cc292923b0b0e063c2df8a3b248e28749728bec8e7315cc9728b8d17c91cb65bf94811801183e309860e8c23427c614857325ca2e345f7426ba13e0ec46128525186a307c24988a7114240e442288610b7e536c0c794f71476184439c8a1d186506663a0841104d606643748bd3110a421c3968c770b865092396c6e917a6222c3e083b1127e4aac66c82a12032170e1348b6e8a5b198420dc3210511105622c848a83331ba41d888a7105221142968525033210542e1950b0e5a14542499039031e16fc25e84bf0a8a287471c8b970836124c3748885210e26e463f8353278e0b441b5472d8dd222148438bc118ce0d3ca528b5e8b87427c29684150a4a1ba4453884507623414a879039031e16fc51d8a1d276d10563748885210e0ec45ee950b291d066629685250dd2229c42288310762512c2a4813b02821cb44268b8d142206645e08b970a2a40e4464818f0b7e28745ed41998dd2229c4228525081e) (ReplayFast.packedGroup 6 0x1a6cb38c61b0d1d33963778ce49f9b3ddc75383731f994b8630486a525c14446888952ca97b0e8430194bc907720ec3e4566f8d2e1af2b36c61b2cd71abc3475669824e4e12a0ac3b9203a0f4c1509414accf0ee481f5665876e4822b31d5e70cd159862048597096d597e15a9074acbb1a8c6f9565b8d461afab2cc6af0cc1595e3868554acab0154061562fac5e49aab29c6af23b9594634f8634ac9f1c849b9564d8b6e10ec2aa5565aaca00d2abac5072ae9592e2f1871aac931abc3314f338a6e4ea26c1d0ad0e3535e67998d831af13cce7998297052a3d0a799cf3305323d9ab23c33715f9591603181010606459ab21c70d0e1e079ab20c0330056009400f83b129d51f16aff82990f8958fe297963d82ce15aab1dc5ab0e2558e62d485b5035958de386871105f555860269560ac6b015c941563382e649aab18c52f14d958be02e8554ac5b0e44ab9542da85a0ea2b15c69b05720e9c1d186df02624e14349400785a6005400387a32c531e6c13756278d3a18eab12c5b90ab5588e0de81b71ba51cbe278872eac430f843b74bff97fe1af2b0fc31f05915876377827914b5586e2fe81150c013916373873e9c6f38dc0dc8e44ac3311941f7824d09e222bab0bc4650a8a2b5ab0ac05129294cd602182d3266a4432affc03d2bfd584e01e8078ab170a5cac55611a16a0a2ab07c3b503cd583698282c0ac1715fcb04c4ff1c05581e12b8657051558162bf81ac8f8b1f1419d5603842225cab00c37302b957fe14c8076abfb1d3c41c8578abf700e403c55f981ba03c428d54b589ea52d2afbc5b10c0957d61aa839cabe7017c2178034abe3023c0468dd4a98300cc01894c0abdf014413a95ed8d3e18caaf5c1110906147c6b9851709ea138a393c7270c0957a6309866b0c69579e12b831d051157960879116abc711e404355e1801e0054456440b881616942d086372bbf0ff420855d58d2e569a8dac37b2baa01948da55dd894e48caaedc321051d57662d5935cabaf059c0c5440b8dba16842d2840b082157561bb837b03fa4412ae9c7170bb2574627f84aeab9f1b842b455cd8b8a066c3bf884aab9712b42cf55c98a7615aaae3d3cb0cf14a562659294ab8b0af41588198a1df080c04a811521dd07660ed81d8ab871a841a155c18abe4c12adfc1cd0359450e031914291ef025c04982f511ed1c0e381851eab7b19648fc55bb8076047c0db80ff0336555c03c55b983fe4c52adbc4ef1c8d56d604b831d01e956ce27483f3089156c608f81ef033547ce23584bb23e556be2f381f5271156b609693848ed700ec3b555ab87de11942a2841cab53042c27a84cb017a008425755a78c2a1a3a747c38d1d1d4d2e2d5934aab4b49542f555a387760f4aad0c4350d3e24baacfc61b24c156761dc9596ab3713c412288aeab3304fc490559786a20e72929c5b9210514862b985209b2b01c403685370bb215ba531cd7d0c86365252dc35507720dda509ca5b123e284c3368a629d330ebc9294a639d32296e5318a5b2b2b1bac78b55938d3e56468cc8638a4c31a6c930558f8dc215aaac6c435125d554e32f951a84531ca411452bd80824af2a54c0b929514eb635093aca7cf1a249f352698d3a49a299fc3af267d443607e910ca70f11dc9c3522d81f648b2aa4c5a92a9130762d78c1ca4531a7caa952018e4e385a0f1c10b03c5434618a90d09e7f019c79f503b83e648a271fc10b2401137e032903a89bb137c38684dc915f190c4578e3eab171e9c3a78077000a09fa9ddd3bb221d51de39f88850fea421ca3b83d8a4fb1b9c93e5589867e0cf407a49238b62248aac3c5d10bfd561635d8718ab070cdcac0d4e50de955fe0ca8588aafb098c15082f4aaf704fc887557980ba110a844d089221d55de38c831f0a260e9c09881acaaeb0c6c97849a78e461c6418d89a6aae7059c0c453dda7ba33b42bb8d12aae30bfc17e833d059155be16f83a6aadb1a3c8178668aad7024c04c84e2aad305acab3c56b2a6a15a2ab2d51f27850e1e0b08386aac71b841c25561820a02faaafc617085e18caaaec1910315551606e822f2a89556e31d86350c2e110aaacc6df0709555e3bf874aa9ef14942a54c6198c253daaaac5b9029e5332aa9c61904e218d2aa8c2032179553e0d2814703d155361af90bca4b30a9c92c4a099412247c2b98a12aa970a9c16b55498b9a25327cdcf4b1c460b447cd4b1196262c3c20b8b10aa8f0a848e14f898e1607aa79bc14d00c11b6e7c486db1e6d551685e81e6aa730264a9c5543aa3e184260ec1a5183954f6079953caa830c5c18d868eaa47185431a95232a7f017c31950d781de435aa9ec0e1068154ee12882c68e5b1b7c129872ca46f00bc91b553987fa00d2a95d52b192615d464f552b8ae654aaa9bcb6304f234429edc18500da4f6aa93d527170d53b633b82aca75310242574c61a9da15dc630522f8dd24ea2899c11f23ae44cc91755358a061182a50c5af0a7e0694a50953388221692a50c5af2942168425881a520cd54c60d085a098c3316462e857318c154be5ab8b670ae22dc275bd51f0dc5362601d80789aeb36246ba8eb71e6154b6134829aaa5715dc647552984d2442aa93cbfb054e30eaa92cbb50ae62ec2a91c6150d2644c431a551f86ba547a8c8c05923212ee65dc8bd90ae22f2aa90c1610309))))) (q (q (q (ReplayFast.packedGroup 6 0xdc2b79c0ef05125c840b2856c80eb5bcc6d6970100e95bceb79972900e95bce0778289006601d4b799761ae72372ab79c0ef051e5d0c0778289003e037403a808704b65bcc1475729ae52372c32b86591b9a3704b9ac36f2e3236c40778dc51b7a5d840818dbb1b720e348fd572981ba03bc145801f2e69473e2788dcc80eb03bc6a7807526060a3c6d982992e5236e46d691cf23f6371203acdcb1a9e018c0f680dd01de18f432b86591b9a370427880751b5a08241028dbd1b5e36c418a808d01fe26a43af8dbf0f425da414495e7048636dc15582cb06620d146dc576981d2038c1429729070205a495b8db280eb372c32b8dcd0cb237042788d4f00ea353c06e80ef0512093c6d982991b720d248e7cd4f1b760a646dc83e1239e36c203acdc11b9a18f40f6836f02ba1dec40a844f08a201d4007801302be5d9e18a8dbcaecb03bcbb1d74305155d763bd8815089d43de87b95b6a1a343446dc48a986de579c6db830f011e03bc144824f1b66096c00f828f0d46037445480872e425bce6e284830cc122a66a788a91b9613c432c8dc0a39f372c6a780ff1b7a07b40778063239e0dbc6aa95e7051e36cc6db86590cae37046e684f12e561d34b829612a39f372c6a780ff1b7a03bcbae8db3053236e48e78dcd062a5d846e0865905164c3c6db96f3011e372427990eaa39f03c406e80ef0cae47941a486bd261e0ecc8e7576183da0c54278975f89be43ac047800f1b6e114431e930eaebb372c6a780ff01de383c9818dc10c7a195c6e684f1135218bc6df575babfe36cabacd5e7011e36da39ac123011a07b40778734aeaf0dbc1445755860e0c546dc8dcd022e13ec8a757538642141435e5327a64e0572ba8d20508c15d3e0fe806506e646dc880815f0f4a004414051b7801600348db574d86020c646da8dbd049a0dcc828d05105014a366e680f301be13c427984ed1b8a37046e48dc308ba1164ba6861b251a4b6aba6c45920ee1734829574b85ea0b3414c8afaae930f4440c87930eca1fbc1b7837f078e462c6d683971b5e057cb78811b2e5d5d1e123830b052a09faba2c1171b895d0e32b8dcaae833714b9fc4771b955cf61b98dbcae77004413f56019b5a07c49a884831b954d468238dbf0222021c9a88dc12dfe204483696011b794d460288db32e0236b46dd81811b6207c46e5824500424d146e683131b8a47fc6de863d06e64d44140573988f619649578460ae6f006c06c97359b96021c2418dc4ae6701ac08780f4ae630e5cb97c1b503555cb60f9830710315cae047830d22014556182830b1b7245546db5729852a36ec1bf8db4a56f100495b572780de57fc03b8db3006e093c01f8035080236fab03c1fd1b760dfc6d6430386020c0c18283091b6e36d4b038dccae4b0b346db572384b2095cb775721ae42007cb918086ae430384b90972388f6372ab90c03308c25c7e32c8dcaae3b4464b8dc3e11b755c660c08dbaae2f0dfc6dd543ba876021ab8acd551b65598627f9660ae2711d4846571185260a5c6e58db31a9e43cc6e254b5898a52d2b87c59b20ed5c366d685651b911ea63d48daca66f0ec499b570b853236cab84c1792e0f353cb82c4691b8d5c0e0f98dbcae0305e46dd56ff8c860fbc2788450adfb0bac8c856fb8cda1a7c7cb56f988e64d12b7bc3b7015a07aaa79d4f3255a5292950c14f25415bd67fe84671b492f565ea8573178d5bce2af90b4ade303fc10f56ef875e0e8ab76c573180a15cc09f8aceadd7334456a813f18155ba65d28ba90ae62ebab73c165031154c62d79530adcb16ec26d56e39d0612ec6e242af87320abab70c02108c15b7e0f8815c90e703e443956dd80aa054ab6dc05d02a55b66987930b05f95b4e86984df002611226cdcf4b1eee0a546cd54c9821e4236029808693870eb4a6443bf876602541c6956f077d24e64e1893893ff04fc6ee49f38d3a5b4a4f3c6f7211a40724e1c8d113fe27cc4f389c32daf0a9c04c8093012e02540508e071baa124c0ca89daadab1c348fe56d38b6e10ecab556d1866a5b3e37289e29f1f124c7c756cd8126025c8c756cb886a47f25d1c4931746161ab64c093012e1c1c38582fc9ca30b441678e50a9c70eb4a7156c78d4240f2848d0910b19388604c80971c415b1605084c2ad87086c4f156c18d3a4c84219956aad7f0d6ca715075812e02541ad9074ad7b35547f956bb812e0254a2856b983720882b5bc097012a5ad28bbc097012a45dab5ac3ad074d596630d965894d31a7453456b3a51e47fc27056b1806600c41b256af8d3a18cab31c6132cc55ab60a48163031146662db843b233249a28cec3b723395aae1d796ab056a53aab55c0350352535ab54c61500620ae41b19261239241d428081a9095d4eae34f844127554cfe15c83af267e5a9e17e96a5821202f2b51c61904e249a2b50c3a10dc55a7e2ec8716ad3b1b9443e569b88ae15aab4cc11d02b52476376891cad2f379c5f5569582ce0612afed5fd00f15a4e07f8078ad23202c41a519dab124672b47c4cb021613d428d568d84721802b45c30504fd5a263ab9222ad0f07d48d24adb99d604fc56d56858bca1472b41c4d524615a063ab80a4acff07f498a567d82260bfab3dc22b0ba61802b3ccaf1027e3452b3bc60d236904160858105091556ae02495aaaceb0d44153839eace7) (ReplayFast.packedGroup 6 0xbc1b796011b7205a414495e70ebe1d9c0798db70efe20541cc819d0afe4b6c25b8dc307e611423aec75d02c636b43bb973d1b691ddeb8f8776a51b058c6d6802900ea4a323bbc0310eee5d04230528d822e36f48a783731b693f2e29d81630b7e15a23aec75d0eef13dc6e2475d803a5d046e2875d27ee353a3aec75d1b7205a4018974108c218f4102877720da562c7e5475d9b8a00c4ba08461004600a403a875d022e21fc87e915125191dde0b18dad0236056a3aec1631b5a046c018875d06320c5c6da8dbd1b6e3714b9f84610c7a35ec3bb8d848ebb058c6d68205023600c4011802900ea03d4b9980f70226353c6d881f102ae057c836808d00021d3c6d78079026204cc3ae5601863200bcbab55f9840a046c017815f2bcb0dbc14653bf86be4efaa76c7850fde1ee43c087a5049a0dcc155827d065e462a3aec4631156372a0f6c75d228618f401f81eca8bf1a1437153cd89f637129a8c6e3269b194c6e54205840a5d9c6e652fb86be04b497d4205840a0c040179762a687196c37152fb9c9642041d551558626373403a84fb22a94bce1ae945f28c94b0e27884ed1b8a37046e1809910fd483618d80f50692141c459512d9b6207c41b780f701b236e4190807500e604646de975507a20f2c6e587eb0cae1d34981975aa23b07c408d800325865cbc89645db862e176a884d71d1b61409e241811700ea01acb9b90fd1b9a44246da97191b623cfc6e481f5204d442608b84832bca50ec1c68dbaa1fb0c6c884466787de13c4232863d089620543a9803f2d2636c487e8db50cce5c446dc50fd807e0fbc27884650c7a112c40a875321fa36e40808078a1fb119401f9693223a36c2333c63d088a1a8cb8c8d4f022e36d43338313241a0a546dd8db30bf64bcc17682df05d236f40798db70be6093428f817708fa36b46df8373050243f4b7f520d8d4636d431e8dbb0bf64bcc18b82cb2ce636dc3da96190cee36fca5a8dc2a28308046de51279b6e090c864c30f29d943169878db49e7f371c6e5811109f25c646d8806b00ea3cfc6dc973701ea453c18d8db51b7a37340f99027ae024d446d64f3fa08e43cc08884f91e7e370403580751b7e0fbc23290c51b86026407a8dbb06065c646d88103064a36cc0bc8dad03e243242788dcd06420c7c6da8db705ea0a4c81350c989be1122862cf3f1b8236fc23283032e3236c4081809109d236ec0bc8dad03e25b4a813c2cd15f53cfe79f80211b96415c6e24f3faa6a3cfc7e5d71f1b693cfe6e285650e6a37349a28dca95f343246c24735ae3258046d8407580ea37121edc3112e9d0abeba78dbc840b36d41888dbc83db36fc8fc8dca80eb372c1028d4f2e3236c403a8db5045236e4182810303d908a624180f101ba03bc1a291fb0a3e409cafc41ed840a353c24180751b6a0f6c6e482af0e6a02340058daf041236b46de81ed06e608a21edc3db041a36b21edc20b1b5e36f403a8db506e6449c114c77704510abe27782af1b8108a66de80751b6a08146a790f31b66091424180ef269a0a04149863d1b7636e41ed91fb045219ca39ac2051a9e5c046d682051a9e5c646d880751b6a3cfc6de41ed83da4412102c2051b790dc68368158855f13cc2758dcd1f96370a102cdcb00ea36d40f680ef06221cd46d68209041a08146d78dc91b62023407f82af1b722be4862879306e1431603a8db500ce07b497c88191b8613cc2778dcd1b8211dc7e5c40326892be61e791fa855f1cd46d682051b6203fc1068dc900ea36d40f6829707a20abc1b8c2230bce371a157c7351b5a08146d880ff041236bc046820d1b9201d46da831100ce07b43ca87930f4220641b884ef1b9a0abc6e0473580ea36d41b981ed02ba01d46da8373062207b407787790fde432439a82971b7247ec454c3cf07951cd603a8db506e607b40778fcb269a43140808db31b6e36e42edc2df24190fd698282c88703131428d43718196035403a8db503da13cc6e4820d0f5236f2157c0cb01aa01d46da81ed01e216fc2758dc308061ea41048daf25f64d0c33a8db7049a0aba0b4c103020236c4b8c8d4e80eb0fd403a8d4f2e2e0dc203ac16907ea08146d880ff041236bc6de807501ba03bc03b87490ea21ecc3e383810512579c121824f1b6e36cc8bc82ab228236e21c0d71707e905a61fa80ef01d2038c01e803f1b6636fc1278289070205a495b43f580ea36b439a8dcd07ea353c57c88a90bb5434632c828a95f336b403a81ed01de353c2ed80ff1b8e0574836874f00fe01dc234803d1b9637047078db28e6b5d941fa91af049e095c6db825900ea03746d882031b5e0eac6de8dbb073258846db8db31b720bd41668af88bb736c46de82071b92080c6d780ef0bb60a24bb2836f1b9a438427983150ef21cd43f7810121a1176e6d88dbd040636bc03a80f101de03a40718d2b04b2095c6db83ab07324fb49e68a7887eb0dc4b8c818706fa0fd4902976087eb5c640c38dad06e20dbc6d896df0ee61de43bf87ef0ada37041b8837d06de5c646d8807504164b0c1fa82572eca5cd46e643f5841636bc6de8db707560e648c591d70436174c59b437180ea07b406e80ef1a560a3c14495e70c7a007c12d82592e4236dc0438dc108c605946d696f3041636f46d792c307560e648828b1f0ef626fc2ed881516662cd4226852507ea)) (q (ReplayFast.packedGroup 6 0xd0c18b82cb1b6e093486445db89e222bcacd824d1b66176c6db476586065c1a25bd1171b690b8e6e080f305c60d2425b8db51b8a0c0c6a7971b1b6203fc27380f301da039c0318075113e1dd427a91551b9a37246e181f50122203a25bd1490e221c3412a84e701e6372cb6c86571b8a3b042fd84b7221117eeaf390c105f912de1818d4f01fe1c44386815f00ea0a144d48dbf08fa134428b9639284618bcab842e381e61d9c1a284e701e60c0c6a7806302be01d4165887f0e1e0b8c1768db71b66023c12382951b6a36ec2fd8db103d636f407f81f3096e0c343b291150f725c8c155890490ff03cc43f47679b821d9c6e2487f86921fb686a8dba8ecf095427380f301da039c6e583031a9e01d444f877509ea37341a28dc91b861d9c01f803d1b7e1ed63178db28ecf0b2c3b38db50fda36cc2ed8db70cee1ed23f6ce43267221fa3b3c3f308a2203440887a10fda1d9c88a95e7224d1d9e8a097670ecd21fe165824504dd095612a8db50c7a372c43f876f1b9a190c6e09741251e37149c3904909ee0d0c3bb921890ff09546da863d1b9621fc8f28dcd0c863704ba0937f0ce51d76b49875c90ff09546da833d10fe37123cfc79f0ea121fe31e8dcb00ea227c6e686431b8213dc43f8477005a118212ac63d06324c2c9878dc523f60d141d9825486070c0c6e54735810e4abcb7043c7878e06aa181cdc50606409c6dc43038606227c6e697010906044404380212e721cd2181c30302d2227c6e684832e0236b4b8c8db11e7e372427981f11b82415c00f805309be36fcb7f83ef1b6a114431e95e52ebd24160d58dae896f36ec4828db9061a023c07f836f06fe36b46e290eb022e0c6403a84e72586453c25b8dcc920b0c34150808f2e0603fc1b7806f00c6057c03a8325120a0a646dd8dcb1b665d2412784e7218a44a403c90fd1b7e017c88e512989ce01bc0af8037007e36fc88ed5392b7a370c2748dc0a18b0f443a490c50fd20f1e1cb83c6a1fb11ac6e350c582be01d43a4874f0fd21e648c596f12e5e36ba482d70306de36e40b4815f00ea36f41e88905218a36ec1bf837d1b5a5c9c88e930c920b36f46db80951b5e51441cc8904a18b0dbc0b4815f072e0d6c1e387eb0e9a5c9a838c0df260636cc3a887c71b7a43146d6837f20e143163a48dbd01be4c0c6d987510f8e439c0fe913b20e3406c6db92d322f236c23d4cdbd1b5a07f43d448a989e2371c184816908d222a46db808f20e236d4b88872ea0e3371c23493671b7a0dfc6d681fd2da522a6184816911524c3cb888db49f9711a42358dc11b7e13dc8fc4ec1822e186c07984f5068a48ac17186948e6b1cd46da4e3d8c2a18e257cc03d061205a4397807b1b6a1d2403787b315f134ae6db81f32e552be603a830925621cbc6db95b51b6922a6234872f2189227e351889d9a5637ca409c3fb2df11f166dd811723f6435435083448eef146c2d9851e8ecf0dbc8fd88a91b791d76b8d8db0855f07d497c4205822e43f206acdb11a9e08141578db91b7a01c46e084e91b86032c06a806f1b6a36ec07580db09ce0dcc8388db3068a466c1768ec10be2131c28e4205896e01d4102831b0ee912de0af802b003600b404c8dc31b9613a46e0865508ee38f2157c06f055d08166d88d4f1b7212dc273807501ea08146da912d1b7a0f446a784b7019603546aa8dcb1b66195c3e2901b2e4912de19082af9b6a08168948dbc82bf00c43ae8dc102be36bc0988133040a139c27884ef09d237346e48dc30b36517c25b420582be36bc0b18dad040a046c011802900ea3f2c6e4889d055e37343b3850701ea371496991711b624c8c6dc42af913a3f2c6e481631b5a204c6da8777040a1d741578dc0913b204c6da875d1b82058c6d68205113e22741578dcc913f03cc4098db50eba37040b18dad0236031c0b48dc51b724a3418d831702ae37346db87790c862be244ec8131b6a058c6d6820502360c7c6de8db703fa0dcc8af42af8c860aba409c81302be36bc099813126a1204e40983191b7205a40b18dad1b7a07f418e8db7011e57e2409c15f1b5e04cc018801d004600a4017828905164d3475b4777804600a403a80f701ea13e46e2476782be36bc018802f011e02446db8dc30a021a2416481a9096d0f8640995e108a1057e0af87671b9a008c014807506360f84ba280f487c31d9c9e68dcc82bf36e46de815f02d20f846da81631b5a227c0b18dad004600a403a84e701ea371408892d31a9e44a46d8415f82d21d9c6e683e11b6a058c6d681f70eba3704102811b006203cc18f8dbd1b6e0dcc1cc94ed02be0674274857f1b861adc25b476787c236d40b18dad0ece36e40b487768ecf1d9c3ae8dc107c236d432181631b5a0c5cba68db68ecf1d746e083e11b6a190c0b18dad113a5cf43b3489d82c636b41f08db50eef5cf43ae87771b811d9e3ae8dc102c636b408d8023005201d407b80f51b8a13e427a8dc9113a370a1f0c02f07c21d9c0b4933b1b711d9e0c783e10ece00bcaf2815e8ecf1d746e08163005e13c46e68321277e0a421f0c163005e372c3b381691b8a36e488a8319204e47ec1af83851a9e0f8407f8db08ecf18f46de8dcb0ca6195c3b3875d1b8237343bbc4f102bf058c6d6808d03ee046c102815e8ecf1d746e08dcd09e2058c6d681f7011a0194102811b0062) (q (ReplayFast.packedGroup 6 0x35400280df2e2a0c0c6a781691b72001407b95ff0ea21f1c0f68db722f236f20f6c0d5001601ec6e0971f203500f60b48db900160c0c6a7803d2e1505a600a80050606044c0c240d580160dbc06a8db5002a36b400283031a9e371496981171b6221d46dc40d586de034c00a8dad000a03dc1818d4f007a36cc6e281171b7239bcaff407b802a36b4002830309e213bc6e292d300eb373406a8dc8807b093c00280df0516372c7078657239e3702005c00500f6002c1818d4f007a0a6414b81691b66093c6da403d800a03dc1818d4f00c600546d68dbd03fa01d488087a521da00f46da837303da00446bd403d80160c0c6a7824d007a36cc127800504fb037c144424d802a36b46de81fd0606353c031800501ee01d4871415f8606353c01f815e80eb002c6de80151b5a001406f808f000200346db80751b6609440b4815f0e92437c0f68d551b6907b61b9827c82d3001406f83031a9e0a5c1448db482bf001407b830300ee353a03ac00b002a36b46de83031a9e0a6403a8db506e6240203ad759001736f4002807b02d202346d7800b06de00546d681fd000a0c0c6a7815f00ea4b4c6d883d102ae446c3bc81b50fde0f1a0b4c36f002a36b40fe800501ee0c0c6a78063103244043c990ed002a36b40fe800501ee0c0c6a7806302be01d46e292d3022e36c46dc90e107a240ec6d797312de101fe12792b680f75d146dc4015800a5d141818d4f1b7201ec6da8297002a37042b18dc702d21d246e58dc5000a03dc06d80d90606353c0af807f2bfe01dc7e58db3006e11743f941699b8a212400a8dc10aca37246e38db900f636d418283031a9e001407b8063022a36c40fa85e7055e370c2e485c709e65cfc2bf8dcd251e1abc83b40159b7201ec6da83050606353c14b81690e92202c86f876505c609fc00a844c82d30c0c6a78db900f636d414b800501ee371c234807e80f7001406f816700f637042b18dea80f7059c6dc800501ee037c1818d4f00f61d24aff971480f7059c6dc800501ee037c1818d4f101636ecb848d551b660a64aff90710c7a113c27897431b9900166e2889f0556370422583751b860244002824d00f636d4182816906ea370c04883031a9e0c741558dc109ee0a5c0f68dcb0c7a3f2c6e34005863a093403d8db5060a0c0c6a7829702d2018c456800521c5112e6de81fd04025c321bac2ab1b820dd431e807b055637041268dbd063a36d418281692e9e36b42b2871e86eb5cfc947431d849a01ec6da830502d20c0c6a782970f520aac6e085651b9213cc44e42ed89ea203a171c64311390aae1818d4f2e0a093403d8db5060a0c0c6a7829702d21cbc44e42558b2606b203dcdc504aa36f418e8db706423734180824d02d20c0c6a782ab08c60b8c6d9807b1b9636ec23b847d1b82371c6df8667115101ee23183211b9a05a41818d4f1b9611dc23e8dc11b7e13c41f7803f1e2201ea171c08f00c600f414c82cd048e01ec3a487510f661f1c958912506760ef435388188557372c1558dc10cb247fc2038aff26d636ea155c255063a0c8415582e31b860ba6aea94b485c7095418e8db70642373433b82ab01e609341818d4f05c618bc6d9876515f10b8e1818d4f05321ed2155c3031a9e36fc23382ab04aa0c746db824d064a0b8c9b3974b1b650b8e1818d4f1b7e119c01f82ab04aa0c846e684f1063a36dc0478dbd0602093417182991b6622a46dd42e382d20c0c6a7960722850aae12a83211b9a13c418e80f3049a05a41818d4f0c7a194c1718dc3101e36fc01f83ef08ce0aac8ae42e39b9a36dc19283031a9e123c33b869505562d542338dbf0c5e36cc17a82cd16090aae1818d4f053236cc6dd862f1b7e199c6e3425580de09340b483031a9e018c03a8dc521e2370c04882ab1b82095427483f30532227c6d98dbb1b9a4c0c6aa837f061218f46de8dad03fa1cea155cdc500de01d427b80f5005a372c32c847723fd09566e2806f049a0c0c6a7807504aa372427c95b501ea36dc44f8dcd0cee0aac2318af91b664c0c710892485570c0c6a79705122109561818d4f2e0a13a4048824d02d20c0c6a7889f1b9a0c248a08375228618f401e93031b6509366e28db900ea372c17184f7089636d4176807122a236dc12684770a3e1ddc44f8dcd270e09541a195c3059636f417487a30f4e1e8442790c90556370c6d7928f1b9a1944b3992c92e1e15fc4528dc885d30d0c1818d4f2e8e36146d9836f05d236ec9f7839488970c6432c8a5c85db372c17184f708ee227c6e6807500e245446db830f0eee4e1c25c82550fda13242698dc31b7e13b433b83f1093a207c42886ac85c709546e58dc105c6371444f8dcd05da12dc28d87770bb61f1425c84f10606353c18b8db70fda13242698dc31b7e19dc233849d22a6112a2edc3f307de370c4078dbe896f11f46df83ef0606353c23e8dbf007e118c278844b102a1d4c3ae42ed896e372c6e282e31b820c0c6a787671b86203c6df84671b82372c1718dc50ece370c4078dbf07de227c6e684f104aa0c0c6a780630896176c87f82ed069236f46d8831701fe34aa407c47d07010bb66e08dc5113e37342788dcb05c609541818d4f052a0d0c6d98dbb1b7a0bb417485f30a3e11f40bb8dbf1b5a0fbc1b981fd264d1d9e6e0889f1b9a13c412a83f30eca112c40687a10692) (ReplayFast.packedGroup 6 0x4a241a18d44a07716b49ae4b1b9e8a30248fa8c351556086c8138b1b20530cdc98f5027a3ea30d47a28c0916361c8419b929d182e15c4614909f1b6a2aaa7e5c6a11bd13f1e32a86bc9f131cfc42a8df3117e17a27a2cf4518763d7e8ee86a30dca37ca7a2cf5f1e8a305c7c3c72925393d8eb2d93e89ebf53547af885523ea17a461a4f5f9ebe39146144f5f86ea1c948fa8c351ebe3d8642a88790bd216fcb2d87169ebf47d439f86e518764a7428b8d4c9e8b47d461a8577252630ea7a1c7c105b910de0a884370ab13cfe98783a29e770a141304ec18b66461a426c1951099390e96f86f49c7b04dc8354e158c2649a2707c5b52d19382e35082369bf70cdc58d479bac36146c2fe44a3827e15320dfc13f037d0d4e2d6869d094610b4271426d89f6147a003c293048a019c169804301161e8c00387570f361cc48ba826d06a604e46ee4dcd814240a416e46958d5e48ac34a869b205d372e30d861f0591372609783649b8f5ac49024dc5a6be5a7c40992989b870afc1304dc18762069c1d24dbf8b6a18126decf5707323da26ddc33722b135b62498d6d0cf12f263738a4086570cac4178bc89b7342d4a8d4d558d3237a25e4cd55179219c45d84db786b6499a1f4c3e9116536c613190169aab36c43728d549b6b086c67d4db197961b9c6aac32b25112dfe13c8f5c8b0f1a5c71e432b97920cac5bf85730bca2ee46aa96e91b622e5c1c681670b0e558c3b14db197920cac5bf85e51aaa5ba42b98b870e4a36c26d9c5d9116536c61a783251bba04fc54c8daf876a08c41f54dad8dde0dda6aac32b0ae62f245bf8337160d2e3e2ec938a96ff2dfc19b867115f52dfe949867117410dee43d833990ba3392195cafd2c8e0ce41958ba525262bf45e48d55178e2dfc1bd8b8f0b0f0e348ee83892176546a1bdcbcb0dd61bd444787d5112e219c448883f04f20d3ca7c837b03fa161c6c2c6a323b9161e0aa8bcb0dd625043268647088a5b4c36a856d09de13a42ec8587178535565e4866d17612f262f284630ae215dc5dc9293174a591c2b885e50aee118c5dc916325260e441a1866b15fa2e3c2318bc70dde09e46c286a30d4a2f2434b86152baa4944a3985d91aaa579c94790431ec211947af4d858d8a21ec3d6885d053e11a43264d5595fa2f1c5c782791ec6579caed868f1f8e1a945e44d4f9c2e3342695c1f10441195e32b95da960b175457cc6b90e2d2976219962687d31c941f483e72aea1c62527c7df107e4fc41ce401589da005251cc09b059e1b6a4d4c02f006629a4a7f48378e5628e2065c579106a20dc40587970892034c0658220924b13bc2f384492d2215e2488c80d0e96112406580788b8b13ac2f385c4920b11acad791072d2522be08f876a915b13ac96848a983ce01540f248a580b6015c0f4489f81b2038c120489d8c6647a430b940490ff49748574877824e06b243ac127040606b2428c107109f015405e481f8d260bf42808e04901f1a647a247ed936218da3e2c69b05720ebc17e47b58dd240fa3d4cf871ea60a546d547a7a846355c096930f07151e9637a833722450a7637a91210539199e309866d10ed19863ae86670dda31cc8ee8cd30dd6346c5b483370e3e178c38c870b0e121b4c33086f91122226c3e587fd0f4a30b41b483d9026e084452f84c903ca49ac574813f1a151e963ae86670dda31cc8ee8cd316d21bac68d86610df2226c3fe88910f96059c19b871f0bc617845278a130da61b7429d85390abe19a49798287006a30b407a80810eef0da41ec8137235d1986376875d18e6059c33387190e121bac68d8a4f14261d94685857519e211646c9866d0cc11d96297926b2c7e15540a8814908ba547c9a4475d8cce451a39dc3b703c91ab629c845d0ad5199e35186ed23ea31cc3ae8cf10cce1c9438a8cd30e76225c37c85752c62342a333c6670d761ab48fa86b91a3a1a8c3bb876519a51ddeb2586ed18e61b943bb475d8cce1ab48fa8d1d0dda31cc35c86bb0d461b943ae87150bc61d9466987779116293c50980f50d9e21a43a1867b0d820a841928d57194a0a9c5e683b30ecf08ec1f547658dca1cec445475d8cce47d422c86ed27be31ca39dc7430d820cdc5b4472fa16e0e8a333c6eb0ccd1ab637586af0ccf47d468d465389ea132c25945db813213fc977407580ea38546fd82cd1c15171e383870f07cd137610590bc89930d6caa644b7aa361a3a225c6e924b110c639583b5249d102e3108afe878f1a8428d407f80de01fa1bac52f2c990dce050942085ab0b548be836686e310c48a6431d8d3e18e2181c6a32ba90b8e9b2840a855f1f34a4642ab824644d213fc69b05721a4a126c4a723dd07b634c86a1033105a61d8920882bf1b9ca8841598d4253f206ac1272b7d01ee1da83ea80eb01d47c882d11e8501d616982cf1e7500f63848f88802b0fc4967400b89ba1a8483b85ad09c9001608482e125d9000e00a8303030a000c00281131b720c1c6de4003800a002c9698002801705a46dc83031a9e0a5c01e8db48007002c1818169000a046403a8dc31b6201ec6e080151b5a353c06a8db500061d2487390df2e7e4a3c31e973b02b101d600a8dad060613b42758074800736c406a8db5002a36b41818d4f02d2001408c8db9001601ec6e080f700ee057c0018dbf209218f41b8958a81ab)))) (q (q (ReplayFast.packedGroup 6 0x23144158dd115461d946048aa8892f2a7c53a86f115360e5437683b90dee2244447889b10561f543fe8dd114b60f4c55182930a5e3d247f3862f0aa90e7e357922a842b411caf541c1821a45a204fd31f25a20edc04f83b3042a25d44b2896d0382231210ac21525a21bc498f809f271e5362154cc03055230b210ac13725a20edc1d9821500d601b482d8184842b085498f92d122860edc04f83b326161c2ca6c839f092e30945538543032a14aca13925d186514ae9a68890892f059c2b98c0115462c4c38c871b0d46125c29186d50da24b942b58763112e111461388670c89125e2df821b032a16246dd8846873f30b42b98c2285532b5c5524215813e379c1db8a9b263e2f9c1d992d117c22fac0e0c21b0ae62b6a09cd51f006a188c4df409f826e1c4493592d1076607046f386f10dca294c4f589ef189a027ca77925d290e333204fc3b30382379c5298c4d2616450c66483b7159606544f789eb26a2148c368809f199e18549c393390dc60ff4a8f93ad2ba217e493a409fa6160704968914307660edc5298ccb19922b2c09e813926a2027c29586d11bce1c2c91e8195027204f44f489ed06a2565c1cf830d05524954399858b0fd620fc42a85eb042a0f2a04fc52b0da20ecc1db8acb032a27a44f683510dca123c2c09387199e125c91e9597073e0aa404f8733042a0864b955387a3920a8491e9248a6a30ecc0e083b714a64c2c8a18cc9159606549688ccb0e163d849a6c83f16c94ce618e82632a114cce303932694a70ecc8a183b7038204fc566852525a25bb498583512666098c37c889110564cbc207831d0b0e184c5698a5315a14cce47e930aa63f04dc98f48d9a6723b520e0c8d9027e4b443888137038249ac6f386e50e7e2244999934d18d54cce38781c12616450c388813724d623f413188e511b21b9439f8891027e4ccc0ca94271a194d369688a13147a4974a138d10a693086c76a48e58cda3fca46cc3b70e2204dc0e0926b1bce1b944728ab311b2521c57248d9876e235446c925c91cb4b441db81c11bce4f1c5098ab711ca275444886f50dd62bbc92ec66d24b93eb67a48fad05263dca92ec70f245224bc3099514a41b19cc9b24dd78c260c7256dc6f91132216c38595a495af1c2c10d86f91132216cad241c1a9b21c4409b926b26164b448a183b715ae2b6c2ba8d0b15c606540e095970fbe1fd41e9833716c5070656b8711026e49ac1db92d115b615d4571930b2286342c0ca8a3d1bce1bc4630816714120ebc385964b0e3206bc0e08211037a0f440c28d731bae043c90641c18dca450c96883b71a162b8c0ca925d0382026cb6783b725a22b8c8a18d0b032a0c9447e957d24b52b5e388813724d6450c1db930b0dca15cc2bb8ad719d20654999533984361fec42d85eca6675b0c47e870524b60c941318791054248fe17a809b247d4c9e207831ca63f1c44935530ba9b21c441d983af076e4be4968813724d64c2c64f8ac104362ccc986c3372d9d4c2e2b98ac5027e2fe297cc137157a2fcc09f926b19094bbe207826306394bb62198586a5bf0e540c352db964e2ca49278a76a5ab0cdc59452d3866e2a1a968c5d1259d49169228632a59f1c2c38d52c3986242bc55652afa53a2afa94ac0310042054a8f2c019004601ac8f2528d937e4964a8f5267aa6a364a92cc3fb2c7d493e0ca9089827e4222922c9b104e618ea4c8d229132148660ca9245221d473e8e78796987b30f4acc8bf2a41317e49d4856aa3d3353c6058cd92dd63aea8f3d5630ad547960a98188a39f43b417c51bfa0f65b6a8d7c0f9237d3aee75d8dd0a337519c0df5171a10e45c28c5d0b5296545e604d832505e945c6b75910f1815457e7228c24814f03ec053515d877257d265cccc3082e32e28accac90ae22b3a8aac6e70dd22c4a8a4c6df06be26428a1c70b12ed422684481bea283058c6c9513b8c7211cc31a494d8a6e17644a651358dfe58cc2b5431186220c347ab5133a4d644b67678d54929b2534894d21b0ad1449e37083f4a24715dc5f151218bc24b526aac14902a200d26a2c1ef1a891a5630d8694970b35545c247a786be1e9a88ec1ef2b75241601f8904a2370ebcb154235876a08d288bc08f2c893fe60178ff89e6b13a479a5115822e09b2707c72b1c1d1d762f2875ca213197cba950fd821e50ea875c11723cd438630d9648a1bf03e4afd50d589ea4a52862c1b72b612c163918b0493f316ac4fc485183ae214243ac1c710e942de34b91e8a0e3022caf841b3841206ca835c10b2d05415e37390e4a07b0d84a7450278806513a7fcc01d29413f2e0fc91329e8b0d74a3248fb8d1a1a4c28288fa9bf7041c9184df98dca1ba46184da388e246ca6a9cdf92372471a6a6c10726651fce02d87f29a8b03ecb5c438189ea0e0212ac20b024e074412a4c3b8b36418261acc352dea11a42328da0986b401c7fc846b1b4530a62d9869d0a1e2c6e21984da95572c6c61d91f5186a2aac9e38c2898131bac6a94bef84364c7a555cb1b18761b948fa8c351e8a3024297909f1556086c44290a1112616fc53689d117dd305e2ec85ab26be502c4fc4b1b8e422c6c61486e71e8a30246fd928896372c6c8138d45253a305a6a2d1f5186a3d1460484630a2e35349c6909f15552e167e5819896372c6c34e903d1e8a30245c28335204e) (q (ReplayFast.packedGroup 6 0x1c441d7864510ae065c8a1820f193a34345b0821b0e16385c4b08c68841f029c0cb821b22861c2c1d78789027e385c10793bb2af61f2c3fa87eb07a9083e6218b35066e4ef2053d14325a20edc3858711075e191442b81970f120b2c0538d1b194a2da45748d0b2af61f243ea961d1c2e31ca053c70b0e22215c0538ac5193e04fc70b820f06d21f3c59b87430e321a8ca4540a78e16029c5718aef0a4a104c70b8ab7221e2a0c3e487d52c39104e47188e106a21ba40a0813b1c2e2adc37783b9150658743eb87d90f961f7c44387f7284a4074306860b0c121ccc3db92b107a5029e3858195014e344470b8c6b2b3a1f845b187d92c39029e0ca8525027e493cabd82130f921f44847878f106248ec2c492650a9613ac25d8045014e17244248754832f1e24322809f25a2450c1db83af07661c44385870f032e32246698acf19be065442b8ccb253a55ec09f85250f921f44847878f106248ec932854b091e026c20784e31971065e0cb914307661c2c38883af076e191404f8cd910ae33246438acd0f124a7465b85712af61f4442d8d82832f1c2c38883b3075e0edc04f8645032e104c165886520b2065467087890dd2496c6f982a10d461a94aea8ce290cb1c2c38883b3075e027c322819710ae353c322819707661c2c38883af10ae33343c486e910ca333c447c73f10f2259a432c1970e161c441d783b70c8a215c1d9937f2286592c0d78c1b0e36321404f8413032a27ac4f792d10e1e1adc07a8c4d199a2cfcaed82791dc64a7430a8ee1196a3b7c10a91df0216359475c8dd308d6588c71b8edb23265b6a209cad510ae2b2a0cbd2d107660edc3c483af0e16065c2b88413111e219494e9158911f4a746414865832a493cabd85e727421f22209c3b3013e0b2c82c83b715aa06542a0870b24aa4b9c8b88840832f1e24322809f22860edc1d783b3059621940cb9059032a2b520cbc2cb07660ebc1db9143013e19143c488650e161c4444781951c2e2abc5688a7b04f23aec0a086ef032e0d4404685250dd24a745648a19265e104c39f90330fae59da50cc82b1ec1223e70b8a1890cb1504388870b111e1f5c4328e1723d24162432c5250dd228641a88ebb027e050409d925515a22abc46792e70dde210453d886504f21834520c60b2369286655e92f9187a35446e8488f8a4a4d323c4c64525a2450c1db83af07661c44385878910ae28646008c03180a223c94e8bfd0ae2214c86392e694331c2c38883af0c8a1e2442b92d12286290450c485790ae1bf2520c70b1482385c5848b17162a2c2c10d81950e8d29063858e1714a1215e70b852f23fa44d442b94c11481294619b8a5114a61fd41ec83d304360ee45f54a538fbe294c6168beb032a4572529c33704360f643fc87fb0e86216c3628bbd0bd9294619b8bf917ee086c1ec8e450fe9293e2b89028948311cca9a4a19875e0edc54e864515521e243858a75066e385c54d89e9877247b4b0e49618772397cb0e488f98062a7c0ca8bf290af14bc42b4789a5a2450c1db809f075e0ecc388888f155a302c61b821b0f1221542f6478997f62ab46188195181630dc10d8789107e4b0c973813724d630aa447c5bf259d1e7e1ba938e8c8b1c2c92a809f0f3e0ebc4b08bfb0c8a450c61881950766302c9688c370436223c52792ba92db082c0d7488f97f630c40ca8c0b130a26041dc8bf102be223c615487f8a4a06540af8a410bce21fa4b0c6e90e16257eb2e871892bb38e462348a3a736347ca788b6490af1bfcb1985688e8f0ee43a3915c8fd70ee496a46458e160ecc1db809f0c8a1fac42b86e9114623169699288918355048fd48a38e16385c3f5488f8e221d9242bce1715591fae38583b7013e1fac9b98aac8fd71c2c1d983af076e027c322879f158e2aec1dc86e925a640fa3cfc70b26e519169b98ad48a8714bc2a1461d87f6162e89084608a871554b1f839d2c6106c62928b64813f06c404f84978dca41721cec3fb2a690866297926b2c7e35541fd85548363027c37292d1075e0ecc388870b092e06c45fc8bf312ba257c10d821917ee14bc93581490aaa0e742bb8bf5084e355439f87050fea1e441ec81c50fe64c148bc439d92be25742c08bdf0dee226438d885b0b7e51b210cc57310ae4954a3641b18dca22848a192d10766125c0d88c05043230b46128525032a1b9484790fb0b1245742df8beb1146150c1ce93de8a871bc49c786f8873b11642a14219892e4b448a181b1185a06544ba83b3180a284c388852f24d605242aa815104320e74448858b251a4eda2c5c975142618742a1d42718650e763ef883f2bea0e745f586d90e8a29b2154d0a7215d08664ba8a13077216045f541b1a5a2450c1db83b30e2206c410c96cb182215dc1544219a28606c404f8a19184506c624b83b3013e1c2c0ca8543043649540d88c010ae629420d8c3b3075e027c24b9143076e150c10d896512c208640ca8711059614bc93581490aaa06c42c094c11aaa1fcc85a858b0ad658cc0b88f011da23b646b4857725ee1e7cb09458b8a5e0ecc4b2871124d625842aa8581075e53046aa870b0e32204c914458182a214bcb1f928d07f61b7c8c58d548a871b9443f452b8ae6374224bd2d1076e1c4455384970aee15cc55096cb1545125e9e8871107660edc04f83af153a450c55284971182) (ReplayFast.packedGroup 6 0xa740aa806b02ba0054599824f15664cec98793672a361c64383805105160a740aa82750e160bec0d487090e3e5754072806b26d604d41b7815500d62ba422a8479006a136c08d921f02b606d43b990cb1fda46847394015849e2acc9b3951b0e321c1c028828b01be0a7413a81a9060203941b7806b03fa005440e8181163e43d423c9245023635ec3bc87ef07960f447964b1f82aa2ba240ec24f15664d9c028828b053a05540d480e500d60576560873515d1005614e81fd163e093c559933b26ce05540d4801515821cd47d340159566093ca8d871f261e014414595d501ca0a740aa806b26d604d458f824f15664cec987951b0e320a2c06f81a90e4603cc0ae90ed002904d6b3086e30c2e26c461d813482bb2acc9b3836f02ba0a7200ac81d168e11e428e8f8d1f6a3ef425c8014968f3efc87a8fc496672c7c1278ab326764d9ca8d87190e0e014414580df053a09d418080e506de06a45998b4721ea11e48084b479f823fbc0fe81570ef21fbc1e583d11fae06047944b3380d6046c08e92450e6a39fa58fc24f15664d9c028828b053a0554072806b088a2ba2585c46300d60fbc8e8880d1022200c836842102b6057408d81fd248a120c7394b0996162c248014b0bad3205740fe8e7696130fbc3b9880308423a2a574c56b1b261b845654ae5aa36404a56ec773083f200c20f4adb811e022c0488e0694e70cdc19a8a7295af14d42ad4acb95fe559214ec1a9049e29d414e8a41049e014403593670516058407289b12bdd0a7653a81a9049e2acc9b3829d02fe2b0214eca7515664d9c4be824f2a364cec0d4826304ee01cc85b8ac103020e34af786dd0ab23ad414e8e971d520f44752429d9d5a38cc14e8ccd0a8a3aca14ecacb053a2b463528ce295971a945a3429d8dd60a72560d5592bdd2ace53a8a4e950b12e40da921e9507364caf74a798a8a249253bcd550ab129d653a824f0cda0a2c07293670e6a0144035862723ce4dac2b58aff27c129d6336816726cd10862a280490841296e3718a518a7e2942529c7630a724f82528c53d0069293e0d4824f1483184caf741a9890206a2462cb07066a2d220d4d04703523ac482381791fc506a65208475208e118c1278a4f03520a249b38321118a3cac0c08fd8918b18f47448ff5202a59fc278975c8353290423a904708c60144127806b06de3a2480496990ef610a43188433102a56cc80780992a7245240d488c526aa57549be828a949f07c45208475208e093c7449009023a293caf390c105123e8c7e283010642023c08190d309e24052527d04708c611d48048a411d124c643bd88152b66403c028806b049e54e41af83fd0c5210cc0d488c50dc6575429f94749483411c0bf8fe2943347ec079858093df4d64b6d863893d71bac97049cb84fe14049304961a18a555c2e448e38d36188c15b868e91c30ebc15c918e91b31ba4a49472f8e5e0eaa462c5012a36380c29f934283530264af3930f2a3e39d49cc84b525f606a429f81348e6b11ecb9c865900661cd406f828a8cc7417c33148b9812e49da451c10100c60c2427890e290cb0374078851e90af18843118d548fd70eb41d147d7a4ce417a3eac5750ae62ed213ec27d010d1e260a381e08c8b14dc2b4460d9ca2000a305c7192aea1c6a2e4c03b01fe01da2e0c3431f55160608b851e88270cac5e243799e6a454cad9427b8e4a01ea0e2c2b92ba9065e05c86a1280904f62e7935a814f593436e9268813f029c1db809f027a1e2437488c5032d064e9b284330ce504f6968809f2286029c0cb8789075e04f46568711038a064c68a41c59a3e06543858541027e55ec3e487d1211e1e3c451413d813e450c05381970f120ebc10d813d038a09ec7748b6e838b0de40ca81970436027c05383af16723ba43c48197075e0de40ca809f014e04f409f821b22861914490836906da311c1a68263082620cc3fe879107b20714192809b05ea4c3ca5944138a4a1ba43878dd10a9615c42078167192e18e42c3863b1b26417c658907708ee16fc81c923519350de63c4813d032e086c04f9143014e0ebc38581bf0f161e1c843908f036209eeabd8ca6841f03f4869413d827a083c1d780a7013e27844ee852f0f121c44935855504f60d3c2c08c4684f71c448ad8788841f1c443c4819386a2456a09ec1970436027c053870b08262d9a053c1970f1219148a183b7075e0ecc388870b10ae029c107827b04360de42e08ca11666272c70b8c4104f21c642e486a303263b5413c86ef069e1fd43fb87cb0fb2217449094250c8e04f41328a408b93592c38c871b035e576c75c91df1dbd170638583af076e450c3228789032e1c4442b80a7041e09ec70b821b032a1d1c96d84138e3616fc46c43798436493c37487cd027e086c4908e17163e4a745278c3e84f7065c1db870b075e191470b827b06f24a74558437986f2170420992ae8b834a7456e4379a53a29f213dc70b1c2e083c0cb80a7076e1c441d7864510ae1e242e48a79117229fc5428a7706a20ee42b8860b0dde3aec3eb87f510aa296c1bc813b07a60f5413d93230b8217a22e4c70b1c2e065c05383b70e220ebc32288570b9215c47b0860ba8a61e222e4cae51582104c559420f832e450c1db870b075e19141078ac315d62a0470b8ab508270ee4b0e87d90fee1f72107c0a70e16))) (q (ReplayFast.packedGroup 6 0x55d2509c01927d9282600c953893bb0064aa149c98032543a285c0190a15271e00c951e8a13006428449bb8032533a4d7c01929ad268e00c8a68933b00648b749478032251a4ccc01922a1264e00c92f08eeb00643ba40f5803203d2286c0190a1900d600c80348a6b006429a4987831e51a24c0c86b10c525ce8508bbd1be525be4429087284a2484131813716ca3b2c192947c92d31abc38f479ba28e1744391920709f61e6a113c0190e46089a4abc6a120e5254644989d0924f1a84952472784661c9a48fd61f0e31245630d956c921b1a64b3548ff8d4202e417e43e980320fa247cc09b03c11a56b2c90e10bf21a52477c6af26fd236e1d78ae48ab711046b7855a91ab030c4a180570b0d232eaa0912e918f0ec475e48b78ce618d23edc01914a2572c01a47898dc61bde00c91808bab16a44b9452b8bb21912290c33515f50f76357959e860717548f5425585420c0a076c5d9280103ae34d871281d3068c3c440db80325342038c42b0fb501b615c827f00d71b7cb77402582264e72011c117229d00667c9890d004a285c036806b003208c40c58185124e23e41c6813711fe01c47cc4019804a249c0128ecf0032008c0a98a171a66245450988f9116e504a038c6ed11fd00960128a1f1f263b3c0128a17123e01c4747899280e3282496b8a130dda16fc83f406f8bd21afc2df86a327d100966ca8f9300de285c1c68a131d9e00944c0896912ae25bc2b986f711222264415885b0a5604dc036806b145500969fe87cd00de285c1c6807113760d3c52480250e1a03b407594a52b32254447780db221e0dac4ee826323ba009c47286bc81b701c40378a17071a26ec524959911de08c48fb407180de285c1c680251f26284c83e80db01d227440388a35144a15cc9ca88da81d326744cc8573272a16ec46340719f2600940378a17071a41f406d870d142622443e5882b04aa03a4885807104c61bb437588e5135d09565098a1700da01ac64285bb0462288c0c281370a5503a64e489c70ae64e542dd88ca80e3224441f87cb142e41f4509807100da01ac8878137030a15ac10882310a461484abf88d481b7285c7c9806f071a284c06d89a3146a1bb42b9907e81b7285c0128f93097216f4118806f071a4ff45098a1700e201b4035856d030a15ac12a81370a461b849c180db1392261c2b9931c81b7443ca0990390fa6290c44d8b0b284e28fa037cecf142e01b4599823123c9009676780db1f26285c07680eb01d201bc036806b004600643928c9702a600940c283dd26d21c4c6bc91dd0cda59ba64bc06d01b64792642c0e9004636540d68a1700e201b4ac7938281b7285c11880da8bd74ecc2f54c4184d223f206dca170e4a285c1da80eb01b61c4c7ca83ea804b00640128c4104e9320e34d868e96371a7458d4c41942e0ecc77d45938b261c6a61ec5ab24f130ee352893e98370ec47c54c098afe066a5fbc69f2cc92f7e3758bde950b1a945554a17950a01bc036838b0dc2285a5efc6a51c852d961db80b90d420bfa58fc3b70d3e52fa515ca2b03092a1658f8a84968f031c03c4b2da37a437a542c395165a2f7c5b28b4700e201bc0368a85026e25a42b59363133a2fce3768f9897bf03a406d806d00d62a140c5814f04812cb67678b2c96cb2d1c8b18a4900d601b40c58a85029e248c82d4b47a2c62d1c4c08b65142615045964b6596ca15cc038806d0ada2a142df81371abd2d961088b32968f01b40358b47026e0622596c06d00d62cb25a3d16300e201bc0368b470ad64d8c71c89ba968f4b5ca0985d114252cb6596818a966701b4035818a965b08cc8f24b1f9f262432585c07100de186c584c6af0cd10ea63708a51057e0ea24dcc05d13712b9615c83a695bb14c48124ac18dc60e84b064ab38dd61bb45964a8580d601b40c44a758d1a1a4c18f960c949f4c3c1c14a41826654324a7c671086a1bf438387092535207667383330d81197ea3c93c48b2f464c2a887f289b718641278634884b013c04343cb879606ec0dc8e4c8797000c0db8df0852302549d3427d9c4606f4791415d82ba1cd400a8bba835313cc276900c82bb1cd400a805308ea0fec0ae808701c205fc13e846082bb11d41fd8735002a01ac0ae81a908c2039c079829104b2096c4df89a8853b0b346fb41a988ea057487e80530e6a005403583fb0352197c297827d029242d401a9539012e024c71082f500ea3fac4a7427d835249ac3868ff28353110c34e8ff282bb014c23a808707f611d4029806b01b20384a8f8461050a1974565401580d601441278015010e09f406c80df2606057439a865d14820fecab2415d849e014400a827d010e03640358ae900a20054127816704f9056e04580911bbd055e2cb84ff275104d639790bc802b29d400a817f053a05540d4824f149e2b049b340159566093c14580df2a36005409a90f508f2405209ac29d049e01440d48ab326764d9ca8d828b01ca037c38c8723002a04d40fe930f0e0e09d438582fb06020dbc231815b02ae39ec7408b0921aa2c2c2748e8482af07f408e81570ee61de440190cb0fde0f2c0ae8fbb07a23f4c0c08f2682bb151402491a1150a10920adc28b01e6037ca8d8ae520164014746851d07de047402484b915ba055a09ac15500a201ac57490f51fed00560d48ab326ce093c028828b01ca) (q (ReplayFast.packedGroup 6 0x48f621d8516a46b1a748ed521d96be124c5b75207854e27328fbc2a7179547ce08a851ca2b70c6c35e437b86f61afa63dc5af1df531be4d88ece829727cc21d814a98bf50e437a4b958a62456c1fe85a49573069401a4ab7a3ea2adc6f38c5323da2ae463d821b18be5b445ca4c5f956e379c8f68c7b15722aaca0e8c6f29b247dc2bb813724e6317a8f6d1f51bce2adc63d909f278e31ba7f6c50f27e53196207941e96ef0c8438c4ab7a3ea2ddc55b8de70de2536463093d72b2a31b25bbc375156d2b5e56b9592956f2adca6c8de70dca222c3a186f118c23c5c3758c6d2cb6183a55bcde7213e481ca6c91f316ee04dc93d927324e2103c55b8c5798ae15dc6324ab78dca487455b8b931fda31ca5bbc6e5114e1e3c24b8beb17ca2a6c8f68b76a40f379c84f94d9240e48d4632857724e6315a91ad27b0dca229c78b91f710521b449399271081e487455b8c7309265114a5d521d8dca229c41485770e82316a903c13723ef3c5c24b86eb17d62fb42bb852d17c547ce6288be10aee125c624813724e547b610d9442a3d7025c6e7c0931b9d47a609b8f54a3cf10d431c86dd0ab1479634f94a6a36f466421d96a315af09cc56b51b5812e024c17e519d84c624728c7c573199922c633688b080c3020c0304a5b8c26296a8c5c3b90fb94606388870f2b2145e66b9921305fd45ce4f99171ad4610f27cbc69d1f2e589a8b7c9470639456e29895332695456609b8496a2a7066464f5151813e3bea8a4c2631c2944d630989bea25f18bc79c50fd96ca009447f452d8cda14b287bc2fd27f60bfa87ac279180d43c679c8a0902b135962f18d64a16b03e485a4eb98c263ae2877c7232cf526a601589a8a14f033c85349a39fae268a307c66d0c1d3aa63958ea88e4f16d43934ff980623fe27ebc6171fad056e046815aa1c71ba4a3b481f903e1a3a863c06321c543060779576a16b01148f950af83f6573282bc41720ad40f6015903c913b1a7444e4a39864a28e22e2c1f50b89429e06691b6a107040cb96507f89de43da83ec69b267d4176374943697731a5ca9147d58faa2ee2521d17714852896a698a248fab54943ea85771789416e34e8634a0b31b8c20085512af1290638686e323262902827d585149122c6458841b0c1d0d2e175834a95fb2bf419a8b3ea073180c371503395fa4a7c59f423d847a0632814c7091b2914b622c92290c2614b44584def86aa37ba80ac6ed2865052e36e814b13614036a188c2698db31e42b98c6ca0130edc34f9008a017058c75c4ed19da20bda804cb6505fe02ccaad5005869e27fa4dbc5b1136d400e08382fa9fef1a848ed4ff58d3a3b027f7d4c108853fb6249941e899313241c54feb876e3bea7ebc42d2d5d0426084884e9f9f57548e48fcb8d6a12ba18cd30f063112262448e929f8b288c11f83b307d53ef602b805b03d53eee50981ea9f4f00d457fc9b115fd3e666ca8f990e313e8e2b0838a9f330c841c54f958a7655a232ec42f0cb93e4e21d96ae9f1b176490e4f8b8b6a1cac8414e8f8e0e3a3a7b0c69f136d01fea59951300fd3d2631b863b0dba595a796c1992a89264634f89909e5718a45654f29938e42ca18cc28b06320bda793c0df01e6147232ec613088219720a5c14b2c493c0630a95129dd31c240f344b7a61e12da771c43529393b860a395209dbf11d400a8e929db7464c0c44ed1a8360bea767c9c7137d3aee36e861914ed1cb636f872d0c6907060c481c1030d3ae630b87d69d6f038407882409d6b06ec7e54489802a1222758c13f17913ab61ad8f3f29653aa611e95f69c930ed47244ea580b207aa74bc5310dc52676b1780348cbb14d451f455d813e0bf22abd62f133910f62db843d0aae1554215912c887b16dc2998535225a10f42ae456f8dba19742b74e8f8e1a1812332c6dd0ac61992746c8b30a0e4772742c38d267914360b58ae8870f0d7c1c342278e4616d411386010bae1432740c7230b6a089cb3d850c9cff0a143324e7b8a0e292273bc6bb0d7203d273ac9c71595397e29c8b329ca31494923910e9c6f0edc719c0b90b76079a707c6b10d6603d2704c6b11c1213f49154df7a60a0b1a6efd3d50715374e1d688b323ba52f46ab4a45948a16326e8d1210acd36ee1c683e89b2b2ffc38c4d838d32476a3b2c40f24e1150e3b285429af7037c8274d6f8e161c62178c27b2d6e0bc4b078d69833e288a6b2c5e101e90bc617882e704f60724b5a4d5f8b321c6a305c7250c15355670f8fdb09763f3a6a8c5d726b52be62f08af89a9f592c85e4d33a84a24841318d0d826e3326765942b16c932e6818871e99430edc05c950a91ff0edc47f4c97807a1c6a642d17305ed1dd670782270bae1dd2113c5b5044d0ea608480c0803300641d445978032165a56bc01915ad22e600c88b8852300641484ae980322ba252dc01914b5294600c8a50959700645654a77803229da529c01914a5215e00c88568cbf006432f42198032086209cc01902711fce00c87f28c17006430548fb803223ea4c8c01913212ef600c91488ecb00643b247ed80321fb22edc0190bb526a600c89a8966700649a34b0b803243c2534c019256d081600c8204949300648ce4a4380325aaa51fc0191d6d26c600c89b0946b00649e24a2b803257ca512c01929d5288e00c9588943f00648774a178032) (ReplayFast.packedGroup 6 0x4144d04227813a00648f689f704723e2c81989a7044d00662c38019013a181434b83b70c2a4df44899365248e1bc450246058032181434b8af717da4bda57bc58700324c7415f809d0de2244c9b2853d140b286c9c3453d887210a406d40198c0a161c9b28de7013a1bc400c853d20f61bc48c08c608a7b281404e40198b5e18542c389130762069c29e89b913760062302c697013a52e404e8de70d2e3e2c2da86f10c0a2c8457b83352c065b3aa10c69f20e54fde30a9430a70f2c2433952a587d6494e19e8d94a48f251c2399468a3cb32949978c9ea30311cc9af507b8c2a161ca28944495830edc8f24a05876a1a5c3928ebc8c0b18549b28a1b0b0e244c34b85b51f160e541a194211aea41eca7f8053208e35cc846810d006a281406f860507fe1c2c56081e6a2b310d462b5033847216d439592a504f53d06392925297db23949c54be58a4a097a04ed1f51bce027437886e51be64e2ca6c86a30c1e3182037c57300dd2c0634f88e4903f04fc24b425f827e491cacc409d960210d440f809d07661a7c18e86dd0c2e18647a0409d960210d42c38de718ae4a645f2881f17da5b5421a85870c72479c36f86170c32097c04e912c97db45648c04be597ca2fb4555938717d13d0621b93f714ed315e3368bba960340cc7a0869f1246207ca6c8de718ae0ecc37886e511164a24413832505fe0bdc04d8d732bce130c5808d789e873d0c3e74f419e8251d619292338dca4a227a0d033124648cca6c8f4128ea15dc6f38b8aa8eb379c5c94f419246145c19882691e8148ce37294d925120cc45bd8577170540ce49194d91bce2cac2bb8b2294ff1a7c17f481f8de22adc53f9033072a161c9b286970866027c8bc842d0c2a4eb448984a7103e4df41598035232619cc1cf84cf05fe0d24089951894a30ebc15c881e894f129c12682b7006a29448499232a8db175c07a5033956e161c53f945f129a2adc2c39365206611cc53f861512264c7415b894728d314eca4754658e220bfa819cab70b0e29fca2f894d156e161c53f903328bf41f402c87c4a8a34d942c3847d072a3f7aa22d4ff20f60d9430853a7841603d2819d3650de219cc34b8615274d29fe55b944514fe3eb62ec896894ff2adc2c39465288a38549b2834314361bc41ca866d081e1abc8a38a7f28a23eb253fc6f128a21be4448889b10561ff453f945f16c640cc10d8b3ea8cb511455b936514362c2630a943b161150c61b09430a8bf4cbc2518b1494ff2a049978a7ea89f42340868186a88b513ca2254519bce3182a27cab726ca1bc41ca8a1b28422ace5598f16a88b1bc49068ab6a5ef1a5c2c3861529fe41eca0f86b725ee0b045025439891e50e2a21d30f05063212a1dc6550bf24942a1cc6a324a150de15a92cea8674b3c42780df0591377e6ef8e4aa8634d9450d8dc2a85719cc31b5421a6ca161c24083431ae9507eaea9251058203cc7014159a3f616740ac537d856e207a462d37d1189142628484e4a80f0cdcb4e540584b626c4072828aa55f1a6c95753fd8ca2364a245c17b091523a604b809301b2039447453f7812e4b3a9f9c0ef1b294fc635795d4a7db244c9dd53e19e4e47ea81cc61b207225a29e8d02527aa15a29e6c4fb09f21c729e3ca8716be0284583537d866e4df2834c61b0d5e43848348668a2ff0af48bf42c3874a0b0c81253c58e0e18e29dfc42d1f2d4eee35b86b501e910664158418a6eb4dd465453b79aca22ca9d9ca2f13994dd69ba8caa8697015c1a553878c124e1a9d3c6af25ca0e7c2fc8668a7174e2ca6c53a1a60a247a9cec7252b090e6e1aa839aa71731b478b53878d4a124cae35383892626029bec331175d4b9635795e72ce64b922f7c21b0aee17ba9bcc2a1091e47222c8c69b0d5e0e7c2c890729adb18240ca8d6c9303256c4c08ce6a6eb2744a1c8ce69b6b0cdc6da5363894e16b4aee85a30dba1c5440741938326161a9aac9470ce51d1e10d8746a6a31a5c1468a1b09b54d369b28587086a19ca9a3c3311c8516462c893e8832f16ec0cb533f8d5e451a99ec6a513994cee6f284e282db03d46b2816ca67310fc31c531f8d261a3435b92e8a63b3f3c1fe91c89f973f2c349530b979634040508ae6a5f740c438c52f98b321c7a97bc021003e1adc35a82c1095e1a4a978c6b50d194b9e83e80550f89393e3068e4ea5cb186c357902f26ea1a3a636c6eb0dda31b24a6c5d928de2532970c5ab129900660d380190dc54b6e6718af528d2349a12fc3a304be0e9443b82c381de0b0c1d14fb181420b62731cfb10a8a398a96bd28f232e1a3294ed29d0c014b5675b93d2a5a3501c271453d834e16bc29e84ad0b4947de68c91f719454b3eb5382f6a587255415389e0a57754d4ae752b78d6a4de28f7c4a523dd15be2b78e5ea563147424252af926649d22c0d14b0b014a963028601022e4a7627c851aa537082c2b6528d81420b7293cc2951f0549de30a869711f549d630d8e5fa786397c01a4e27a51e389c9285001adc639e26d4d011200211ac6d44ded8aaa1c3431c4a1babce195caea4a058b0e28248e446f7863e0b02348c68f0d22026437b49c581f203fc6f648d3943628144e2893d11a65b5c50752678c5e3d6292ecf311bfa0b447ab52459afe11a47bf4e29882e02847144bd785be2f5a43fc6e710fd3d667ea8f591b31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b267648b02a4db1b9c3748c0e91f713f447d5247849e12da8c2c5bb23094836216843f138d0f5e19283d69c93026c7244e5b9a2e04fc579460d827e2d9a254cbcb027e2a62252d2d10a2d114e001860d05a6396a215c1952b2d109e254842708a5103630d845d094a10ac20651ef894a52a2289c35b22460ebc2898d94a3db18843eb518fa60a4b3a8c0d40925b5448e1ad8e989ba7059c6e991dca1771bc49c787632019429670792c6a117025c04982faa0fb059caeb8425030d13966b991690222139283dd44f031140e615a9640a0671b84b17500b8b6e27dc21584a505ca138a804c6e115953f1615b88fe9bc702e41db86990b7643f447f8b651d96079c15982b723f6049c1a488eb1bc613927ddc6990b760ec438981a726c5053e2d78c1d029d3eb60d1814703c93e5634c84a109f65b927c8d403217939ee39283b528c6144c4598e7b0e31122e24588e09e9305348454e3da21e38f4acb4edf9dbe036a3e2d66d2bce438205bc3af05721f1405b8f4593ee289279dc34d1d313b7e15f8a249d9f15dca6c4dc38d460a849634d69806206b25cac36117292f1e5e390f69abf1b9484b4ca18c3628fa63dc57f0bf12f562df8968977b22642bb932c972b188c6e14b21922649da57bc25d123d2bbe2d58b9494a700c47ca4a418cd65bea4fdc61f15ed243630d890c93ef18848f740718a6601c24d0c3b307d124e606c8fc4891319b424448f7a99a3eea474c5bb19410bc638682f091a7120476f47db8c26402a0a7c14f0fb51e6e1ae8bbc8eeb1c9495b47678e4a36bc19e89f70ee9197651187668c23446c38d450190d619ea035c2b920fa517c9738021187a01ac13f89cb095d122e15c806d2d6a07142808d6887ff540c55542c78da621e43e594a4829f025404c85a280c33b3c030810511d2184c18e8019029e4eac590414f80c2184c082831d1d9e1a7c4728019029e0b1c34f88e50c260c74357839f13364a0404f8fad05fe451470142c7813e53fc87b805907fe110c96782f707f602b41a4876f050e19a211cc3b718f5053e0308613020a0c7434f88e52ca20064767835b075e480c82c917900b20bf417f80252d29041603081050c263cec00c80610c2604148ac8aef29b208e45028af7029e3b3c372865d01b2423449188851e2e421c369909f02ce227c46981850aee04dc1b4897484730184082949b0031053e4fd853125323d1432e4105820a006403086130472053c62b866d0cce2394383870d0e1e0b1c97d8af71482025404980d901ce4294a6696430a3a1164245414fa9b2018476780190de21b940a742c786b60664b5f85131d010b0e1d892aa8473161c03086970d5e0e7c38f85d92c110416030810518ae00647678238820b250c03081051d9e00643098167047210e433688e50c1e193c3b1870f0d460a1484083430a6e0b0c52980751272501c47b42398de21b94a6c814f829e53bca4087d4829f17448a3879b27be29b4386865524d904162c380610d2e23949b280190de21a5c357839f07fa574c385814f020a05862ec871e829f0d6c81c8a3a80c3184411c83b70d3e053c767801902c23a9403041618032184411c83b70d3e3b3c752814f11d210e421489c72965018618e86df11d201844d88161071508e60a786111dc647d476786e529b240cc39f8f1710f21bac80f8bd4829f184484f814f0d3e1bc49ff8611029e1a7c11c91f51d9e006437894ff058e0edc34f8673134240249fd82fc858f0edc1ad92ab0802480cae295790166365417f80250079053e163823923ea18440cc86f10ce63d2422085b9029e427436e86350e0e1c3c6af950c858f0b1c37880192856185c0b387d6858f08e48fa8611033253fc1638ecf0de219cc1a194d90faa4f74a9594ef054e0cd47c8438582d60e1279bc0b31e6d0186059814d00c13a96a218318963305347524aa986b60ebc5218f3f1bbd18463088ecf00321b944918db724e604dc24b873f1e2e1fd43758c33180e2aa49a48b18978f0154a194aef9226161c527cf0118dd22de2978a76903f0ebc52792aa8c23207c00c86f123ea184404f869f171e16f477d88b71d5a2bbc31c86df0c320c64a594aefad92027c34f842908724b3c4e39399296522de0b3869f1d7222da308c09f0d3e4d9448985870c2a3c045778f010c2a244c2ec85370c220d744a392d70acd2bbe9be9354903f3b3c8fa94d920661b944458f170e861bac806881f203e2f1a40fc573103e2bba819cf170dd6463c66d41578d1a055c38f4a418852271c5208946a0630a141c54f8b8e4a3652264c1b309913cee2978dec9d9f00646fbd1dd071a059c6e9d0bb0712558caa9856a98df11042178c6e9b6f14bcb18963f02ce54d475c842f1bd9353e8c989ee97db0e346db43ffa9fe110c1ff83fb25664e64b0f8668964310bc7674af786ba3cea502d081058e40c46fb825d25e6158c1c549a78ce659424d0c67327fe0164aad42c386b60b0c37146b382ce061a358c38d2ae5181694d90bc84731bc49064227a8ba0e12082c6150d2e19cca7f941f0d621acc70182c10d2502766e994228033379c04e80190b7247d4a6c810528d6125a082cbeb1dc6448a00ccde7044e006434f86f1271653644728c608033089c6f3809d003247b437881990e4a4e2ca6c861318c24ee4472866d08b251a46a782312c86) (ReplayFast.packedGroup 6 0xb5c65791f507f20664a5c807b19c229bc61c873f0e0a513c3fa87d31a6631fa2a3c07b19c20b5c65791f507f206645b983371872098c26082a1297234a439f870511421fd43e9886107b250941b68367042231fc09b86d718363b2ca41867e89830b5c65791f507f20664a5c8c39098223fc13182c324fe31fa260d1f51a0e0b5c65783f9033252e469483b107460e9c61c86df06b6069c453870518fe348441487d3284a124c97784bc87f330e4374807b19c20b5c657802729022f6a1eac2632055092e1a786e91dca1c144508ddd206e0fe43e9908f06ce162412580470a8d0b5e4db84c100f6338433b8c7f077230e457982d71a4a086c3a383d5032a1fd469087cb221e04dc93d8e5a85af2bcc03d8ce10cee31fc1dc8c39247e45740c781951a42173c9a582d71a2d19de6648db6898330e41a886e900f6338426088fd0e0a377413187fd1a19130603d8ce1136e0edc61c86e911fa1c1413187d30fce130484c87b52386084419282a11c7a1c3417b44c1a3ea13046948d07187201ec67086e90e7e21e438287fd1a4a47cc98b8676a3e71c6c38c85bf0d4642841e886c28cef30e41a88ddd026e4a2c41389b70e0e1c2401e873b0136063c25f925b0cee0a848f9531784223b545b94e7b8e121c1c1db80ad2cfa5bda260cc390dd201ec67093170e321c8c6928cc915e613041509417073239ea664d3170e321c8c692871f0b7e1c2c384807b19c226dc61c83510dd20e5c47e87051bba098c3fe81371992341c87c90a104221cec0f58599013650f44c785451a2d4c5e3518c39254b1ba46f944c198720d44579923f2492063c0ca8d2113fe4a2c6ee8d17104e04dc0dd85ab0a6230f42d295dd081e123c2608d06a47f30e437491aaa3e726dc1db8c390dd223f439f826310f23aa698b82f69cf701ec67089b718721ba457991f51a4a23f445396c304c61e3c192923e936f2f6c73d8c3886ab1b9ca0842d7aaf61f2487d9597031e0654aa48d2080f701ec57982d718fe30e4754942306aa0d3c1d98725279a27fc68b869f136e4bfc8f983ea9d53508c03d8c3915e60b5c63f834f076627fc68b87251fed0d5661c86e906aa1f3403d8af318720b5c63f8ea92b32345a1aacc390dd234941aa821129aa42821aac07b28460d54657876507661c9495247658e4a18421aacc390e4a508ca5c869f076601ec57982d718fe0d54a5e8d29114e2214414908713fe248468b81371fee58ec6838d210eca1d02a5ecc3900f62bcc16b8c7f06aa27fc47e8d1704c64d3203dcc390dd21c94118807b064a4a227a1c331291a09a47a154b98dd230e2a52ce5b294338e463f542397b630e437482d718fe2214843948d16e50b5e74282d69cf719ec47e42d785ae32bc6dbcc3906a2377447e81371cb6098c9398db68f4f09a4a7d467b84d22dca16bc7a706b6508c1d68f3f0716082416b8db303590b5e16b835b14de39ea16bd46b1a52355c1508bdb16e630e4198826905ae1efc3dd908710c2529436b8d850cf5527607f91a2a9373e0c7e182971b49524e6748c11027e2b62a48cabb027e31c2a47cb5f184209a45e043278b365742151c75b09d6024407d922d22ce087c13382a3064e40aa9bdd37b0149522e60593c91559393e60283351705114e2298e4ea48b49147c1548793625aba7e9d46b0331113e8e8844f1fa6190c7b5547d8b0642baa3bc4a9170d51aeb2983ad06b63cfc1c68382a8bf3ef413a53bf8de24efc030545d8dca5032a28c3b50e4a4612a27c3b11fea28ec9558c1b0346511c06d82bf056a0662a23c43f0b0e541a06dc69d1362541406d540d8e0a511c78b4a5184c63e5a126c69f0c2a009c15c858714a20934a2f5347a28a456a984d17d1b294446a46832f222148d63908bf6a2fb009c308505b84c648d40305031866209e4888948c9f670cbc4fc49eb956e52444f542c7a68e0b1c5814d6fa0b601824fcc2692a9645f4a94471d9ade4aaa2fec6e1206108ae2d887230b9e4a642ea961b0bfa27e41fe822b281a4eec38e410d821a412a6e4c27304e200d21d5c9bb0755053e1298dc880bf017c984941b04e2053a083c1072835001e122800705265a2a6cfcfb31ef60a5c6cf48d391a624baa22c70b0e0e0d0c89b899905f9510e3359650a867195c9bf543180be016487b44e181260264270525f8abe22aa245c725091618426e1cec91b8640aa8dbd25f0dbe09fa805c2710d3a16dc805912d236d50ae21a8586a83f19dc36153af8d3a4ebaa04c52f085e110432f49f78c2a0ae49d689f713765bbaa03c6e9215520ee673883b12414c062af906285e7015c980963505e617c2a01d09f1eaa48c25d2c33706622e929fdc2b305f94f0619b8a8ca28b03cc8a24a9584f22a529dccde5095d4e1e29a8558a6c7576c9bf53579eda13bc7ba52c3a58629c2762c2b513f5390617e802505fd23a601880b906a623a26f0d32d26ad0f2e1e58ec50796378472053578d3e161c87b4e75885a10fc3128e74870b185c1c249a3a45200d413989a2870b271c1c28034a6ab11049ff532d8d3e18641388638a5ef1b749d58534a007400c76852f3a0c6463a493c5ad124d4b9eb1f84552259129e30a93ad094d4b6e39096c6a0f75b6c83d4add95ba21dc9ab52d186be4f02963c60913994ace0538060a53710ec7cb527780be00d2407c615101d)) (q (ReplayFast.packedGroup 6 0x3b6409680351362021c011850b0486236c4d48f311ee604b41a280ef01e60c5c81e91f91eae3da4a5783990faa4e3ca9582691671236e79884b91eba35d499a8dfd09aa3dc23f9cf73067601741fd84430d3a025409389b113de04b419d805d07f6110c34e8095024e26c446d88e9006a16ec0e680232d66158ca5793050fe649743ea48e9a11a062a46dc127038e27ba19dc33b1ee11f1e0b88d7c8cf70be474d433b8676145c33d87c71ede118c7b583f10a8247f48d88dfd008a12ec20e88011012202c3a995b321be3db444ac4791af91f1e19d8751825a1d4233dc33b025a19ec3a8c4f50a3919ee33d847f1afa118c19d812d1b463db47b985411ede1d447ba84f90a391d461f989250cee3c4c4288dfc8cff5a442bd467b8a2e0cee096833b1eda13dca58433ba0ca3dcc26a84c51bfa3dbc19d81710cf50cee2628f6f09d213546ff8dfd0cfe01a425c8f771e2604b40c5918924263cc47ae910d06761d523a3c2f91db119fe7b9906509aa13146fe8f6f02f619ee6be867788d217561f984e91e22437a2e7c4831eed151e0bd8f128a630c7c7ab451182463a6a109c1bd0425142e3178f768427084c72a44e18aca3a6a260c3071ed104b60968f70885b06f486c9318861311ac2348f6b1eee204c7b64213836a06e476c8127265504b60968d391be504b67b9812d1ed6045c7ae8309022235f4031810b1bfa00e404581151e2603dc23596930e92084c7ba84f303ea2062109c0f7022e04440858dfd022a3c4c0968f6b1afa00e423596930e9e1e647ae82131db206e40f7821f07a23da2109c749022e3d740888d7d00c6042c6fe808b022a3c4c109833ba1063da2109c0f7022e04440858dfd022a3c4c0968f6b04261d2c3ab80d909e213b47b68f6f0806361cb8784b90a22488c9478e550abe438432891930fe5084e3a887c70e961d5c3a68f5d061235f40318d751e624af4886917505a6395425d81b503720cec7b78ed90426049c6fa938509e63dd2096c1171eba0c240888d7d00c6042c6fe80390116045478980f7085a3db42788f7308d25a4c3a4874b0ea2202c40c87570f8e07d40f781f11eea3b6474d812d1e6245d416982131aea0cea096c111022a063409680d90ac211241f687f2885b11c408b8f5d061204446be810b1bfa00e404581151e2610b42b28e9b098213b47b784c52086173428b44c183e20fec07b80d9218e4c8c6ba811b260249da216c1111afa04547898f73022e3d741848063021637f404580f701ba3dd42f384f303ea468c06b81b5037215fc9e88ed88837136c20d43f98e422e121fad54b12061efa1a9c1e905424fd2197cfbb03310b5e99692290ce253fa15dc0b5087e138a115c7a9268e35e20acc6092679008e15d8ecb076e38cc093832f012a01ec05c81b509720b2c0ac88ff129609cc1388dc9136243c489b914507da3f5c21683530046081485e90f329524b2433492ab156e0b5c50c84630ce20e5411584c114c6271478c88951c310b5e03d8159129623fc8a283b7057638cc04a913704e63b2c093827121e2008c4d88dc9085a52a405c8353040a4b243348fd71fda2c7c339415985763b2c1db8e33024e0cbc04a80b902b237242168353295237941d093e3257d056615d8ecb076e38cc093832f012a01ec5b281592a0e26c418e842d006a0ad416b415996ca0c5c1db82bb1c663b2c093832f00f6069c0ac83f485af44dc85e42bb85760b5c197861523250cbe1978615275a244c6e48fc500690cbe21691ee85af0aec01388e9076e16ec05c81e90576244c30a82d70266424a15dc07b017216ec1db869f044a0cbc9d28f3911d6138421683f903d243f41388dc90346069415d93f901e644644a543f98d3e0cbc79c842d0b7613840a382d6865f0cbc1fc82330b765b0405c83b70d3e48a44d1814703d206940d181310266065c8d490f687f301ec11985bb2d820cbc87e80b90b760edc3178dc92a9e065a197c22f044a08cc03d80b90b760edc0da869f059600b47eb842d0c2e0d4ca54831d20ee2c2c27a90f3094a0cbc23193d707f20ac44a582c3229e1dbc1ca8ab700da130453188951c36190c6fe44c19b3a225471243f9881241dc018950b02de15aa1d5cab719c632041dc8cb0865f01ec33893d3225e43f216bc07b1b9243f215dcf9106a62ae203dc5bb12ad01b603d8ce105ae32bc1fc8af3057601b468b91f51a4a086c61c8e5b2336063c72e94a0845701b41fc94a5187101b6491806d1a0e01ec69283f915e630e437482bb19c20b5c65787050f2208ac0c791e9273508ae03885b7075e392c81989ae80db01ec67083f915e6349410d822b18721ba416b8caf05760ebc25c90a10b7e14bc38f85670ad214142fc93d500da0e9c15886bc845730e415d807b19c20fe457982d7195e29bc197927b253208ac09b8d2528ce4e6c0c788db15dd0cbe15d82d7195e14c42d580712c5e290a15dcbdb07f22bcc15d8d17187219ec46c42bb96e630e43748bdb07f22bcc16b8caf00f63384537832f04d2130488f8211043634942d8872321de1754afb8add1b9a341c038843d0a16007c15d83aa89832f6c61c826900f6338419783f915e61fd43de87cb251a0db48f48d0687f347d42e78d070a8e0b5c65783f90332130415094b91a5219dc9268d208cef229c41484930e824ccc93745cf8a8e) (q (ReplayFast.packedGroup 6 0x2ec7b6812d09ee0a440a983010236179402a805b1bfa3cc404590df01f21d2406b87b309e64ad42988f788317075c0aa80bb1eda046c09685ff0316013caf141d782aa02ec7b6812d03ae062c02781e3010d075e08d85f51ee1071e01f96928177046c05d80d31f3902ee01c81c71bfa02ec24f8e9a817705540eb812d0072071c6fe80bb0d42111408d856d013e17c47b841c7888a00e408d85e51ee2071c74d856d0b9a174c2fa88771e26084c76c41c783ae046c069809b0b66071c34e84e283af075c7b784e9025a00e44278dfd01a63dac25d804507de3dcc23291d1083e20320ebc12d0072213c6fe8f71088a046c2f281c71d36075c9ab85f51e26084cb348ed88427473c6a241c79ee23dcc0698f6b08ca00e408d81711afa437c3a4880b2b6e3dd42fa820d2b5a3c4c10981c683af00e47b980d31ed6119408d85e523a22044836883905f215f476c8061024e4d620e6c6771ee5034e7b880d31eda3dcc8238d7d08d23dc48238d7d007241ac6fe805d21be1d243a790e7107207342a08153024a049c3a38e9a839b3dcc08d85e50af1034e06980391ee25b6c2a8964d08e213dc096851a81a7034c6fe803920d63dc2069c1251d36049c76c83fb01a6118c23a8b2d1af9034e095812900973dc47bb84f7115500e608d80391bfa012c0eb85b52649012e0698f6b007237f40eb8f13039a3b640f7811b036a17940258d7d007e03fc11087970e9a01e4091c46b1ee5012e01c8dfd039a3b640ee81b5023604b402584f708f205c474d851b0246179426584d91ede17c47ba858309d642ba025c0391bfa077408d8f6d009613642f882cf82e215b2025c0d31ed60fbc7b98069007237f40eb8f13039a3b640f7808d03ba01540da811b025a02fc167919505d64bd42f88f311eae3dd402582472b6e203439881710a210b3e2f2812d1eba040c110879721fe56dc7ba84f90b9e146a069c0391bfa075c78981cd1db207bc0da811b025a3dc426a839901a60aae8238d7c81a73db42f280ff04421e5c3cc874d01a63cc4b0981e788d23dca069d19109aa5bf417282f31eba3d5c9ab911680733dc40f38ed9039e0b3c78982ab1afa034c7b5811b1ee603e40da85e5025a00e41cc8f6d08d2437c19d874e873311c49754039807203e425c84d3014a17c43ad8f750f3256ba0f3c2cf1e260aac6be803901f2026c08d85b5036a1794096818f1a8a079c3cb87950e161d343ab90df014a118c25c929d1b7d0b3e119811a85573dc40698f6b025a11fc0b8817b11d1034e06980f901f6151c6be40d39ee606d41558e9b01a61f1c0e3ced9008a046c2f2846b10a242d486f84b91ee23dbc3a784f50f32351478985f51e6655242fc856681a70aac74d840f036a046c2f281c7039e3c4c1678f6d08ca0e6425c84bb1ee23dbc0b88d7d120a437c7ba87490e9e17c42cd880b0f3229ac110868101a6113a1ccc04510a21f1a167c1c71e260aac74d8045036a046c2f282cf097202943ad8799044207d427342cf838e3c4c02281b50236179416780a50eb60cee3cc822103e63da2167c4bb1ee20e647b742ab823610c402281b5067620443ad82cf014a3db47b884b909763dbc2fc857f07323b640fb82aa873313dc0da812d1b0e071c7ba8f13120a225428d433b836a046c2f2906d0f320be46958ed9038e3c4a167c3ef08ca01142f295b7089a1124ad98f711eea18f406984f11ede17d47bc8f13242e0b2c8758f5d059e3c6c7ab411b8236118c7b883991ed6109419d81b50ea212e42658dfd008a1fcc428d0df01f247c23a8cf710ea2109219dc4251ee204b419d84cb109d0cee7b8811b06761fce2e78d7c8cf713c4723433b9bfa0cec0938ed90236118c86f874921ce049433d433b9ee2109427a811b06764d642318dfd21be1d2c3ab812d1e62147425c8873221a0b2c92e8f5d227a2662212c4251ee5139e2b28f74893f0494b6e44259eee127c0b88d7d1ede3dc408d846308ee3db42128f6f02363dc423b8f6d09d20e647b5812d093e05c46be803f00c60244231809309ce06d40eb81cd1e263b6407f9693120a07bc3a48f75103213e4106850b860203d2273c055067644fc24fcf6f07323dac7b8811b08c604b474d8f7708ee120c7b98f6d1afa00fc24f85d52b6637f44088815109e41b43a984b905f25a4c1bc8ed91e2615fc10180d4894b35f403e90df2a2e366c8748dfc893f0e647b5803f0236118c0da90b51bfa075c0e68f131db246f4b4944258baa37f21ccc11b1ee211f47bb42c98a0e03d2009c80b21ce1124009910483c711ec7bb419d80e6062a08dc33b02363dcc9c781370676046c7b98ddd1c720d348598c608237046c09690531ee1046e378812d0dfe1c1c384870b0e52046c0a3c4251af9046e7ba8f7302363dac096803f08d6051c7898f71094a219402a81d703c5051e2f392d92d25046e08d8f6d1ee6051c6be819d1ee213542628dfd0cee3dba0cec11b1eda11a419d812d2af20ff47b786772b6637f4408885124621e6478981b52b5e3dd4a8e8f70828f017409680868237017419d83fb088612e43f98ed9028e5b6c017811b0252049474d819d0c264f0a0cec1f707f64a3c2309535232e389c7b780f309ce3dd417c85830ee61dfc40d819d093e0e5c16488de828f0cec02e83fb088616ecb608147067601741fd84430fe6) (ReplayFast.packedGroup 6 0x1df40988f1303b60554259857f0336031c0fb876b1d3605d46be4131807239547b980cb1db2047c8d0876d1ee204c4106812a82ab19d40da8ed9007204b439d85db05663d5c8ec8f68828f034c02f8dfc81973dc40698dfd091e04b427a84cb028e3dd40aa8595019606d490f80bd26c235f403b8021020203fc2588f5d1e261a6c1ef82ef0be64e5a065c1550b3a04b40698dfd028e3dd42658f73019654c4101921f20d63c4c6be89051ed5032e0aa8595007249ec09680d31bfa051c7ba84cb09ea3dcc2478e551616032c90f80bd26c241aca0d8d7d00ee00740108f6b00c204040d584b10a8a2b9c7ae83af0d364fbc97f40cb82aa04b40698dfd028e3dd426584f51ee6026424781c9183a3c4c0fa80cb096205ec6be80ff00ed05ee33a8301009a558401a82cb0566090c4718f57055a528c0c540cb8bce00e472a83ed07fa100c7b58f6d0a8a11940654155825a034c6fe81471eea132c27a8f7300723954ad48e050bf212bc0e48f6b1eda0fb4789854508ca24920a3c4cb0132166c10583270ca600c40108621217a02fc9dd926081a73dcc01c8e55025a026c0698f1304423dc47ba84f5028e3b642cd820b20862c2c7b5854502aa3a6c08e8f21097248220aac59b2b5a078c0d983b1244a3c9a0a3c0d31e2608847ba80391caa06f47b88f73023e07bc095820d02621db48d081551ed61e54821877f181104c63cb819c81a73dcc01c8e5501a635f407c81311eda11a486f817b1db206ec45782131ee2051c7b5417b81a635f47b981311eda11a486f874b1006123c11e8f75007239542cd8f7120863dac1f784208263123c069823d1eea046e01c85650311034e7b980391caa04b40bd840305da3dac2a28f7108f24114069820102ea3a6c0988ed90236471a098d0770c3602641018a1f0262429415e9550826704c49c28645035904c69478099005e007409981310ad249d4b8742ed825a5c4a0bdc03905da3dac0bd8f7085db3db47b982ed02ea3a6c01c8e5505223dc419dd0551ee90bb62e78f70852356e483795b68443123c11e80391caa01047b9812d01f607d40de85e7239a3dc411084b902f61e5c7b590ff2b6e3db423c80d2840300e472a8f73025a034c2628f6b0a8a12e427e848f04023dd4322851f0bca08f40ba96871e2508f66be80f900ed08062bf80391caa15942cd8e9b1db207dc6a940d389fa146a05dc04b2d1d01de7b78f711ee635f409684f500ee147427a80391caa00ec09684b9099613146fe8f6b08d601e44288749036a06f40dd87e921ce3c4c76c95b905224e5c74d8301079e486c7b4839704020f2203bcf73007239546be803b00ee12e428784cb098a45346fe8f6b08d615144288873037a08f465a833519f501de2f28f73007239546be803b017601dc3a7883901a64b147b540d3825a0bb47bb40bb9afa04b419d82ed0702545c6cd847106963db46fe80d301763b6219dc5e51ee600e472a803b1ed611ac2a295fc85f300e472a803b09ea13dc7b792211ed90bce1658f3105a63d7404d925d062e04b41a242eb87fa4b042fc42e98aca061a02fc12d00723dc417484cf09ea410ca5a847d26ca1474179805e85d3133c91891d525010a8e04580391caa04b408e81ff21a64c54180877305221d5c9118f12842700e472a81bb023e1d243be819b03f23da20f1d3d5266e06ca0ebce9b00a707c401c8e55023a01940de80fb008202440968d39263210b43b990ed20da17943ab90cb0f2e488c0a28143097212ec2a08f6b00a611fc221951d07da3dd4151873682ab00e472a81b7023e3dcc0aa91a11afa05ec7b5419d825a13d401c8e550f02460c0ce8f5d133236f20cec0391caa047c0f78781033615fc0968b0b03163de408182211ee6410c7b580391caa047c09591a10bce1da47ba880b0aca19ec7b6418b86363d7406b8f6882f70ff4029847f25f9055601c8e551ee204ac07f95af115e3dd47b5856520863db42bf84692239051e2bf90428257084401c8186824f468408dd1bb0ed1035e081916081a713d42f2812d01a63c4c10182910602035c1008f6881af3dcc04584f5013204b406b80fd1eba08144cc907f05d23daa06bc4ef00d2440406b90ff0afe56dc8218f6a81a7022c27780690072395409681f501f606f48d1822106021e5c58590ed04124c5474d40bb807239542f281bb1ee6015601c8e55023e13bc857857f20863dac01fd5b714c2468201ccf7101a6046c01c8f9d007e3a6c09280d31ed63dcc0b88d7d08d6062a01cc0bb1eda13dc01f8e9b01a63dac7b9811b0bca1d3c41c8055024e05c46be846b0afa3ddc0698039007e3a6c08d80bb1eda3e742b28461024a19449ac80610b6605bc9e28600824f02ec7b680d30072046c20292a32529015605d8f6d009711dc7bb403f81763db40698f6b0072015401881290256049c76c804b028e35f401f8f7102aa46f4252415589ee11dc4554147828e046c0bd9586828f01540948031003a00a401780bb1eda41143098e5e809704ac094803101763db4231804a80ab034c7b58f73025a0154231846b028d01560aa80d30072046c02a819d1afa013c7ce815280ab015476c8f730236179417c877b20da1fc43a785790a82062c0bd8d7c831700e486f96dd1bf9015603281d71eea07fc0c58f710072483c0698875253205ec6be83970afe)))) (q (q (ReplayFast.packedGroup 6 0x4e01c8e55023a00fc7b784e900123c4c026921f1a9a06d476c8f7303ee11948d080130ed101567b884b91eda0024789812d00aa37f40318d7d08fe15b4032c5f52a39018e01f81cd1edd015674d8f71007e3dbc7b684e900123c4c01c8e5520d6072476c81f700aa3d748238d7d007604047b9846900f2004c3a44055a0d601648ca8e3e80a7094c1b2400980123dc2008c4bb23490026029803f1ede00447b583f1001213ac0fa8091007239547b9854500ee35f402a8ed900c615fc032812b04124f540d992a9017611947b690411ee600447b5803f1ede00e472a800900aa3b6404884eb03ea014c03b8d7d0256018c2bf93d503663ddc1d88211269e489205dc0091ee6179c01f812d124a33ac1c18f6d270210c46778b21156d019601f8f6f012200447b5800909d607d402980771afa00e472a854507e2118c23c89251ed9018e0088f6b00123dcc01c8e550a8a179c031883500ca118c2bc40659ee6018c41a80391caa00fc7b7800900223dac27585450bce0fc409685c50af2212c232881b1eda126c27b915680c700fc7b780091092171202ac11f036e160c8d091b92189014e029821100720632029c03f1ede00447b583f1001200e472a805308c611e47b68a791ee5014e0298e9b0072395402a811f1db20824065405580aa0c447b4405580a63a6c2608f5d012e031c01f8f6f001213ac01c8e55040a445410485e51db206dca3e4053807e3dbc0088f6b00723954004931900c635f40298dfd1ae600e472a811d007e3dbc275846308f201547b64063a0da1d3c876879701920c0401c8e5500223dac024800903ea04b403980790b921ebc23184f70a3e179405f8222802300240fa80391caa00440318e9b263243b483687970e9e019418080c9043e0f3c8238d7d01761722032c00900c63a6c01c8e55023a0194231803f1ede13ac0fa809121a64c8c07f8f5d299235f2031c011208e35f40608ed9012a08240318f7281970254096830101ea13ec063cf79062a3da2031c0ff00c600fc7b7800909d607d4048812d0bce0be4285949c818335f407f80391caa018c008803f1ede002427581f50122160c4b090c50f061df48b387930602087c05fc3cf01770ca48fd8f5c80cb3dcc008800903ea00e472a85e7055600ecb4991072711004601c8e55036a06f48358dfc80133dd401f8f6f001213a47b68565025500267b880091ef23dcc00883091afa01948238f6a80cb00247bc8f7300220c246be8f75007e3dbc2328f6d018237f42b281d6802300247bc8f6903e63dcc7ba803f1ede024401c8e55025a01946be803b01fe5a4c065874b0e9e0c1c18887570f323d7445c8011041637f476c82e11ee206dc45791911ed501960048f791ed23dd409680bf00ca02ec18383111eba22e47b882291eed01967ba80691eda019427040bb80123de47b481f3007e3dbc048875f0eae20643c980bb002307cc01c8e55037a3dc491680d7043e0b2c7ae83cf21d500267b481f3007e3dbc04880391caa0c540048f6b002237f402080fb1ee2031c15580cb80c6032a063c0391caa00446fe80fb1ed20c540f98f731eea00fc7b78091018e35f4031846922023db48c684e0818f00446fe8f710072395407d8f69062a07cc7ba8211007e3dbc04881870aca3db4034875f1eee1d5c87982f3245900460048f6b1eea04b406384631ee213e48c8906b09aa0042063cf69062a07cc01f8f6f012200e472a80c71afa018c01d80ff0197430cb4940c780123dac7ba812d1ee213e48c8906b09aa11fc008c3b7078e17c428c40099ed20c540f98f73007e3dbc04880391caa103c2a280771afa0044032800900d23a6c7b680c71bfa030406584b9243e3dc49548479140d032e01f8f6f07e200e472a8049083a200440387ff0ec2126c0a2857f036a06dc9ea8ed8818f12ec7904011807e3dbc0488f731ed207cc18a80771afa00e472a8011018237f407d84bb2d121d7a060c4631ae5004601f8f6f01223dcc7b481f3062a01dc6be8011017f03ec05dcf711bfa4d3c7bb4011807e3dbc04881f3062a01dc6be83f1007239542a2804922021d7c91c876d100a1e843c9841d097212ec6fe804d243e55840da82cb01ae46847ae801125ea43247ab407780c611ac07f90c3038d017e6b98dfc80ab4c443bd881523a100fe01c80d31bfa0154026803f00be3dac267847505d5017e02f81b5007e100c27e80cb1db202fc7ba81fb0072395408f80d31bfa3dcc8d087690efa066c2bf80c1095d017e0698dfd00aa0134096805e807f034c6fe8055009a04b401f805f818202f201fc0bf1eea3dcc7b680391caa032c76c811f01a637f40da803f00be3daa02ac0bf1eea032c76c80d31bfa3dcc247812d1afa01dc0808f711eba13d426580bb06963db423480c7036a5a1402a40c78072395483580611ed6151433f95b6817f034c6fe80bf0183132c7b840bf89fe00e472a80cb1db2047c0698dfd1ee604b40a38f6b0262030405f9561036a00846be91a1115e12bc3b480c70afe4712098c0391caa051c7b5804909fe032c76c811f011a034c6fe8f73025a0b2c0988021009a015c25784111afa3cc42bf867500c611ac88e8f130bb60c041598f57048e0ab43db873307de3dc405d8f6c8263051c7b584ff007239540658ed9023e034c6fe8f73025a02f40da91a10ed2) (q (ReplayFast.packedGroup 6 0x4fa203ecd791b7201f2042c6a302c1020e03b80830d4602148ee8342810b020c351803b1af21c6435193651d8e2974030914700da01dc01d87070e121c2c392863b0c6a136cb6588c508721b7ca02828d245e1c1479f87fd010a08441ec8ad0810b3b84a9081370d4a4602041d3650076020c6bc807d2bb6442419086bd0a0e4f7a041d36500ee0d0c8a5805e80fb3f246d582991ea501e6392832117fd01de7638a5d00c2018c9b2803b2452027c74e96510d3e103c21c84350852251c30386df0c2601b418c8077013601e417b92cf1ff201f46cd80490d464774a5983948093366c3d4822b0636012203ecb7516be487435288210cf101e604d82a105c235e45ba8b5f29ba21c441484c280ef1a7c914809f2ca2184c18c80610c0e4d9402a82fd21ee0a8418b807716ce1b9c5ba933d00d901de6cd80770d461c643929119072a03a455440779b3608ac024c3e31b2900ee763803b14ba01840248063812e024c031869f0ab9018e0498097262601d44aa4049807629749b2804900c611d40c0808502f205fc2b68d930c6a5944383870d0e1e55840f58d9328d24d7c6b2856b128e430437092fb16ee0982031c03b1d8e018c31d8c570e0e18dc36f804926ca05e40c0817f1f324b7a031c03b0c76315c38787070c6e1b74024936502f20604b4d83eb00bf456c8ee40498076020c024863b0c6a11d48a089b08093020c01d8a5d00c24d94763869f2ac2012431b87ed0dba185c0b1969b2b9212c423c8d55291e3d2a024cec70076017c34f870f01064d942148f2907d2012202fc03b0106017c23f869f22da2974763869f00c2171c4628faa80bf18dc62b8619070a0a3202ac09f14fd010604c8395156e3f7452c8a71092628ca01dc0150c9e014402086310076025c48988cd013e373c0728f8a807701043188629085211d4042803b002a3b1c4a38dc904a2015434791dd068601249ef83231ac9015602084351d8e1a8c025d22f1be501261a18ab7072a23147d74041810a00ec00a864f00a201244d8948700822644319870723ea09d4025851d090a4c0438d404b8a0a13ec242404980a200540158097119a027c34f898b1b9e57bc1df86df2166538c1ac4041810a00ec02889b1290e2644319870723ea1c5c13a85e126024ac201dc03b08ea18a4a34403f805200bc286403b8076058cae484791fc500ee0188029002a014401d816b138e0e2a01dc1630076115c0c0853b00523b1c2b485e3072a48dc39283b314460faa01dc02f02c62a0a01ccce719ad004e8f589c680130024009804b1ee100260208d7d00923dac09180491ed6004c0048f13007e3dbc01c8e55025a3dcc9388545007612e425d8dfd00aa46cc7b8405589724e041198cef020e018201dc039009239547b58f730a8a01040c481632dce00fc7b780551eea13ac1f88d7d00760024789841d100220243ff8753093622b486f857f1db24cc46fe40558082046c00940499ee2004c09684f70a3604b400980491bfa13dc01f8f6f1eee204c7bc84ed00123c4c01c8e550972134426980551d3615942b18f750b3e147c2f285f300be3b640e593d480bf047c0dd947c80ab04b400980491bfa13dc01f8f6f1eee204c7bc84ed00be01547ba405f808235f407c80391caa00ec0ff82a3262a3b643b981bb2d01012626a92ea80833dc482380091e2601040ba8e9a80833dcc7b5801308f2017c01f8f6f07e212ec01c8e550a8a012421180391caa0024789880121ce56e419d401380123c4c00981751eda35f40f380391caa00ec7b88041036a00fc7b78f6d07e601a40048f1301221754ad989111bfa205486581c90ea63b6403e8d89023e040439881431eba099471f8f3100ae4652020cf7100123c4c009803f1ede3db41f980391caa04b40ba8d7d00763dcc33b84691bfa56cc488906b1022200c7b588392b56151425c857b28360182009c063002600e472a8e9b023a00fc7b78f6d07e613a403480091e26024403b877310361d5c79a849d0cea01e47ba85831db202ec0da81c91bfa010405280fd01521cc47ae82cb04860a94a618f5681770024789820303fe00e472a811d007e3dbc27480911ee60a447b58f711eee484c83580cb1eba083c6fe40799eda00fc7b78e9b002601dc3b9881b1e6a15fc3bc87ef0eae1dfc0048f13025a081c03c88b91eae02ec05f8f6901823b640d6896d003a00c41d68a2481830c341e781f723c502ee0da80c101763b62060c1b500123c4c01c8e55012a072450b8dfd1eba010407e80a4817700247898207025a22e47ab80391caa04748eb8f6880f33db401f8f6f07e613a474d801300f2114403b8773103612743048f350ef21fbcad9846300c600e472a811d00d202440968d391ef21aac32091691e62011c39882490176161476c40bf8012030478940bb80d200fc7b780910072395408e83f3008e1cc40048f13040e206c79a857f1ed207f405d80bf0183477c7b840bf8072395402390cb0eae002478981b50392050c6fe8267015102ee1e783c9072e08c40d740779d3600e403b8e5480f300e472a881120da01deb3f8f6880c73a6c7b6803f1ede00e472a8d7d007601dc03195b280ef35f40f38f6c80ab002482a8f12802700e472a8e9b007e3dbc7b684e9097201547b584bb1bfa004c6be87af00924744031c811102a41b43a98b472629) (ReplayFast.packedGroup 6 0x98ca064153a8923c5a041cbf900ee020c1c68153027e2b1411886b282a70e340398e7102ce06242418e6c810704dc03dc49717f101ce03d8073010632b4a95945917f1006600c8b368107593c6548153173a2cdc198807300f601dc3739293191207bc76480831955054eb2781d7166e0cdc1e78ca900e6078c0a98f3d14323d1a0a9c073166e32a419b81e30d3e07dc1e7807b00ee18bc3138bf903de32ac923800904f231141c381fb0a2e28640118ac526b2054a0fdcc931f56413416f8f59251e47220fbcb37066e32a4039870103c70e445fc8c4529ea5092039cbf900e62cdc1318269173a008c0308cad03ae01ec03b86e7273d01ce5fc8263158a078c656807b192607dcaf4929319122cdc1348b9d03f6103c0398a530722059c83d41fbabd232a42c381ef195507de03d8077158a04fc649869f0d3a07dc5ce8c99237e595428b8e2883ef2b1403d807719261a7c34e8b9d1932145c05084170006250c73c41ef80f601dc3738b37066e079e352887c83c701ec03b952b272a2fe20edd453112107369a88f8280f72fe403d8cad0dd207340ebd293191107369cf8b3680f701ec622837500c2098c48e8bf8839714bc01887db02c61b8c95d95c880f70dd403082630a5e274c0b3963f1d7226fc831951317f20d346378367116e1f4c22e889b284e32a2039cc45013e01dc644964f066e01cc390802312ee2b145f28ca4803331144e986f113a207344488ca90f9620ac309948d173a1a7c296807b156e072c00c93ff033a4efc253840f2a56479203dc6f1039a32a462289d1112220ac3e5948d173a14b4309882300f646740ce407b992601dca959599158a08c403d8c99082e15348f284c3026e39220e6ccad188a18f49ba919d0239072e131942517f101ce64c80771952311413c8463082e1b1c28b887910f6208c3d6885d09860a6c14f8ce70136098c0398cab0d3e0bfc2fd85870c2a4b5c92241c98d4a2f720e3ce3918f906de1d980ea833b49a4030419b897201820c6c7251d7d062e2d98e0a82f71afc6f9887b0d920ce20b5c33319cd00ae015801b131609d20b0c13f06a90556a9f863482a704fc730414786b6377a0a2d49117e1050e38883a3074e0d8cb1c413192f223f44eb412d8c2e18e2038c071133904ae011869d1bd21c8c1974123847e08b49ce8b0501e90476378819300c1046e9768060820f027c4df91931b761d941b240ff84f20022074c5bb076e02e41a988fe81831bac62f864680ef3094060807719961c8438c86a316c6034e19b94e680ef03a463581072a6e01dc5e280ff07660304069839300120a3480d936f22f60b5a083c0c101fe0406394937281ff31ac5b18ccb066e03fc6128077178a1a7c0608ef1069e098c1e995e90fee3444a9b87d91b5903fe03b8bc50d3e2d8c06083b9193e1c848be8d13184a1ba439f888510c6421c67394251a22098caf440f984e63e9a074c0c1071e28f403b89a11789034e635953726ce03041c9800881931a6c97840c78a7a24ba060cd15018e01e668a86e500ee2f1403c8d130182327c1d78a3b2556063c1508f17114e1b3c3688845139a1a8c5c7871f0e8a342a060cc250182345403b8bc5147a3c5c47e86eb04c6344434f80611fe62904309860f277e10fc73a8a3f02ce17f2060c0791a2634543728077178a1a8c6128f17111623f4367886904c6273433c82a1013e2e3c685969d09260c948bd8cfe80f3345406086af00f1030668a80c1193e309406480cb92560182064d251091e5754150861500ee2f1451e8023101e4d049d68ae31a16271c0ca86e32492148c84840c180ee448c5e240bfa3ba1a8c4e64079ab2a344203bc0bf00ee332c060946b00f2327a063cde718d5030668980c11a2a1b9438287d300ee332c78b86cf0da6477461286a306ce2734166969c818301dc66590a9017d01de03b80bf98d62d8c61280bb8dd20aba03bcb6300ee344c19a8c25010b1ba41348ec9010709548154079984a23f41348b6280ef01dc03c407d866a48ca03cc6750596454c571833500f23454372969d114e3c5c6af86a3108a2e3c36886d3253e1c7c6128d0b1bba16fc0db858880f3327c19a8391184a1ba439f87ab070609dca968b6280ef2d8c7d98c2480eb1a9419b881c80c7456c6d7404994ba01849b28ec700922dd403a806d00c618ec38696cb16ce01dc90e895b10d24a5a03bca5d00c23b1c02480630c761c34b658b670dce18dc36f86dd26ca2dd403a806d0d4a182403b8b0705c6063c03c8dc1240e2ce203cc061278e2a1c6b38b1c80c73b1c52e806126ca01245ba807500da1a943048077160e2d7c031840f087210d42148b670dce01e403e8997150d01f629b806126ca2dd47fc85af13620b8c4ee818f034e2cbc6f78b3880f32d7c2078b75243a256c4388829097901d67638a5d00c24d940248b7516be018c3078c570cce4564309864f0642103c2148b670dce01e429b921d21c901267638a5d00c2018c024860f18ae199c309864f064210a403c85370092193c47286670c263b1c52e806100c6183c1908c57085201e49b2807721021c3c386915900761ae48fa807d00ea045c20a40758a76103c20a92831e5a14ec0a9807508a62e1c1aa8bca80eb01d4a3b407d8a3a105203cca3f1bd5012603b803b01064d9404285370bb201f41a1804900f2))) (q (ReplayFast.packedGroup 6 0x8440c281370a9630ac8878ca2871f10e421489c716b1095e21c8429138e10cc30a89dd15963f3c12b94b2870f517480643858c4a012201dc459044e19b49eb803f085210e411f803b20ce251c20a80d90a390e0e3e9922f0e090e0645991dd0d6e3592164c20705910ddeaf3936f05ed0cee19d8b2686a738e4592434b9c722c9a19dc7cd12410ce629792710ad60e742b443338c3619542fc868c865f04943eb9192865320a4b624327a00e404c3218f828647443c00c431986364dfa18ac20506622e32188c7b111050c2689097508603442c00c42f98dce4a5c81f874323e50bce049843d243d0bbea34823300690bb6b2d925085c71b9425c888500c20b7e8439418859b1764a378f8c857b098ca2e42bb8dd21ed447e8705064a098c3f3954705ed0ace2da8fea855f098c09b919900c10aae3838e4100790a96a38881328e50a8e392917c81af07cc06b403f803a00fa14fc5bb0575099e32b841a84cb234c47242618d364fea12ac533084d092e297840c8493186c8f6411587623eb206ec72b01b9019608a8064847f187c73f423d8c26510a11ad56b0a1108ce34d937c845b12048bc422b96124382114d32d15ad037606e8938844f122462b4223827e149492a9218840b081477c8082840b081459d9293010508165918223161e08140da80831216243c1e083b90e424a9c4bb940116622e14b278b4f0b7e2d2c5a986ef044e066434b824b02d214945a64227961e1ba41028083246a009c5a692cd16a9088e0418b0f040a427c5a686e90e4203b470b964f169e2c8c5a98525110a22841a786ef20ba37cc3ec863f06ed08862dc91fd02d218ac37e420f8e12150a102c0832526020c58786e9040a2d4453e8b3b04361c8439f909910f247ca102c0830ba250020ffd26b0e121bf20f7d2912ba9020e0418b5703de2c3ca2e8b568107020c5878b5703fe2d44102945114f90816a0e8375169907fe0418b0f0d3a16cc41b8b3106a2514453e89ff169a23f421d8a50810707fc5a88ff5013e2d5c372808283ff17940ff8b570dca008c041c083251107fe5a88b57167629f410d8b0f283a5b445a6917315f507f63048e34817f07fc61b80bf155608140fe41ffa52607f205fc1ff017e07f41d989751b7507fe0ff9697186d07fe0fe87290dfa07fc60f8beb03fa19ac6198b171302124c6d98c2c83ff083c03b86e703fa2fac05f8927185a2c5c29282210cd607fc61988630c121a94377839b10d6221c00c94dd069a0a843f54221917607f2107c1fd0e5202fc34f83b3041e476c60f420f817e1a7c0fe83b30e5258ec6168493041e103c3a0882510ba1bf40ffcbeb0cd607fa107c0bf0d3e2fac8818c3313022c5a0ffc1ff162d07f60fe8c332c9e07f46198221180a02fc61b8ab7041e2c5c44b8337250d088660281fd186602fc34d8221003259b41508223186e1b94382873f0fce224480e820f17d5088e0fe88ef186508860fe8c3307ba02fa10fc34d0dc507f60fe8019180a087c61b8b17066e1b1c44187fd07a60ee477c8bea843f30143759583162d07f605f83af0c7a087c60f81fd186e1c840808efb17d608840e286a302f62c5a110caab0c121a944b395c710f2124c61685ab22bd087e05f83af0c7a25d44fb8aab043e04044f58c36843f25d405f89f700460ebc55b8c370e4203b4109d0c1261107f63758c05017e2c5c19b8bdf1c862aac35181c482031c8428940bf820218541098e4f043e30cc05f8c370e42385c5f58b1706864d8c13c8d3703f9084e58b8213182602fc7c38c36842702fc61b83930202084c9b28697043e088450d84b706ba089c45942218012087c05f8c37186609e48548bea8427118c10f8c33020202fc61b90bf0d2e389c92382210b024134109800904f22fac9338f06844302fc61b8393043e2e0c1988c33017e30dc8548b7f17d5087e05f964f186d084e05f8393186d040610f80bf186e084c0808c04843f2c5c61980bf186e084c602821f15562e0c8548beb19ce217443d8b028427087c5c18b17155608846198609187621ec42e8ce504262faa110cb83043e2c5c05f8c370cd60f3c1a183311a8e3b2210fc0bf142230da109c0bf1df230da100c6f51122225c3de8743020b406412a893e817f080405f86972cda0a845c186e52ca6393c1ea80bf0de2046c0828e1500ee4e3c9c840bf97062aac109819900320a9c3728f1700fa1b3c05f8c0484275a5c5c186130de21b94109873f29b2027443c8c05127e516c351860f271d084e3728aa715560064442870511261f9c1098195185a1b941538f170d9e49bc9d9848f0e123e32109c2a71359083e4ba86130d3e1bc437c9513041e01846e4821308ba58fc9c74213885224ba107d3d70f3d08261da8725046a0fac1038e7681830a4c0604205aca60806aca8c3283ff339c61941fd980a4e7c58b41fb8c2a1a5c010844127563f3c2c392e9263e03cc25741f78dd225ba0f1c1290dbe1b84384870713de50242aa41d7ad62102a0c4c6032d41020e2908b3a80f73f5c4d14073a28a478200cc073003209ac656401980f600645fc407b80f632b4135807280f7020c644807b0312075c0f181ef84c601820f1d45d17f1075e03993d7004632a45ce86eb066a56020c4c13717f21ba40398ac5027e062403b408397f21ba4039808300f604dc0c4c37100c2) (q (ReplayFast.packedGroup 6 0xa4016843d182e010405e80e10966017c03880310fb628d2038c69f012600b4020805f006a10bc098955f00b3117433940418126008402c88b6805b14bca3c4029813e14bc34f8029003e0dd497940298052004c4a680ab00e2024c34f809f0a5e10f40849271008200b2084c093087a0bcca6080591bf644b49ed40ab8a5e025c98293a10e121554a60913280e31a7c02f8013013e14bc2ae82fb20c6413403892710c520e544df96ad06c901c60a4852f20c601c4020c52f0026052483183650dc6054412b8627008100a602f80130a5e1c949d0869f20e602ac2ae963720c600a40a8814906ca095c52f835880534134297906324e218a44df8365029e00a430581848157027c3928ff70d3e02ac19f8109280649c2055c09f0e4a3fdc90f8093002614bc8018ed105ee02ac831825702c605240c24257806a0d9457f4107944a35a41d3405fa3a6027c21a91fd24e24a64386810704ae017c84582cf265a22da167c4550261017e167845908ae041c02f852f086e474c84f96a5086a47f43868013013e17ec19082cf08b249c494c810704ae2adc135839500da35545af80ff18cd0b3e1678321a3a610d47ce92ff27c213ec27c93e8859f14bc21a927122d6121a12bca6b0bf22cf41678486820f10d494c91d3020e09560198320820f10d493882551226215c84f810684ab10d47ce8013013e0d7c12a809501320394b668257236e4d4caae4255886a4a648e9852f04aa0c8453b4255886a49c4297845522d610d47ce91d308aa49c442b825523fa052429784370026121c8d892ff11c25ac43c4435f802609ac1ca435d82c64f5401a8a09236e0642190c69b0c460adc1414219806a26ecb2f402d805a2f1a009c013137e083c0b38eb8841f14bc21a92a30075038e3908712805b007c8c74013805a004c8fe87091c2d004e07186df005a1a7c31993ab002658fc04f867308ba271c06c91eb071a41f2071c35d24e6083c973402d86be0d7401680e30126496401a420f81ca0364107809f0a5e059c3b1898b1f160d22071c35f06ba0d6c107809f0d3e31bc87b908b23d60efc6e940718a5e16dc4f98070805b0d741ad820f0059004e1ae835b041e004c016c0210036027c297962f0e1a50c445b401392460d7401680130e1a0862009c0e3005a027c0098ff706b6083cb328d7b1d6e58c489389932005038e1c689a1005b004c04f80e3005a095c34f8bf721164da46e9402d813e004c2d88efa8027027c2978707005a3e7439585f70ace0fec009402d8e0e027c01689c721160f9412b402d8e120d74016821884af555444f420f832e0d741af8321041e026401a84032c7d083e0cb86df06ba0d7c12b83210d36027c297868d0d26025c01a820f0aa60fec07587150acd083e190819706ba0d7c34d86df0d26025c01a9499168a11741078e1726510c860a88257832e095c36f93aa85073f2c34742579226065c1ae8a4f270d07e61af8c6e832f18544df4135a41a3caa098c617293101fe14a8f4c8093027c2de8efa8077005448980e500764f5c81496c0807709ac00a88b52d76039c06c8099012e02541b7851d00fe00ec4c28a5913c228cc1a8928b092637744138f9f1e1a12fc75a8ff0807700ec024407f92262aac4ed80cb14e1012603082631e2e1bac098401580fe00542c38c5700921c948ee8d9506420e341c4405b8e0a37743e9835106da2ce41348b9e809301fc00a8c5702ce016c09a87072276012482f413580fe005462b816700b6012438d405b8b0e364c2b586390dc21c1c7cc40498b7e01fc00a8c57026a2e3c2c3804904d6111422a907708ee11ec2af805b245e065c31c87070d3a222c38c80610e861a8c46286c0832f2e3c0b3826b0c0e1b7c7cc94b30e1209dc58d806100da2314445873f0e0a219c3fa87d30c96192436886d3150a1ddca634135813e0c7434f86df0505016e75d8dec802b016c31386150c2e184c30c86df0dba098c03f826b02ce2d6445b8a6d296614ac91785bf0bc64c0c987951b002a1c6438e848d0e123c9c44e8057136209d40cb81af25a204dc855922f02ce02fc39f90f929162244a1390ba80b701fc12b805100b61ac4231826b2a2609cc02d9271007604d402d803b24e2098caca838729b104d61a1805b00a2015c00f8263118a2e3c0b3818503f252cc981930f2a3603bc6bd81350e320b36384870b114907e60b3836f0dc20d6c53684dd059a07e46c88e131d460e1477b41f9871e398c2a281f8871f000c7178e3b1ab20e168b290de83f33bcc6c58e111d4207e473790de859b30ac47e8ca284af095c22a85392c79095ea8989c7006a093ca59407f885210e44e382570c5201fa12bc43908520b3430c89dd04ad0b3621c8429138e0e145654257887210a44e3838f047e0e6412b809f0d3e0a0e75294b284af10e421489c70c321b8c12b828327323e8c65c4283859a10e421489c72996012414184731aca4f7a1ccc02f047e10cc21c8429138e095c1c9839907364aac397870b27e50e6e84094b28733027c34f9436872740e40cc42cd847e0e3c21c8429138e095c166423f887210a44e384590cda184c11f8e5e859b09aca5984290866038425880df086a48bc20793030d7a3654166930f2c220184024871f0e0e1c2c95585230ac212042df8ea50e7e229c38288c50fea20c43e994c707b2) (ReplayFast.packedGroup 6 0x4994076878b134a421cacc416d80ee27b448b8169a482086c3c787fb1da903b604680910116078a071c6e901aa00bc046809111ba4f9446b40d581da013602681c7140200bc47880d5114e1e3c920813d14c9035637489828063022c04780312485013601788f1038e2804046808b14ae01349208a65038604dc06a89191495035601788f1011a022c0e5804d838e280404680910116023c3c687870f82423c921923b01aa254a018c7bb211e023404882330d961632017c02f130600c452b86e9009a254c81a808d012248ec06ac02d149500c60178031137a035460d89de81ab00bc4c186e923564dda026c02f130600bc0e387c3140100c60178983005e00c44a9802f0dd2008c9258a30806300bc0e38a010116023c0cb82210f9d00be0e3809123ea00bc018816d009a1c841fc80d5128a26944b88a270cfa05a451b9057141a19bc48d90310d9903560188721009a0234048867d02d2038c37480d527ca267a071c08d012207ec4b540d580621c84017867d02d203544a080bb122d0356374808d01224f92026c02f006206640ec81850122022c02683911c390136018804d0cfa0ec40ea80e2809b0234048804d07223bf2026c08d011601341c88dd8809b0834018835b1bca00bc0cc81d9057e022401a80d5009a58b2106c0d50062068c96840d5806205b41068391011a02440458efd1c3a067c06a420d805e00c40cc81d9057e02241ad8de50d16464c0a6803483b30b0c018416d80620ec40b641d3926e2704046808f12c6426c05cc269120d00c6a00937f017200bc01881d320e2537c390808901da592c77c81d9279e5ac483041d9a776075c05784ae83a71c8497d81858d124dfa05cc03129be50042cd820b0b324afc7c886e30d0a4dfa018c02f00621c840468091011e4dfc05c8eed1e0a40bc97d86f70d06421476e825103b2232c7698ec31dea0a4c1e88906817300bc018872103a6075412b40318e420244045808f1c0e056c97d940126fe1664341908514e900bea008185017200bc078820b040e08340ad8e37241100be0c2827b01720234045808f25b600bcae8803109ba37549f3937e805f0244045808f1c0e056c85e92bf0b3200bc3718721123e1a1c9bf427b87f202e4045809104f6023c70382b905621c849b98d9484f706140138b3d054906161db816d8e42061205cc3b70e420614173872104f602b405c808d012248d434f82d703b20bcc0b682e50b0e4d94338851725023c320b6c2d705e6185434f808923920a0c6418de529be1adc0b696b085e71c840468091011e538448f8eec85cf1c8413d80b9076e0234048808f15ca0b9ca708eed1a6a0b9411e86cd02b2492c51642e7876e231c17383a6859f27049bb896284f71c8413d42a5a04e12d213dc1d5076e095e33e871284ab04f4a7042498116023c9218335250a1b1a119c08b011e33f2110c7c1248507eea26923a83c748ec41e9264839749944c141c781120234048808b1b664a4c52b81c7149648ec4208847210e1e440e589df075a36ec4c189bd24ca23c4118827b125252344a9833f067a4eda0e5c091011a36cc9498a57038e292c91d88470fce4ddc4c141c79b664a4c52b8725011a024492b92930e4a19f44c180910116210c42388270fce4ddc4ef83ad23b612fc5184197a91a24a20c2c67d1d7904c635f92dd0bd1045e19180be8213071c05f404195c2331c10d8d04805b427c297809f005a045c035813125c2065c084801303ae017c020832f0309065e8318623046506160eb836506ba092437140418212004c016806b0d36017c04f852f23824bcc48980408263045c0848013005a01ac0eb869b00be1abc710922b0c36238c01a9193087a0baca344117802601ac01681d7022e1abc71088e3116d045e009805f005a01ac0eb8117137e042434d809f0a5e419493892f3065e0d9208bc61b0c4622dc0c887d6821300b4009806b003e00741b28196817b00b405bc09f12260e0439287752c961972035c02d0d36248c02f852f00d616dc05b9063264210f2035d09f0a5e00b40359063017a16acaec85571f1902f601682b90a5e1844384931d0aa902ae016869b0e425994308809f005a1c846c1869b2c760954009929311de017c8f581fb0083072c12b402d813e14bc01492930e423fdc8a8870d005a16e404f872127424dcc6ca80df1da21dbc9bf402d80521c8401685e11d8e37148b1809f0a5e08848608719008249c40b98fc70ad5010629780290e423b1c6e2809f04421c6440994d30ad64f549b69408805b3b1c8b1852f054a15a40b992708053427c04f802929a600a40388041002600b421e8c1701560c9405e8117072a352494440bd805a027c29780bd02ca04c4b178709218235946e880f4817b01c402f8013013e14bc2b485e30bc235948608109288a0e540a881c0815700a4016843d182e010404f852f015602f409885690bc604246b24131813e05940b180350212359407a845b0acd04261588106817b00a4016843d0082305c07084b3017a00b40558163006a26c42178131137e49c42b281e30e3502f60208029005a02ac02f852f0ad602f41fd89bb146a297c3eb40bd8a5e15ac014802d01be155453b870908ba3652055c09f0a5e0084b1788b70e1a4e8a038c09f0e4a22cc2ec85e30bc2534c8608a231aca08ec0c640418126))))) (q (q (q (ReplayFast.packedGroup 6 0x13c01b801d211a45a46b98011036a023a008cfd11ce23f9c2a28e23002205d475395b90ee6206c86591c71e06080c0d681330afe3f7425d83f109d6126a008cfd11ce23f9c2a28e231e4609f40fa85e7234a485c00884b91fc6066c1658fdd0bf213dc3818c3d2615023e0328087009e45a401b8021003635cc047846102ba3f9c7a58e230c7a00240038faf1fd202a4791818703ea179c0b2921713323e6a054ca1302ea0c6c3314065810e42348b48021015245a46b9908d010e0074010804f019e01947388fd11e963f9c2a284652552081460782691d3a2ec2067ce711fa2388c0da827d0376081c7818fe7035606b49c2857f187a3f7425d80cf1fb211941bc40cf840e48540ba953524220574a178fcd18c10196043908d22d2008403280a99fb22eeca9a4065810e013c738908d1fa200dc00e801b003e35cc71183ef1fc6019479180fb01523c0c10581ad270a15fc7ee84e909764dec24d40a99ae6388c043801f003642347e8804f1ce23f8c0328f23015245a408f8fe70a8a11943818f2103362b7a032c0651fce10f4b0b40a989f23f8a047c087009e39c48468fd11ae606d40478f0303c2047c0ba8fe7024e3a9a047c1b501e6021c0278e71211a3f448b48f4b006e006c6b98e23019e3f647f1808f09ea3fa47ee84bb01a21d6491180a9221a3c8c1658faf04620d02068d0ff2b6e3f9a067c4f71fc50336b28916f0ce5031663b8b6f20622f4a05cc60d163902469d78060811f13e49d3408d835e06b400e810681170c940c6408986a21ba44429087281e01e62c3840f21ca50e46f94057876a1c9424582b90e36071405683a704164eea026c13701d100fe1988dc2806321e4473402f98422ab40508b86800300c40268879203e015c0008697005e0134448803f0dea1bac366861b01124fc41cf82b700f219b43cd93d702aa382452d93b880f300bc0268891007e1bd437586cd00f21be40008013267e282c2b98a1480f30004017804d11221bd437586cd0d5e451c017803f009a224437c85770aea1bc4009807880af00bc02688910dea1bac36680010d5e4cfc3078949204624ea01fc04d112200bc4e88901006200bc0268891284e1b3401f80010116023c1ee833713a21bd44ac89310da6038a01fc04d112200bc01f804d112200bc4e8804d11220004017808d011e256484d82630dea1be437586cd267e26ac2bb811b132900fe4e88988801f1a642508f950d19003612682631e760d9a000c0b9005e00c41e78ab70dca024404786f50df21b3c37586cd23ea2e3c000835b007644d493793dc800300bc01883cf156e1bd437586cd018a003c06880cd019e02340478057000227ec00680d501de00fc7738eeb06fe114426f8e90807f00bc01883cf007e2ada077c091011e41dc8688fa081ab00bc01883cf156e1bd4375836f0122023c06a81b3007e41dc74f90a71eb5035604680910116023c6ea8eed0ca63bba006c02f00620f3c55b86f50dd61b340468091011e03bc07986bb050e132406a8eec800300bc01883cf156e4e64000800d01de1322006c1b32732449c1c54001a732015c0178031079e2adc37a86eb0d9a0dbc09582c51b96000483b93e70cd10006165800d0002033c046809102b63b4c76e82e105023bd43d182932c5104ae0178031079e2adc37a86eb0d9a0dbc06280d1019a033c046809101e60c5c35d871f01aa3b4c77a8edd214e0a4c74a83e10aca3c2a02bc02f00620f3c55b86f50dd61b3402b8251273254ec86e961f05ca03bc07984c902b6035683b93eb0cd1015e8fa802f00620f3c55b86f50dd61b340448091011e03540d9803f08ba41dc7d08adb27fa195402b92f9147d00fe0d9803f0c09035604680910116023c6ea8eed21aa3bba018c02f01721bd401780d500620234048808f0da21bac366812b12e2477445996530d4616fc0b68aaa825700bc37586cd0dda1b4406a8031011a0244047812b134a22cc2df91dd0b1e1a8c3578bab136904ae095803117da00c40b4802f0da203540468091011e273c4ec91dd11661a8c2df816d9756163a0b4c02f0dd6594c366412b825637dc018412ba6ee1f94422802f0dda1b4406a808d012216344d240d59b6600c205cc891009b2754017403192c6013449b808b011e00c444887bd01720b6a018c03101aa0d6c01786f10df21bd437586cd23ea44d4076c03b29dd03560e9804d809a233c018808d0116258c6b3801313d901360268891107e1f7c1db8031005e02240468091059e0d6c89182c3183627f44f582b513e21b3491d89ed25ee297a026c02f00621be48fa801313ea15cc4f6403192c626340178ab7011a0244045808f006224dc30a89510f161efc3f0884105b60b3c1318061033a27b4932923b119e04ac4f84031931a00bc55b808912a21f8416789f705c62792017c02f038e241c01781c712c600c44c680d5126e022c7a140319df20132017c0d5049224b406a824911ea00bc06a8249006205a44a44031809a092401780d5240204f40768923128100be06a802f038e22f4467803111ae1b9c11940e384d20b52018c02f009a00c446e87210cfa450cb1d4031838e00bc46780d5006222f206ac04d015647d406a802f038e0234048808b01c625c44b188c3017e25ac292821b1489038e02687211c2e038c8fa80d5038e05b4076c08d0116) (ReplayFast.packedGroup 6 0x54a408b7a825701f415e92b280fb04ac03e809f1bee059c356869f0c26049c8f59513006a17f451f414b8aee01da095c07d1bee1bc48fa803b02ce3ae4093812b0ce635ba095ceb914a61a7c04f827123d619cc574803507f657b2093c273275a0182090cb191e6d03b611f892e80fb47d437c86f100fa00ec3ea407d8df237dc03e80ec823f1d0c80f40ed8de203b200ac965002a2ff2083c11f1856041c615922f0e0a1f4c090888b0f820b0c150812682430484615411f823e33448fa807715ce48bc027411fa3ea48bc165888b0f82047c095808d8e4a0eb445989c31b66066486085e3035a50fc046412b98560b2c8fb81278f4e2d9a08fc3831856047c090cca32a522d9a08fcc2b28d6041e63880bb16cd041694981050dbe269a082c6df0d3e0c74082939d076646d439291dd020e2bdc459811f1d7e08ec164411f8d3e22cc9ce83b3236a031a083c69f273a0ecc8da82f7067e4eda082d0730e4a0e7c2c892b7099a380a000c001114503be000916681d300043af40d580024402065c0010e6503169b383768153291c44580790d461f0413181ee8143221416f8078811f14e42b540838dd25402037c16b12cd018e39083088093035405080c5020a01241d7869f00c6008c03793d723d627dc55b92ab261e051a037c0d5004601bc5078cf115b250748b88ce8809301bc03180d50106008c0248cf115b250740168ce881070354031806f015237e40478cb7273e020a047c06104c6023c37a8891112e1f2c3a1910b190e239c59a408f8dda03bc336869501d10126024870901d2046c13180cb123a03bc9eb866d0d29012604786ed01de56849eb8048811f1a7c37a88910f96454438891eb01d2185408d826304e2023c1b392f7043d03a601d8ab681971bd444887cb0236244c131808f06da10d409b822880df03543ae806e811f1bd444887cb2216023a037c1db0de9018e083806301aa032c00c806f283a00b464e406f8e4a2b0c5fb8c9d0ae601bc37c40cb81aa018c065892b0d3e1c941d9811b11ca024403086dd2742494c8bd40cb81aa1c9408383b319e2032c13180611fee514467494932825032e47e80d4811f2b0c0478c9c80c7018c03840c7867e3592031d17707661c9445987190a0e5b1c031939d04122924105956f00c1018e45987250e32141c8bb805700c5031605080d5015233dc06280e9194e47d4065811f07261c9452c88b30e32141c090860b22b60bc406341218e4a36ba045c73f214221e4108808b0d85047e0658d23076629646fc873f0e0a218c3e98dbb15da31dc1a78b6f19ce0d9cacc806d04c6456468740e98152035467b8df90e0a1f4c1a888fd1bba098c08f869f01d1047e0658d2311fa098c6fc888510ba3a1463b8b6f19ce2c04036405780ae1d92065c69b0766296430a80cb0b0e44ec214843905dd032e151892b194d03160548cf70142035466c801716de031413188fd11ce329c43c800d8f960032062c0c52856343c09f8aed1bc6340c6fc8078818b4c6c1268ca6802f02a467b80a101aa00046918cd914aa0b2c6fc80c500da1c1445081590fa60a840658861194e256c1d792ab18ee0d3ca1280751c722324023824704de04841fb8016819737e4062806d1a46056415087050fa61a9434f835111fa514c6ee826310f2032c074c13715da55ec8f38d0e81970edc75440c58d3e296433695a111ca24bc9148d0f04c6236447e8aed0a7a329a050c0d5015237e405080cb01d233dc66c8127018a451c08f40c597a60cd46fc95d5054204ac33695d500da4c3c062813386b652ca095c3d526c9049e5e98cd90d46034443c893e823f2f4c68f8199009e2bb2082c2bd00c103be375875d007631d2074c0a1019e48ca065c0a901aa03a4077810500c2046c06793d7023e032c5e88bdf179d047e5b68bdf16d504165e98ca70b8623f2077c263057a2f4c6538cd922160cd43e783f50f821d0c0828d2281d32ecc06a80a919ee020c065c26928b9028606a80a9014233dc0748c9106a2032c56c89ff19d223f413192b28197514406540e9815233dc6fc809d2226316a050cdf9014203bc074812b27ae514408f812704d22aca095c06104c6049e3e6910b123a310a074c0a101d2041e3ae8f1681d30284077872501d251d46d740e9875a1c9408380e9023f2e44548891d17e604fc131813717860dc4030410796d22a04594941d123a416c5b040ef813a477435180a101de2cd41638b9a81df3a3401d875d0dea22443e5910b04c6018408d809127d630a2050cbd316de02848ee86a3013a329ca9487cf0e862c0a04ed1f51fa60272050cb6f17a60cc452c8c77018a3d0c0369653273a4f5c6918d0313f202846538aed1d020662074cd85058d03560548c31162a035460183372465038e10d930c81ab30c46fc8df722262fa2037c89910b6225c3a1806e81a337e439f40a984d61c8470b820501a202a43908c5b01aa4dcc67940d598220d3c19b89e900ea40c46488cf51766009ca498ddc81a34a4c65b40cf968628745d340a9805a02a44a78bb28153253c60886e925262d0c944408f827e50741b686611e3d0196030944702960672027c21b204100de36d8a3905a23cf2008c01102223f8a008c087211a013c7e88e7100ca3fa40088fd91fce0fbc2a284650522249475381751e4500460328fe9010e)) (q (ReplayFast.packedGroup 6 0x4e7a080ccd9009e347a068c11f01a23be468f40d1823e08841148231043603441ad821326fe50042df85ed10be1ff41ec80cf1cba5bbc0a381010cb60622118d453154908a63fa885510f208a4118821b15da318c5484231a53e17b44298bd28453215472e9123028e4f540188a81043617b42df871f221215b2110c2131df2336208fc1270026012400a889910b6084c08f8ba7179a17bc548411f8092005444c885b112e1d0c08f8cd30aee04c208fc015023e225a109d293040904e64898f010c2a14bc2db855b027108168ee86a31bf237ca0ebc1b31f110706af396708377044413640b9824e02e20c1c5452635056ea2a8b2e8227044c1204017802e593c0ad4017802e30540dd8cbb0dd2060a055c5171fc9005e00b8ef902b5005e0ad8213015606ec0e081d7038206ec109815b0c7a08149b18315068609e403a89e9001234dc662893d176e2e6430a8221002e50242978339241618e2110d40102e61584a0485588383056c5f18b8b0dd20702109c15b24da084c1108b8b03831cfc43c937f0d460702110c1bb042649b40ad863d040a4d8c18a834304f23d9c7b2822116f6284476442218376075c13c9111065608820ebc1d717f9084e0dd815b0e4208141098023056608e40248229004e08c41198cb3270632f2119c15b0e420cdc03a8cf905f233b2118c15b0e4208c2114c15b0e42084c11c80490566008c102926d037608a4118cc4918b2317419b82f8845308a419b807513d208c464a80a1191908a60dd8bfd19664e0c0508cbc842718f40ad82050376084c1148bfd02ea40145644229a4da056c390863d002e0cdc03a89e9046247d49bf9401045208cc55f93bd003108ce11b83af26120c7c8608593074d08c619b89e900ea2fd45558885049a1eb46d8422999da446c647421382b61c845f18c59156208a462e813d0092088c61f83af042508a65588c4924da072e84b934883832c0c10240178452072c114870f0e1a1c1c0ad8efb002e1a94b278c14802f08a40dd8bfd16f60cd433a801723ea066405f8aa10d86086c76640178d3e056c34e8697037608a438386f125f62ff45fa8b7b1556303415383350382095409e801706863e3a0ebc1d7174108a638787070e1a3bec0dd831529b508868fa8bb483af02ec10241cb8d2e2aaa0e0c5171a7e4a220ddd29302b5061e48e82af17e5056e0c380b502b5061e0ad819702b618540c38be3024e0af40ce41af805a049a0c3cde702b73064374815b197e060e445874311ce08120adcc191b0a4a92097c6ef0fba428c84a4127816a036e06d811d823a098ca2e81ae81b702bc8fa8f5f0de2184c05a86af1c421a5c9f892511a9e061c06d81972cc6100c09382bf146a056c0aa826314360e540e5834d20d2158c0e04127816a1abc9f881972cc6049c05786130d2e353c8fa8f5f0de20e5409782c112d235ec174412fab8225a2093c197016a1abc4718613024e07140c38f5f015e036c37891f50d2e353c9288e2103ae0e543e2809f255e00d41a6812f0396098c03086390376133c02a888d0305072e3788367123a1f4c63090ce830f1abc30740db8de202d48fa80bf1ebe4e3c06d818703962f845fe86ed17aa42e20e5c21b17aa17aa0c3d1f50de24e3c05a93f1054202bc7af8aa3153e2a8454d942913ce225c54e874307ba407c54440db817e005444c885b17aa17a205ac197043d02be0cb91f5015e061c1d8821f1ebe0d0c48981cb143645fc1108fbb170a08a40d1819f016a3d1415f913101b502d62dd8697053e10fca2380b5274a3ef4250823527a508a610f8fbb03960ec411482cd288d08a610f8a1b122618548cf8b9501224efc51a4221832e087c057818712260ec403090bf246e08842d781a720f2229401a4221832e47d40578187043e072c50d822b2715072e34b8615076242dc9b281550e5a2ee491b91310d2250b435a8f451c05061e013821e815f065ca6c8f17043e47d437886ed18da3184972864e801f1a5c30a82c3057e0ec451d81a306b6518cb5d85bb289e29a400780f5015e42c40e58f49030d052e2ba814a843f3d7c55b420d831a08263928977047608c4b5b83ad0e4a22cc38c90c10591081ea308faa84072ab498d8ac6806f1b6c01b829d1c1907ee11d8913070107be3098e93234e18ca0f1d237121214bc831920b145615620edd1310505076638d85070e31075618080be83a71c941f3931307d1072e200933a81bb2c149ce88b32d6e0374a3641238246071e1f58a230bae22ca0b5c16b1619070e5f88279163906ee34f822d1ae637820d9c5770ae2343a0d7c6e5110a224c00a90150de906b6a4692ad223d06ae03e861306b641d40938aca833703040ba8cd1032f0f0c00a418584c608f2060c0c102ea334208dd1f500ed03066268c01069e046c0c28ccd0de203020c3c3b11dbd0616b278cd1189a1bb408d8cb5156e1abc38f933f0b7e42e403b411b823609ac668411b956e046c1318c4d123a3002060cb3f0c7a3344339942711221f2c1b382631ade4d943038ccf0d4a03045ef41759d8e458c1c88b3f189a19ac666937f0d4605ea0b6cddd0db22f220b5d0f517c1035e0f9830701ae1e640774169885e04b20aed55f225a186431985970c69056e99c806082574bdc03ec2711d89005603e89231bee01f400986f90dca00ec09580bf0aee) (q (ReplayFast.packedGroup 6 0x239c8954135914e20a41db818f03d21cec04d8211097e160c8504127801a32c4555812197ba31045ba411d80522f72040c00d183600041d88a3b031e0d6ca318a7123ea06641c980131a32057c2df81671d5a52cc38d871f1cee15bc3848081045e3ef40904103872e2aac06bc00d19621ba4971909902021c145ee821121f61f4c1db82bb0e1a38f2060c097139102d660e800081230d6c371407b81820292030c10301ad0036006811d016900ae8e986731f25005619b8b8880231b8c4e5827f27520ebc13f82b92859003605a933f016a1a5c489801101da005c00a8891107e3c041b7861b0c7a00ac9b290b702aa31bc0a5800d1fae01ec09a8ca113ba2ee48988243050a148c3328001091e3acc7d28f850b1a0c2c828400d801a480c1be81ee80570244030802b0272515c09341398122018401582730042007c05a86970022186ca1d8283024e516c37b89148057024403080b50d2e244c00880ed0c3600ac09c81ad03b500ae03082630d2e244c0768017002a226442d88910f963c040d5801304e237240ea814b005611748568566812302d40088091024d04e685f93be81231a5c12581388023004430980911162093c32741ad8c4e242485f89dc833b123c0cbc59f0001061e19695a2830b032c3db4175882e005a0a9cb872a4e2ab461086f31f610526386870923e60aea097d0e3291104ae51792a482031ba445040e992ee0002071c87f2076000206dc69f075e0d6c13882b52996355c75240d1a0ea0d6c0958a5e819f38ac7df82d31e9d02be54a8a8a812730d4243801680df3fbca7f943080cb0ebc86040598e1a5192026d10b221e098c0264033827a0002015c6dd20110046093806f0056014410f803304ea244c29a80590de20044339862f20161a5c94c9387066645aa02cc6f11ebe0e52019c21f00de094430c803300561a5c02c8283087616dc272405980de094c30c8e9680570dd47af8ab7122601bc015842f0c52006c378852f072a0192015cf9d0de2005c28b802b156e1a5c85b8c3525320ccc339402b80561bc428b80171b52016461a402b8a2e006c03786f1002e14bc93881491b521554388802b121209d43398253166500ae94c8c350bf23724049802b077e3f7c6aa85771451006e00f801b0042110445b406f843e18540ce812680d716b400040658dc6418c4dd8365029e3b6a024c69704ce0702006c5171fc500061098001001a02bc669400d8426000400685e5019e012428b8023174e2d040418c028093033c00b80650426000402481750ae201ac6278b41202219ac66a806f04f2073466b4001819e005c000806500d6003495380bf0e422fa41e7909f18462c549b98571066e30bc9b1807504f22aac7b28f830c2a1a5c46040cf84d60192024d09f00190006006909f01b602bc08f86e9079e01940068001019e599c59a83f9033202845ad400180922d845b4857100ca003496d8b5b082e0d547228141102e21e4068846d08de1b1c35f82170001036e0358b29066e20bc63440af80ca4a9c006406b9df20196032806b040a065c55b406580d6036c0328b2904522c52032c06b01b608140328c4f13a222443e5820500d60034601948d174e008c013806104c603a2032c06b01b60034057806504c6038c376891d04021e945c0827704f2008c1158c2e81c7003403580af00ca098c5f4815310f6239a06dc00d01c601ac00a88910f96008c013806104c6036c074c2051806442c64340db80d6005444887cb001a008c030826301d20cdc06d40e9962a442c59a40e3840a033c06dc06b29ca0052060c75701d101ae5b78df90e7e21e44738cd900d61a7c00683b70092529c3928f4103ae347a035cc3117a6020c5b74039872a1702006d1f500d6003410980c118062b34643835100923b3c66c803913fe05d201cc21300923b3c66c872118061ba439f931b11fa218c09b82632332385c5a08cc126e6313c044803919a9030603580c101c62a92060c00d00d6030456183510092036c57681270aee280c1578f2e81b701ac0608a81066e0034561964f15021c8457589e91c2e2ad2060c21b009208cc06d821b0dd2013c9658bd3005a06ca035c0bf0426003400c8cd30dd201ac63980c129022f32060cef9035e347a035c351077208a468f8b69066e04bca798ef11a3606145e6400d801a03040358b690426334c05f8101284a52341318bcd049a08f468e80751a3504061098cd3066e1f3c3a18bbe80d703040068221042601243908101180601ac0ba9599027e15c44d987cf0fa2219c418885b0bd215242df86fd0a461b54a39866b0ace1a8ca1a8cd480d7084c00681011682300c0608ec70cd63354818806b174d0406110800d01b6038e6da8b1481b7086c374897281a321541ab940081830884068821317d2313c6398b290dd2072a006c22101a2084c060800d189e31cc0718c76801b04040608221001a061c06d80be830f274444d87fd0426036c9a48c02801b04040608213044233646188d1f04364d240d687f5001a2f4a080c2131bf208840688ab718ee30c4080834f17a627fc0148d0e8183088406882130462300c66c8c4f19a650740c380c0846301241188c7318ee086c119c577276908c60248231186202fc37686f504362ef2118cb6f0453061c09340db830e036a110c213159a2a04552811f8dd2) (ReplayFast.packedGroup 6 0xecc39282550926540c421886912b601b45828122836f00a410f8121032a1c940d882371142423c01682e1040a06dc1ff41b18052087c09086a11142423c14387250766255c8ed806b040a06540d84287850e048439f87f5017e0884018c21b00610bc607682a300010a1e35085b3050d005e223801685df119c00b42e988d2005a173c46b002d0b96232801685c715c400b42e18afe16f216fc57f09650b6e2bf84b48003168400042d98b46000216bc5a500010b562d3800084fb12ac00041a183420002129c4ad000107162ef80008377177400041a7834e00020c6c53f0001055e2d78000828716ac000413d8b520002076c5370001036e902925e80cb448c032401f803e50c203ec07d01b502368fa808c81bb120c0dd404980924d42063c6dd02ad02ae48989f680633b5408e40298062008c1d78031052202fc014922f00e2015e09082210436099c4f1403180ae1a8c0189147017d00c60e2806d00ae1a8c8ee869f0bca00c4ac680d10a2e0e546a480ec8063081472291dd044200c408e4057a7960714036869f046e015c01e83af015602fc09e94a7230e03745828001096601941338493205a0e541508fa9226e050a055c1c500da0954055820911664e74063818c815708dc2f281c500da0474309869f00ae00f41d782670d8621e444188230ffa094c9268001092640b43a084bf0542103c04d82c3125e57b417d8395002e02ac28b865506364d4c7ac425384424d2409041c5823a015c01e86a50c1207141bd8212838b1a941d792ab05424f2ca6e40298052015e1ee912300da084c0e286a300ae1b241bd811c80af095402b912304260f7403688850f5a0934131811d04ce405a076c267251101ee34f80ed0a5900fe88f811c80570b5403d803f005648ba01fc0bf0e7e21e401f901f0442094c392827c807f01ec30a93af04c600fc08e42d5a7ae01ec48682a105aa088419a901f251221e491787bd05b50b5605f82530e4a48bc13ed38f1f11094e03d965300571854015407b85ae1a8c8ee82d7007a1a9403686a90d4e0b2c13e821f017e12e41298221066a0b54917870520560b643fe804325c6013c94f83bd043a01ea16ac221066a0b2c13e821f05be40741098a0505aa4a2216fc7e30f820b6e8a4901885af0b2c13e803d1be61afc364850110f10b561a18d3c85a321e4581811c8227435c090802f0442086c1d48113068e37c201cc66d0a2e09d401c42cf8dd200bc69842cd8212003405f42c98dd21cfc3fa826d269202e2163c26903b50b161628234825f38e411d4041846e08cc1158235008204ba162c2330456261c72e42c1a45e222a15ecdc708c10ae66e3953482ef05f40bb8338855f418c1b242a586a20d3c0d642a38bb2000214fc10703ad0a7671c814a806f00dc6ba812685231a847604287813e461a0d2c1a500010036006967882a700340a94285801a25720adc00d02b5070e00681c2840700341014283801a54ba083c00d020d00be006802e839300340e44145801a0512020c00d0081016e006805a82130034084406d801a01b2140c00d258509f6006952684f700342544275801a2312137c00d25a509b600696ea84cf0034a554257801a28ca12ac00d1309094e006897e849f0034476424b801a23ca124c00d14cd090e0068a4c84830034645423f801a337a11ec00d1a0108ee0068c66847300345e04237801a308211ac00d198d08ce0068d0484630034543422b801a2b82114c00d15e1088e0068a9884430034605421f801a2fea109c00d17e108160068c2a8403003462a41ef801a31c20edc00d16e1075e0068bca83ab00345ec41cd801a2eba0e5c00d12a907060068c7c8367003464d41af801a2e7a0d6c00d188d06ae0068ca282ab00344f0414b801a2e5a0a4c00d15a9051e0068ac68273003459c4135801a2d7a095c00d170d049e0068b0682430034556411d801a2c7208ac00d1691040e0068b2e81af003455d40bd801a2d9a045c00d15cd020644288a1210e43ec026403d801a020467191f5011632c4046800d0102338c0458cb1007a01c2045c00d0102338c55580d71902040c05e808b17b9040e006803d155634641a889ff15e9035e0068aab0102338c5388dbb07660482040c00d1556020408a835b023a392c0c7803d15ea47d4693821b01ae34640df878f0ff6040a08ec00d007a2bd48fa8d2715561ba40278bdc80cb451c6a88723027a0d6c7258065028e40949a18d94822b0034555803d15ea1ba464080d71a321f34acc4103a6922dd206bc00d1246035c6934081801a040c0408d26820700346588aab007a2bd410d80d71a32493c8448001031e4d742ec946e81af003408e800d007a2bd4a3d8aaa810300346588923001a04f40008723155600f457a82231a3100f6006810319c62aac01e80d701020eaa081c72502562aaa045c0bb16e900f68fa800d007a349c55586e90206338c45987190b7e1a8c0454103801a2aac3748d270e7e21e43fa803d23e64f6201ec00d03322aac3748a710e4a338c04080231902342439f834f0fea377424c813704c600f41088ed516e900f6384803d022a026c059898f13624c9a040c1270002020408141279556176438f86a32549040e0068127004634241db82cb196247d408183bb1a4e2aac1a886e909324c6c39f8047026e21e40a4813524b6)))) (q (q (ReplayFast.packedGroup 6 0x44c19a8d2f01510306018802d245d02668fa861500aa1c443848099018203a4063814701ce035a074c0190382039e38d8a3b03124aaa063c21b01ce1ba438287fd04ea0f62060c05523ea039c3748709018251541318587081e031c10d92552141031e0ca823281831ba4050822a813324ac08090fb06a2039c3748615122601543868587018e27fc060814302d211042a7842b147e0ee404c40e780aa47d401682e10e1203a206cc147027e06aa008c615002225ec12640c7811208aa060c089047901562da85b9245e1c143fe888b0e861c2402a819b00ee02f48f987dc80ab1c242da85b902ae0304063922f00aa1c3400280d9047e4e7c0ed40d982be063c445874321f2428410880d90272239c12040d9a636060c09b88f9131d031e10280bf0442099c17c40c18b761c2411b82350e321a8c069813480ab16fca37402782ea009a01cc55f0125003e000869928fd002634b800580aa427c91783b1294e030406380050e0a1f4c00780390002066424786df0d26406c04b8361069a01b41ca872d001219cc0e1853d292d034617181070fa9001600083b1294e066424786df0d26083400083b1294e06640fd83a106c600e400240c787620e94000909f245e02b44538845031e16242df871f0d46427c02540998132052a002c72d000a19cc0f0814d01a103060608001213e02b41d8922f114e2114a20858c8183000484f80ad0762529c9178199206e16fc06080c70c42597434640d1857e025c4a3919f0b0d031e84f922f000202b41d894a7206e16fc45388450b1a063c06095c5012e066406386df13761a3438d86b50e12284c45440c7a13e48bc00080ad0762229c422858d031e0e92060c0391e361c7a056c525053d00e600083b1294e0664b3682bf2b8a1abc1cf9653001e598c05680392d7a4382056c4030332186c1838933076216ec9eb8a35087e4e942c393d328bd026610080a90475003e1d894a70002003c0cc896907623ab2007c3b1294e000404c8713058657140cc8715001e031c30a8090813300041d88a3b034e063c38485b90e3616fc0af829e80ab069c0ab82f0804f0b8ca25402589261ba445388a1108a218433c902d0daa0a84a20851480031a7c000907302ae0154459400187621a7c0148023004e000402a809901b200941ad871b05861c7ca3182a1015a01b46eb8e7711ca034420095791cf502b635186e9258e00f2012c39501b20ec4000805501321a7c0148027007a009407080f1228a0bdc17f82a1056a02cc06080ad00d9039628b80e68183008c34f8dd71cee2394b3183fb0182469a056c6e902b1009606c83b10d3e02b401282fe815b1a7c000805501b20394013802305be0ec404c94a7015a147407a819f01cf071c7ed402587621a7c06c800100aa03946428027000a0094011869f0e361c7c155915b0c26375c4729058804b001401283b1000201541d08ee90e3503961d894a72b8a0bdc18d871e81b300041d8869f294e008c013803d0052036407995c525560b7c07340d984e609c41d8800100aa026434f94a70052009c01e802301b2038416f80e50c26039c1ad8aca81cf098c1ca815b28aa08ec1008493066e3f6c97f8fa881cb09c41318027007a00a4036828b02660e540ad80ff04021a9406940d984e2098c1d8800100aa026434f8023004e00f401480e500da0a2c099839502b6036407f823a81cb0ec4a5380e506b61c7ca318e7681cb0d24131839502b60a2407282650cda545a072c51722d2081a06cc1fd00d9026634f80d901ca422c459834880ab00a43748027007a008c02a840f013252b412b409987621a7c02a840f294e00a43748027007a008c04c80e700da52b4119823d289601ec17140e7804e00f4073849312b621a416040e7804e00f4352830881330ec434f94a7004e110421783931391015601383b100aa1c94106820922ee076438c8a2322b6082c6eb405580aa039c07980e11ac90156013803d01f2124c02a809b097e209c01682c080ab03e4013802305f60ec434f94a7005200f404c805481f3008c01486e9016b08d49cf813480ab124c02a4099a65a0ec434f91eb072a02641ad8a3b1bae068c07c40999d5a0e5202ad32d0d3e355428b8f2725fe1474497828b00aa3ea4088881f0012098c6cb829702b500060148027007a008c1d881a702ae397477d80010376071438a9177074e0e9415082b10dc20d3436f80f505ae02b4247940b2bbe07a4b31831d026e01b4131836b0c12358a000c157034e0ec416c80b50002026436e8409043107f637486a524c607f2184c023026a008c014830901a608d4392820d0e320c6c98443098046095c01480d3046a178c2f08725209d086634f82191b9226e431c42d9834e055c16c420b84163afc5eb83a6860f03c407080e711f503366e480cc8607124c01e42878ece00c4143922e854b0a941b440fd81fa3992180c1751cd102e605c823085f713fc16f42f3840a075c13480bc850f16c47b041c79fc2160c77f41b7854a0d9a0cac99703a9048e21a923c807f4d6c018812b024202fc10d873f0fea00fa018c1210246088439f87f5032a4d6c01841958242048c11085bf2792174405f4031806202fa091c12311161d0c1518f6282471c940d882370052087c0908195036e3d842d8820502462aac181825503f60ecc39281c68247) (q (ReplayFast.packedGroup 6 0x6ac0aa83b30e4a3bec03d815705c6106404e404f813623da012c21f0dd2229c38288310fa6004c0d580d927260a1401d8174803b00740008070803b004c00e8025281603b415185668053248406b402581da0a8ca378196803b00a43748001007a00740278493007e0b14012404f800200a4374888b10d20ebc03c802500ca013a03cc3af293e3972032c6a30cf240b436a82a1288252ea027c00100521ba49d888a7108a44e4166819b2792022a00ec69f0039009601f812e803b000403283af007a461c00e8029075e451c3518024803b013c11d4011803a00a437487050fa6004200ed1f50d3600740d98097002641cc03c82e0813b05d4171932e80f3087c3748885210e01e41318e85036d025e10f86e9012309049cf8138803b024410f86e9003a094cb2e9250803b024409c89130c2a1a6c04b8693073e494415b806d0d46033400e818d147e05ec0d640978122087c37481b31226185404b801d031a28fc05081ac812f123c0d98139122637242c3840f097a20a444088e70d7e090435187252ba5024648986151d3209fc1ee96a906c2094c0664035876e00d2046c27d0191017e117822514264fb44cd40358e765bdc0f581a503424fb4059925111c6094c01a404181da297a01bd3ad159500be62b806c801300bc004947e805f00b401b835b005e017c8fa8013020e09d4a59803b04ee010413680b904d20a6c188901e80830d54207817500823e5c131940680bf027401b404f8b6602b201bc037018600b201fc23d027e08aa01bc02d0026051413d80bb017100be009802d04f60a74009802d04f6075c8fa81d502da00ec171402d803604ac009922f23ba1a8c39f82d08037004c090812b245e088401f85d1009e02fa009c02f0036004c48c8f550a2e00dc93592710e1a050c220842f005a4d9431a803d05b61f6c80789b10926095a016c02d03c500de009926b0026436c386801b005e017c01b93fe80bf006c0098f55046e1ba401682392a0204d201bc05f081e006c0178013028616e448c8f550a2e00b41678079006d017e00d802f0e1a4ffc00985b91eaa00b44a1403786064392009c02d00be004c8fe86310c5218bc39689be802700bc00d929b01220d34046909f006e017c09b892302a247f4ae7842f1bba006c00980bf04aa084c09082211376086c10f83b905520a8a048c037005e0242046c923006e006c297802f00be47f42179567213e04dc28b802d2ca602342078943059e016c4538203046e0ca409540919d7226fa01bd09f006e049402f801302a247f4217809112264fdc01a409182a20dd4092805f003600f404b861913620254048409780be00dc8fe842f02a214bc04b80950cbd025e00d803d00be00dc0a88375024a14bca3c8091a3fa10bc00d852f2266282404b825704960b5c249809103961a7c04f92ce812309543748c64806f029c0b9909f006e02440098191024a1c3c4d88639013e05bc09b802f0036486cb2a8923024603a41018eff03723c72048c0370e1e00bc00d9354806f004c0c8812501e211044d889bf0a5e03c421d844100260644092842f006a427c0488923006d024634f92f2806f006c078843b00260644220842f024a427c0b88173006a096412e9655012203cc0708345006d0246078843b0246427cb2a817102e605bc048811903a60d0a048c01b01e2004c0c88441085e04940b2803504ba024434b95a71c1e4d32048c01b01e210ec091801302ca427cb2a802f059e05c40b992a1026e52dc07285bf0aca042404890f881cb017c29782d7005e10ec07240f1a3fa017e02f85b902e604942a985b7028616c401781710a2e0594049960518f61594072405f8aa61c34017801b1d7218e4319802d00be19cc009852f226a464c157405f805e3ae4388870d0aa618e4437836104a20e8a017c02f08b210d4113402f803601b4939813700be474c0098ee32caa00bc061c6e90f9a0db4490814b009309a4081402f823a084c09581c3005e0cc40bd9289150a012469640919faa0ba46cc401ba526006c9b9866b0c261c1c38581ff02ba18d48f589088037006c8fe842f0a5e49ac4a7956702e6458a00dc52f213a0dd44a7929300261c3438487110b62050c37f86fd0a2e05dc00d8441085e18bc2a9833902c60594b02809101860f2c1a180f114f62a7c55780bb151903c628b8a731a8502468da92f30069006e384894f0dfe14bc93881730ad215ac75c95351bda00b485f40138026006c3358e170e124c1a00dc97d002737dc00d80f10a5e083c0b38eb9012258fc1ba909f002624649359271137e0bac38681f914ea092c140889f1bb503c684f852f041e059c75c809100260dd40618137124626fc28b834d01e20b3c6ee85430132054a078cddd04a903a628b8e1e805704ac1cb91f50055039e0768a6c818f08149c783008183462c08e40ada45e0154388813d0182048411b8221006200fc450812b015a16fc84783350b1221347d8818f16fa087a060c13d06de48bc02a870d069e0264060803d046a09b40cd84930a4a031c0368613160a353c16f83951cd5031e304886d12b5030602a922f0e0a1f4c49080a991161d0c47380b88133015404c8149046a0884374870500f202a43e981cd002224ac12040a9911601e44138263290a4de41b94099a3ea015404c8237017e030446a812b005e) (ReplayFast.packedGroup 6 0x769178032801f0004045922f000a1cfc3fa801f280e4c6c0d580bd05e64d240278076801b00f400685230db2149429385291bba007c0358001245e222c434813f0282093c24c803f05460e5c00481970596123c9378679061e0072006c00f0019007612381852249003e000813f245e001439f887904de1b1a006d22f00021c143e98bc9001e00a4000922f006600ec006400fa45e00045e48033001a48bc0008033000a1c143e989210e7e1fd400782cd2692040a007c0330075001600082210292066c00286d713fd00160028001044205240cd800f0db227fa007c009013e48bc0008221006622840a4819b003e3ac400693d700da3ab482e8200800b0004110826d26360902000c01f000a00041b781b5001e090401181ab245e06bc19a821f09721cfc97187f5253e012c008c1f311161f04a03902b05ba050418680fb014a0f343f48754801f1a7400780230055003e47e922f001e1c2c0408275145e539a007d22f0e7e1fd4040826300aa529c0078011003a239413a806d03260724a73401d83aa48bc3ea873f10f243e401292dd0d85004698d813704c64a7c10881e503d6063c92d844b054200f401b91c8801f48bc040801d0399001600780048003004400080088023004400f805f0dd2228438290fb0fa6011c024804d03990126023805f003a0042023c0110dd2017c44587c1114243ec39f87f5008e01cc037814b054e012480c40738046007a023c0110dd21cfc43c804700e6407c0a540738dd21c143e988a121f6013400f40478dd21c143e988a121f61cfc3fa83b928aa462c80e8921030e4b8c023912a80df462c866812680bf004412081ad00be06bc05d813880bf07dc00f401180be087c02f8005001e004202fc22104260ee491788a1235a43ec0c7901d0542017c00f8e37129608441eb405f8442084c91783b925c604aa02bc2690461013e391818a809709a409c4041a21603641b64037899e161a006d38f245e007c38287d300820924166800d02ce0d6c004807d1d7200da020d22f0e7e1fd4a7782e301164d24141400d801a045a01fc01f00d60a8c076912905e100d63748033003e025412582490486055409f80e2806759748a3401f803e3614009804a805f088c6208230803f004c00f40258dd2221445092cb210e43ec10883d11c79007e008922f004a17940178235003e1c143fe8135231600ec11d402f802248bc44290870066442c1318035003e222c4348827007e00f43a08493081e256c017403f802202240194035802200cc1a8801f245e222c4138035007e01546ee813701da0a8c2b381970e361c7c22b848f28161c2c35b804f097d00fe0198011245e2214843826d221d00d6008803306a2009491787050ffa00d401f808b1bba4d2405c403f806a00440198351245e009438287fd114243ec44290871116209c01f804123860a8402b821b043a085c1278ddd2216061c3da92e3028204ec8628263048e0c9413d87810f0a1e0c17a80cb0f7203bc04d82ad092a12fa02bd22f2132010601f818f004a48bc445874323e61c24178403f802200cc0128035245e1c143c888a121f6565c8ae803f214206fc2df80e701ad00fe917888b0e860f441518a20806b0a8c008803300aa48bc45090fb11161d0c41380ed05e229b40cb818f091e496c8ae871b203e12fc150814b0e0e1c2c04d892b05f900ce00880250bca48bc110801f0e0a1ff401d80c10425007e01285e5245e007c11b8057040a031c02a802702ea148c151819d21c9007e008922f072e00942f28885210e00cc01e8035007e442c131824303361c143fe88a121f60104068809f0d3e50540f781671d7218e4a7f801f234e2ba2020c3511bba04dc0cd922f11161d0c41392cb271a084404580550082075c1db869f0e7607ac15d818f01360f4492d941f097d01069178885210e442c16582f2807f228487d8885105a222c413802705c605d496590f924fa128c87284c31cd207d407d85bf0282123c24885cb0a46212c16a8757031e59d40514035a45e02d2019c01106a248bc442908711161d0c019823d1bba442c09b803f04c60bb4012922f05c64b2c10890f90b7e161c9408c96806702240084025a3ea00cc01a803d0466009403686a50c12004c03b80410a4a53545d14041854622ca012c013004a00cc1d9824900220e5c03c9421046601dc6dd869f0e4a00d401e807b15f2145c0ba8041001a055c24982df00de3fea020c3971ca20a8c07680410ad2053c0824033804a00d402f872300220acc01982372636004c01f40338e460acc0198011007a124c041806d160a0b7c03980310c261a7c445892b104e18e4207874080e71ba491782672b4235040398d4a810700cc24980110d4a256c434928b111604843658d6c80bf02fc11f928b0e86239c0ed4035812202fc0418011263604dc04b8249004a185404c808d013a017c01a409d8122004405f931b0026003204bc02501060244008823f017e23f413181db01a61a8c30a831d24a2582c38f40918e460094041809f013203aa041c0b7004901e614380be804b0094032d1f5017d00968fa81d5058e23f4008401d98820452008c0110012004410f81af010604e2008c011003a087c374809123ea004400e81b3007a0094032806d0c121a9474281ad06f604e2032c011003a06cc01280190026))) (q (ReplayFast.packedGroup 6 0xa4001817f00ce00b40b9800b0126028c0098077004a018c1a695cf25760a8c04d812d0b7e0ae429281b504c60e5c1b587c90fa2423c418858929ee4ae404e4025803a05fc04b400980ce00b40048029003a000c0bf8067005a00ac0498071004a0b9c0be8d710bce369c03c8013009a086c0b9809d007a0074005953505724a541cb83b1014100ae03c8013005201c400e800300ce00b401581730c5e01fc00680830c3a023c00e817f0046461420980390102077406782e91b1d020e033806c80ff019c315802c804b019c0168009000600a400e817f00ce00b4049807102fa3c942f38fff0a0601e400980db0252013410d81731d5600ac00585e3054600941cb8099257258147844025810e009403f4071800600740148067005a00ac005807080f300a400e800300ce00b4015800b05c601c600e817f1b4a01c404980792936196403e4079803a05fc6d280710126000401c808301164c2415e40718c5e3d4414c82951f863e0c01e936e805701e4009802b00064a5400e802902fe019c016800d01264d140384079800600740be8e8f014501c6038806d2a6900ae0098003003a05cc005802902fe01e403380a3014a2cac03b80bf12421f44418802b29ee103c0ba809316ba44840368de90579029603c8003003a028c033817302fe02946d28eaf01521c4c0ee81cf014d02a600e81731d5e077c0e880a79c5a3c3c3b891ae814b00a400e801322aa002c171833b1625028e383802d001300f400440978126022e32a806a801300a4383802d012e022c051801300122c4a051c0130116025c014801d0e0e00b4005834b001318ac34f8ffd00720b8c0048fb68117025c014801d0d3a002c009869f00722c441a981750116350a04bc01d000600a40bf870f00161c1c016869d014618b405380a5012e02fc6d28d7f00260b8c613827917cd028e0bf828d26d6028c12d90590125029e00e817f0e0e00b4316862b00fd02963748029003a000c0bf8707005a18b4005870f081e024c05180971afe35dc149928881474c3c147936b074603cc15e40a18e264ae40e88d6a813b35841738eae81373ae46a74099872e06d41d892b90e260744784409785ce49e47a8407f9b4201fc7be409586d202fa047c05d234e023cabc400980121ce2000c319000100560048014812300249e0408d801205aa031c0630001022e0048afc8113002496a4087a8660002041c009228902060048ba480fb4d8c000407b8012286203cc727000101ce00491fa80e351cc000406fa8020002036d373000101ae9bf800080d31bec00040678e42000202fc009155d016e0048ace80af002466d40558012314a029c0091895014600488d0809f002449a404d8012066a025c009198501260048a9e808f002454640458012301a021c009161901060048cdc807f0024569403d8cd6000201dc009171100e60048342806f00245bc403580122ea2019c009175900c60048c50805f002455e402d8dfa0002015c2a301da15a2010c6710001002e1c88000800700041358002800f3b1c0004003800200747448e87004239f41748d5b001605e4718810d1c9a07c482580f71ae6000c1c892131cca01a40158e57060a18bc729804305260b4c1228007002e1e7406a402b8002412c06f866b051d0086000800b0042007474486fb0c390086000866b1d11002e000801d1d123a1c73c82e51cfa0b9c6ad87351cae002c73283051ae6000c07e806700420604043839102f2393406f80e11c6207c40158dc7080e10142018e83200200b474586550d7a09fca4a8586805b48e42768755244e443416596151ca500ae0008e891d0e39e41738d5b010e03841728e7d0cd61182010c0010016399400e8e891d0e39e41738d5b1ae6000c1728e7d0e6a395c37d802100a2394c003863d0b15002e0048e79003a3a2474382e71ab635cc001804505ca39f439a8e5700ce043c8268181111205e43b78e4d004238c474581f101f60c4c0158343069239cc31e845f013e098400584b107b613b4741402b8012000c94784612a6a40040d4953d05961cf2014c26b00010096313919300a61b8c3178038803f006c551401da2c6000200dc011001200040cd83370e4247d403b821b26921fe43fd874310b61b1445f85ec802300048aa872112bd003e77c8000801b18946a74009a5260002002d4c50a2d000600980010012007c015800480030024000801f12ae48bc2dd81b080131ba43e680010022003c00481af0766055400680d91b760a92004c009001a01c400040118596003c00686e90022036402d401185960022007c00d0dd21c143e983970002007c007801107661a8401a85e30bc2288c020826305fe0bdc05888b923b90046006802f001a1ba438287d306a20e5c02089ff05e5003e4598000801b0004a28801e800b002410f4001800a000400e800f003e12e400d86e90e0a1ff40068223066a4b8c94f80570dd21c143e9910b28aa0042006c01f001a02ac00e8001003e027c1488229001e1ba439f887910aa1c143e9800d0036010401282e30261009613192ec803b0034007801b027e0584207940704c6161a00dc001001e022c00d83370179006e37496c30235003e10286e7000200c400d400d800248bc006803100590036000922f000a003436b80a91bb90036000800d0116003c00e82c900ed) (q (ReplayFast.packedGroup 5 0x19c00280011fd6004c0088029002e001400080230006014c02685b502ae009c018400380ce004c00380230d3e00a41db804d0c7a0dbc13c80c515823fac28b815700063e0c2a282e31efa012c3178625045a4e0c6bf804105d24b5c7bf4001802618f400c836f00fa47d40088007000a1a7c0148279002e013416580090dd20034028805b05c63e0c00080890a2e21944478f15007e185403580ab2776353c06e802f021639646cf83c52396380200cc013002e01340048029003204fc8fa800f00620b8c0b64019802e003c02f40178012005608f8010801b004c00d813f0dde09e4acc87cf0fa2219c418806b0d46191c32686d504be0b942a4400580220024002800f001900160078013000a00940048015008e04fc003803b04f220ec01986970c2a286c6a78e59065647d401a40158026001c01c80050c7a0054048800f151602bc03a8a97143647d47b2832b152500560078013000e47d419b801517260cac5f740158c7a0cdc01c827900fa0072002c00f00220024002800da062002419886e92902079c0428054800b004400486e9000a005494440058026004413c863d00fa47d401c800d009a00d4027802900ce18f403e91f5036a0b8c7b28f830a2e00147c0871b002e41547bd80611e29003613c83370039002600880130012001c01e8c270dce4e7c00c400980ca18f400680190bca00a4003801f0d460cdc3528aab0d2e5754928930f251e0c9c28b807b098e131410a8008803f006400683370d8a220442d85e90b7e01ba006c0290026001c8fa80bf00ce00f4010800d0656003c03e8019066e0b8c04f801f17ce461413c85171a764a22010c01323ea02fc613802905c5003600982cb007247d405f8019066e003c31e807d003a09e4014800c803b34dc94440198052004c0218019006e0134003803d00720cc48fa800f00fa02fc04682e31ec9006600991f5017e003c0338043009a00a403682e3008a01f40468f8300023d9404f8013000e0074192863d009a008434f91f5001e01f477d80bf011a0b8c7c185170046135c024808900b2380478a862721e606f46a7801880570074035871b0d4616fc76b40118026004200ec0690039009600d8a8e8033357473382971cb1000600080728017004c02640058b7600148ff81ed1b8d001682484f7251e0012004c009001636441778fc0801b0b8c5f3400b85ca0b9c6c640099b163ed41748fb8800747d4033802d001618ac001800b00ce00b400480190026003200cc1570e26073c17840098052000c033802d001601742078009017e004c03b800d1ca253dc00c8833170a1f4c901834d0129002e00480bf003a) (ReplayFast.packedGroup 2 0x2923ea0024000801500050006003803d002200040028057066e01ac351937128a60022002c00f000e01bc2df806b0d46001401e807d001200442f4885510b21f2c3a194250d8a0a4c14c8f8301ba3602002c007007a00040158c788007001c01e800100160b8c02b4001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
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
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R (R Z7810 u40 40) u52 52),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z4463,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5342 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u108 108),(R Z6967 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u76 Z178 76),Z3831,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z943,(R Z4913 u84 84),Z943,Z943⟩,⟨Z1860,Z5504,Z1860,Z1860⟩,⟨Z2748,Z7157,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),(R Z4131 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5066 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R Z7358 u28 28) u108 108),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4306 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1381,(R Z5200 u90 90),Z1381,Z1381⟩,⟨Z2306,(R Z6814 u108 108),Z2306,Z2306⟩,⟨Z3445,(R Z7614 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z780 u12 12),Z4507,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1736 u50 50),(R Z5371 u90 90),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u121 Z2550 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1023,(R Z4940 u90 90),Z1023,Z1023⟩,⟨Z1900,Z5546,Z1900,Z1900⟩,⟨(R u126 Z2818 126),Z7240,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4164 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R Z5089 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),Z5830,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7450 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z629,Z4332,Z629,Z629⟩,⟨Z1490,Z5235,Z1490,Z1490⟩,⟨(R Z2344 u125 125),(R Z6858 u40 40),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3498,(R Z7676 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z808,Z4571,Z808,Z808⟩,⟨(R u114 Z1758 114),Z5421,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2630,(R Z7063 u40 40),Z2630,Z2630⟩⟩,⟨⟨Z297,(R Z4058 u90 90),Z297,Z297⟩,⟨Z1070,Z4969,Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z5600,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7300,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z460,Z4215,Z460,Z460⟩,⟨(R Z1229 u84 84),(R Z5119 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z6509,Z2136,Z2136⟩,⟨Z3333,(R Z7517 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4371,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1559,Z5266,Z1559,Z1559⟩,⟨Z2403,Z6894,Z2403,Z2403⟩,⟨Z3531,(R Z7714 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,⟨Z859,Z4665,Z859,Z859⟩,⟨Z1814,Z5452,Z1814,Z1814⟩,⟨(R Z2660 u123 123),(R Z7118 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z322 71),Z4093,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5010,Z1105,Z1105⟩,⟨Z1974,Z5645,Z1974,Z1974⟩,⟨(R u121 Z2963 121),(R Z7328 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4262 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),(R Z5149 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2228 107),(R Z6759 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨Z699,Z4416,Z699,Z699⟩,⟨Z1649,(R Z5314 u90 90),Z1649,Z1649⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6927 u40 40),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3593,(R (R Z7760 u28 28) u40 40),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R (R Z7825 u40 40) u52 52),(R u1 Z9 1)⟩,⟨(R u71 Z742 71),Z4474,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5348 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z6978 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z194,Z3837,Z194,Z194⟩,⟨(R Z964 u84 84),(R Z4921 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1868 u108 108),Z5514,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2761,(R (R Z7165 u40 40) u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),(R Z4140 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z5748,Z2057,Z2057⟩,⟨(R u126 Z3202 126),(R Z7372 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4315,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5209,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6829 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,(R Z7633 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z790 76),Z4528,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u114 Z1741 114),(R Z5378 u90 90),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2596 114),(R Z7011 u40 40),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z272,Z3877,Z272,Z272⟩,⟨Z1041,(R Z4947 u90 90),Z1041,Z1041⟩,⟨Z1909,Z5567,Z1909,Z1909⟩,⟨(R u56 Z2829 56),(R (R Z7263 u52 52) u95 95),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4183 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1187,(R Z5094 u84 84),Z1187,Z1187⟩,⟨(R u57 Z2093 57),Z5864,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3303 126),(R Z7470 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z644,Z4342,Z644,Z644⟩,⟨(R Z1498 u125 125),Z5240,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2377 126),(R (R Z6876 u40 40) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z7691 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z819 1),Z4582,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1787 u43 43),Z5431,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2636 u52 52),(R Z7072 u28 28),(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4064,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1075,Z4979,Z1075,Z1075⟩,⟨Z1953,Z5609,Z1953,Z1953⟩,⟨(R u57 Z2935 57),(R Z7305 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4227,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5125 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),(R (R Z6549 u28 28) u40 40),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,(R (R Z7527 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z680,Z4382,Z680,Z680⟩,⟨(R Z1577 u63 63),Z5273,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6898,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3563,(R Z7732 u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z875,Z4695,Z875,Z875⟩,⟨Z1827,Z5465,Z1827,Z1827⟩,⟨(R Z2665 u123 123),(R (R Z7128 u28 28) u95 95),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),Z4104,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1113,Z5029,Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z5664,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7334 u95 95),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z531,(R Z4274 u90 90),Z531,Z531⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5165 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6769 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3412,(R (R Z7588 u28 28) u95 95),Z3412,Z3412⟩⟩,⟨⟨Z703,Z4429,Z703,Z703⟩,⟨(R Z1655 u95 95),(R Z5319 u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6933,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3606,(R (R Z7766 u28 28) u52 52),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R (R (R Z7844 u40 40) u52 52) u108 108),(R u1 Z15 1)⟩,⟨Z758,Z4485,Z758,Z758⟩,⟨Z1713,(R Z5355 u90 90),Z1713,Z1713⟩,⟨(R u57 Z2525 57),Z6984,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z4929,Z969,Z969⟩,⟨Z1874,Z5524,Z1874,Z1874⟩,⟨(R Z2769 u125 125),Z7176,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4144 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,Z5769,Z2069,Z2069⟩,⟨(R u126 Z3209 126),Z7399,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z603,Z4321,Z603,Z603⟩,⟨(R u76 Z1430 76),Z5214,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2323,(R Z6835 u108 108),Z2323,Z2323⟩,⟨Z3458,(R Z7641 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z796 76),Z4547,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1749,(R Z5395 u90 90),Z1749,Z1749⟩,⟨(R u114 Z2605 114),(R Z7048 u40 40),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z289,Z3914,Z289,Z289⟩,⟨Z1051,Z4954,Z1051,Z1051⟩,⟨Z1920,Z5582,Z1920,Z1920⟩,⟨Z2863,(R (R Z7285 u40 40) u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z430 65),Z4195,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1195 56),(R Z5103 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2115 121),(R Z6081 u40 40),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z7491 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z650,Z4351,Z650,Z650⟩,⟨(R u126 Z1536 126),Z5248,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2386 126),Z6886,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,(R Z7697 u95 95),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),Z4631,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z5436,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2642,Z7084,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z310 7),Z4072,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨Z1961,Z5615,Z1961,Z1961⟩,⟨(R u57 Z2940 57),(R Z7310 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4246,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),(R Z5131 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6715,Z2171,Z2171⟩,⟨Z3357,(R (R Z7557 u40 40) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z685,Z4392,Z685,Z685⟩,⟨Z1614,Z5288,Z1614,Z1614⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6918,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3569,(R (R Z7746 u28 28) u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z897 114),Z4716,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1845,Z5471,Z1845,Z1845⟩,⟨(R u114 Z2706 114),(R (R Z7135 u28 28) u52 52),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 Z331 71),Z4115,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,Z5040,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5680,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7339 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z574 76),(R Z4283 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1353,(R Z5176 u84 84),Z1353,Z1353⟩,⟨Z2253,(R Z6788 u40 40),Z2253,Z2253⟩,⟨Z3422,(R (R Z7592 u28 28) u40 40),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4439,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5325 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,(R Z6941 u40 40),Z2482,Z2482⟩,⟨Z3613,(R (R Z7782 u40 40) u95 95),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,Z4495,Z773,Z773⟩,⟨Z1725,(R Z5361 u90 90),Z1725,Z1725⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6993 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,Z4935,Z982,Z982⟩,⟨Z1888,Z5535,Z1888,Z1888⟩,⟨(R u126 Z2806 126),Z7203,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z386,(R Z4152 u84 84),Z386,Z386⟩,⟨(R u71 Z1161 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,Z5784,Z2078,Z2078⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z7446 u28 28),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z620,Z4326,Z620,Z620⟩,⟨Z1461,Z5223,Z1461,Z1461⟩,⟨Z2334,(R (R Z6843 u28 28) u40 40),Z2334,Z2334⟩,⟨Z3472,(R (R Z7648 u28 28) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,Z4560,Z800,Z800⟩,⟨(R u114 Z1754 114),(R Z5410 u90 90),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7056,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z293,(R Z4051 u84 84),Z293,Z293⟩,⟨Z1058,Z4962,Z1058,Z1058⟩,⟨Z1924,Z5591,Z1924,Z1924⟩,⟨(R u127 Z2868 127),Z7294,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z446,Z4204,Z446,Z446⟩,⟨(R u56 Z1201 56),(R Z5113 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6409 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,(R Z7503 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z654,Z4361,Z654,Z654⟩,⟨Z1554,Z5256,Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z6890,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z7708 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),Z5444,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2649,(R Z7103 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),Z4084,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4994,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1966,Z5630,Z1966,Z1966⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4255 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u57 Z1254 57),(R Z5138 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6737,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3375,(R Z7569 u95 95),Z3375,Z3375⟩⟩,⟨⟨Z692,Z4407,Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5296,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6922 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3575,(R (R Z7752 u28 28) u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3827,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z926,(R Z4907 u84 84),Z926,Z926⟩,⟨Z1851,Z5489,Z1851,Z1851⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7147 u40 40),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4126 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,(R Z5059 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2012 71),Z5689,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7353 u28 28) u95 95),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4296 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1364 u28 28),(R Z5195 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6804 u52 52),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3428,(R Z7596 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),Z4451,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),(R Z5333 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2495,(R Z6950 u95 95),Z2495,Z2495⟩,⟨Z3617,(R Z7798 u40 40),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R Z7811 u40 40),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4464,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z5344 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u108 108),(R Z6972 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u76 Z182 76),Z3832,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z954,(R Z4914 u84 84),Z954,Z954⟩,⟨Z1863,Z5509,Z1863,Z1863⟩,⟨Z2749,(R Z7158 u40 40),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z342 7),(R Z4132 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5068 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7360 u28 28) u52 52),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4307 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5201 u90 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2310,(R Z6816 u52 52),Z2310,Z2310⟩,⟨Z3446,(R (R Z7623 u40 40) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z783 u12 12),Z4514,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1737 u50 50),(R Z5374 u90 90),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u121 Z2551 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z268,Z3874,Z268,Z268⟩,⟨Z1024,(R Z4942 u90 90),Z1024,Z1024⟩,⟨Z1902,Z5549,Z1902,Z1902⟩,⟨Z2825,(R Z7244 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),(R Z4171 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1177 u95 95),(R Z5090 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7451 u28 28) u52 52),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z631,Z4338,Z631,Z631⟩,⟨(R (R Z1495 u95 95) u125 125),Z5236,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2345 u125 125),(R Z6864 u40 40),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3500,(R (R Z7680 u40 40) u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,Z4574,Z811,Z811⟩,⟨Z1760,Z5423,Z1760,Z1760⟩,⟨Z2632,(R Z7064 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z298,(R Z4059 u90 90),Z298,Z298⟩,⟨Z1072,Z4971,Z1072,Z1072⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5601,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z7301,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4216,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5120 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2140,(R Z6513 u40 40),Z2140,Z2140⟩,⟨Z3335,(R Z7520 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4372,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,Z5269,Z1564,Z1564⟩,⟨Z2405,Z6895,Z2405,Z2405⟩,⟨Z3534,(R (R Z7723 u40 40) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z4666,Z864,Z864⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨(R Z2661 u123 123),(R Z7119 u95 95),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),Z4095,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1106,Z5014,Z1106,Z1106⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7330 u52 52),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4263 u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1280 121),(R Z5150 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2230 107),Z6764,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3386,(R Z7583 u40 40),Z3386,Z3386⟩⟩,⟨⟨Z700,Z4422,Z700,Z700⟩,⟨Z1650,(R Z5315 u90 90),Z1650,Z1650⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6928 u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3594,(R (R (R Z7761 u28 28) u40 40) u52 52),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z7829 u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z4475,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5350 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),(R Z6980 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),Z4922,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1869 u108 108),Z5519,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2764,(R Z7166 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z364 71),(R Z4141 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R (R Z5074 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5761,Z2058,Z2058⟩,⟨(R u126 Z3203 126),Z7377,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4316,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5210,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6831,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,(R Z7634 u95 95),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z791 76),Z4535,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1743,(R Z5380 u90 90),Z1743,Z1743⟩,⟨(R u114 Z2598 114),(R Z7017 u40 40),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨Z1044,(R Z4948 u90 90),Z1044,Z1044⟩,⟨Z1911,Z5568,Z1911,Z1911⟩,⟨Z2838,(R Z7267 u40 40),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z422 65),(R Z4184 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1189 56),(R Z5095 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u57 Z2100 57),Z6029,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3306 126),(R Z7472 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z646,Z4343,Z646,Z646⟩,⟨(R (R Z1499 u95 95) u125 125),Z5242,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6883 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,(R (R Z7692 u28 28) u40 40),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z821 1),Z4583,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨(R Z2637 u52 52),(R Z7073 u95 95),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4066,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z4981,Z1076,Z1076⟩,⟨Z1954,Z5610,Z1954,Z1954⟩,⟨(R u57 Z2936 57),Z7307,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z473,Z4228,Z473,Z473⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5127 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),(R Z6653 u40 40),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R (R Z7529 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z681,Z4383,Z681,Z681⟩,⟨(R Z1578 u63 63),Z5275,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6899 u52 52),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3564,(R (R (R Z7737 u28 28) u95 95) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z881,Z4701,Z881,Z881⟩,⟨Z1833,Z5466,Z1833,Z1833⟩,⟨(R u114 Z2694 114),(R Z7131 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z328 71),Z4108,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z5031,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5665,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7336,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4275 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1312 u28 28),(R Z5167 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6774 u40 40),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z704,Z4430,Z704,Z704⟩,⟨(R Z1656 u95 95),(R Z5320 u90 90),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6934,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3609,(R (R Z7768 u28 28) u52 52),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R (R Z7845 u40 40) u108 108),(R u1 Z16 1)⟩,⟨Z761,Z4486,Z761,Z761⟩,⟨Z1714,(R Z5356 u90 90),Z1714,Z1714⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6988 u108 108),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z4930,Z971,Z971⟩,⟨Z1879,Z5525,Z1879,Z1879⟩,⟨(R Z2770 u125 125),(R Z7178 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4148 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5770,Z2071,Z2071⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7413 u28 28),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨Z606,Z4322,Z606,Z606⟩,⟨(R u76 Z1439 76),Z5215,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2325,(R Z6837 u52 52),Z2325,Z2325⟩,⟨Z3469,(R (R Z7643 u28 28) u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z797 76),Z4548,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u114 Z1750 114),(R Z5398 u90 90),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7051 u52 52),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z290,Z3918,Z290,Z290⟩,⟨Z1053,Z4956,Z1053,Z1053⟩,⟨Z1921,Z5587,Z1921,Z1921⟩,⟨Z2864,(R (R Z7288 u52 52) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z431 65),Z4196,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,(R Z5105 u84 84),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z6245,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z7499 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z651,Z4352,Z651,Z651⟩,⟨(R u126 Z1541 126),Z5250,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),Z6887,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R (R Z7701 u95 95) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),Z4636,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,Z5439,Z1792,Z1792⟩,⟨Z2643,(R Z7090 u40 40),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z4076,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,Z4987,Z1088,Z1088⟩,⟨Z1962,Z5625,Z1962,Z1962⟩,⟨(R u57 Z2941 57),Z7314,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4247,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1245 57),(R Z5133 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,Z6716,Z2180,Z2180⟩,⟨Z3359,(R Z7566 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z686,Z4396,Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z6919,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3570,(R Z7747 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u114 Z909 114),(R Z4904 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1847,Z5481,Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7140 u40 40) u95 95),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,Z5049,Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z5682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7345,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4284 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1358,(R Z5185 u84 84),Z1358,Z1358⟩,⟨Z2254,Z6794,Z2254,Z2254⟩,⟨Z3424,(R (R Z7593 u28 28) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4440,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5327 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R Z6944 u52 52),Z2488,Z2488⟩,⟨Z3614,(R (R (R Z7787 u40 40) u95 95) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z774,Z4500,Z774,Z774⟩,⟨Z1730,(R Z5363 u90 90),Z1730,Z1730⟩,⟨(R u121 Z2544 121),(R Z6994 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4937 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1893,Z5540,Z1893,Z1893⟩,⟨(R u126 Z2807 126),(R Z7217 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z387,(R Z4159 u84 84),Z387,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5084 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),Z5818,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R Z7447 u28 28),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z621,Z4328,Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z5227,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,(R (R Z6846 u28 28) u52 52),Z2336,Z2336⟩,⟨Z3489,(R (R Z7650 u28 28) u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z801 76),Z4562,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u114 Z1755 114),(R Z5413 u90 90),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7057,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z294,(R Z4052 u84 84),Z294,Z294⟩,⟨Z1060,Z4964,Z1060,Z1060⟩,⟨Z1931,Z5593,Z1931,Z1931⟩,⟨(R u127 Z2869 127),Z7295,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z450,Z4207,Z450,Z450⟩,⟨Z1203,(R Z5115 u84 84),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6429 u40 40),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,(R Z7510 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z657,Z4362,Z657,Z657⟩,⟨Z1555,Z5258,Z1555,Z1555⟩,⟨(R u126 Z2394 126),(R Z6891 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,Z7711,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),Z4654,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1802 107),Z5446,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2652,Z7107,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),Z4090,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4995,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,Z5633,Z1971,Z1971⟩,⟨(R (R u57 Z2948 57) u61 61),Z7324,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4256 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u121 Z1274 121),(R Z5140 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2187 u122 122),(R Z6743 u40 40),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3376,Z7572,Z3376,Z3376⟩⟩,⟨⟨Z693,Z4408,Z693,Z693⟩,⟨Z1643,Z5305,Z1643,Z1643⟩,⟨(R u107 Z2440 107),(R Z6923 u95 95),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3579,(R (R Z7754 u28 28) u40 40),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3828,Z164,Z164⟩,⟨Z935,(R Z4908 u84 84),Z935,Z935⟩,⟨Z1854,Z5490,Z1854,Z1854⟩,⟨(R (R Z2741 u54 54) u61 61),Z7151,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4127 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1126,(R Z5061 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2013 71),Z5691,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3115,(R Z7355 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z583 76),(R Z4299 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1365 u28 28),(R Z5196 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6806,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3430,(R (R Z7601 u95 95) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),Z4452,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5338 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,(R Z6957 u52 52),Z2500,Z2500⟩,⟨Z3618,(R Z7803 u40 40),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R Z7814 u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4472,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R Z5345 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u108 108),(R Z6973 u95 95),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u76 Z185 76),Z3833,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z958,(R Z4916 u84 84),Z958,Z958⟩,⟨(R Z1865 u108 108),Z5511,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2757,Z7162,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z361 71),(R Z4136 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5069 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5736,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7364 u95 95),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4308 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5204 u90 90),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2313,Z6818,Z2313,Z2313⟩,⟨Z3447,(R (R Z7628 u52 52) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z785 76),Z4522,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1738 u50 50),(R Z5375 u90 90),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u114 Z2589 114),(R Z7000 u28 28),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1030,(R Z4944 u90 90),Z1030,Z1030⟩,⟨Z1903,Z5559,Z1903,Z1903⟩,⟨(R u56 Z2826 56),(R Z7246 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4176 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5091 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7463 u40 40),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z632,Z4339,Z632,Z632⟩,⟨(R (R Z1496 u95 95) u125 125),Z5237,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2346 u125 125),(R (R Z6874 u40 40) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3501,(R (R Z7683 u52 52) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z4576,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z7069,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4060 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1073,Z4972,Z1073,Z1073⟩,⟨Z1951,Z5603,Z1951,Z1951⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z7302 u40 40),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4223,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5122 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2151,(R Z6517 u108 108),Z2151,Z2151⟩,⟨Z3339,(R (R Z7522 u28 28) u95 95),Z3339,Z3339⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4376,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1565,Z5270,Z1565,Z1565⟩,⟨(R Z2423 u43 43),(R Z6896 u40 40),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3547,(R (R Z7725 u40 40) u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,Z4667,Z866,Z866⟩,⟨Z1820,Z5457,Z1820,Z1820⟩,⟨(R Z2663 u123 123),(R Z7123 u40 40),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z325 71),Z4096,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z5016,Z1108,Z1108⟩,⟨Z1976,Z5656,Z1976,Z1976⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7332,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4264 u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1282 u90 90),(R Z5153 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2233 107),Z6766,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3388,(R Z7584 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z701,Z4427,Z701,Z701⟩,⟨Z1652,(R Z5316 u90 90),Z1652,Z1652⟩,⟨Z2454,(R Z6930 u52 52),Z2454,Z2454⟩,⟨Z3595,(R (R Z7762 u28 28) u40 40),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R Z7834 u40 40),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4483,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z5352 u90 90),Z1706,Z1706⟩,⟨(R u57 Z2522 57),(R Z6982 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),Z4924,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1870 u108 108),Z5521,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2766 u125 125),(R Z7169 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4142 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,Z5763,Z2061,Z2061⟩,⟨(R u126 Z3207 126),(R Z7383 u40 40),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4319,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u76 Z1426 76),Z5211,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6832,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3455,Z7636,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z794,Z4539,Z794,Z794⟩,⟨(R u114 Z1744 114),(R Z5390 u90 90),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2599 114),(R (R Z7027 u40 40) u108 108),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,⟨Z1046,(R Z4950 u90 90),Z1046,Z1046⟩,⟨Z1914,Z5570,Z1914,Z1914⟩,⟨(R Z2851 u63 63),(R Z7270 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4191 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1191 56),(R Z5097 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2102 57),Z6049,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,(R (R Z7481 u40 40) u52 52),Z3317,Z3317⟩⟩,⟨⟨Z647,Z4344,Z647,Z647⟩,⟨(R u126 Z1530 126),Z5243,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),Z6884,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3510,(R (R Z7693 u28 28) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z4584,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u43 43),Z5433,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2638 u52 52),(R Z7077 u40 40),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4068,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,Z4983,Z1077,Z1077⟩,⟨Z1955,Z5612,Z1955,Z1955⟩,⟨(R u57 Z2937 57),Z7308,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4235,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,(R Z5128 u84 84),Z1235,Z1235⟩,⟨(R Z2162 u46 46),(R (R Z6673 u40 40) u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,(R Z7541 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z683,Z4384,Z683,Z683⟩,⟨(R Z1579 u63 63),Z5285,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u107 Z2428 107),Z6900,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3566,(R (R (R Z7739 u28 28) u52 52) u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z885,Z4703,Z885,Z885⟩,⟨(R (R Z1839 u40 40) u52 52),Z5468,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u114 Z2695 114),(R (R Z7132 u28 28) u40 40),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 Z329 71),Z4113,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1115,Z5034,Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z5668,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7337,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4276 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5168 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6781,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z705,Z4431,Z705,Z705⟩,⟨Z1659,(R Z5322 u90 90),Z1659,Z1659⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6936 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3610,(R (R Z7771 u40 40) u95 95),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R (R Z7848 u40 40) u52 52),(R u1 Z17 1)⟩,⟨Z762,Z4487,Z762,Z762⟩,⟨Z1717,(R Z5358 u90 90),Z1717,Z1717⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6990 u52 52),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,Z4932,Z973,Z973⟩,⟨Z1883,Z5528,Z1883,Z1883⟩,⟨(R Z2771 u125 125),Z7182,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4150 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,Z5772,Z2074,Z2074⟩,⟨(R u127 Z3245 127),(R Z7419 u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z609,Z4323,Z609,Z609⟩,⟨(R (R Z1442 u84 84) u90 90),Z5218,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,(R Z6841 u28 28),Z2330,Z2330⟩,⟨Z3470,(R Z7646 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z798,Z4558,Z798,Z798⟩,⟨(R u114 Z1752 114),(R Z5399 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7053,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z291,Z3934,Z291,Z291⟩,⟨Z1054,Z4958,Z1054,Z1054⟩,⟨Z1922,Z5588,Z1922,Z1922⟩,⟨(R u127 Z2865 127),(R Z7292 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z436,Z4201,Z436,Z436⟩,⟨(R u56 Z1197 56),(R Z5107 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2119 121),Z6269,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z7501,Z3322,Z3322⟩⟩,⟨⟨Z652,Z4355,Z652,Z652⟩,⟨(R u126 Z1542 126),Z5251,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2390 126),Z6888,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7705,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),Z4641,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1793 107),Z5441,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2645,(R Z7097 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),Z4082,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),Z4989,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,Z5627,Z1963,Z1963⟩,⟨(R u57 Z2945 57),(R Z7316 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,Z4248,Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5134 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6719,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3372,Z7567,Z3372,Z3372⟩⟩,⟨⟨Z687,Z4403,Z687,Z687⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5293,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),Z6920,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3572,(R (R Z7749 u28 28) u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z160,Z3824,Z160,Z160⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,Z5483,Z1848,Z1848⟩,⟨Z2719,(R (R Z7141 u95 95) u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),(R Z4123 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1123,Z5052,Z1123,Z1123⟩,⟨(R u71 Z2007 71),Z5683,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7347,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4288 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1360,(R Z5188 u84 84),Z1360,Z1360⟩,⟨Z2256,(R Z6796 u28 28),Z2256,Z2256⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),Z4443,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),(R Z5328 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2489,Z6947,Z2489,Z2489⟩,⟨Z3615,(R (R (R Z7789 u40 40) u52 52) u95 95),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,Z4505,Z778,Z778⟩,⟨Z1734,(R Z5365 u90 90),Z1734,Z1734⟩,⟨(R u121 Z2547 121),(R Z6995 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4938 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1894,Z5543,Z1894,Z1894⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7228 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4160 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z5819,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R (R Z7448 u28 28) u40 40),(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨Z625,Z4330,Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),Z5228,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,(R Z6847 u28 28),Z2339,Z2339⟩,⟨Z3491,(R Z7654 u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z803 76),Z4564,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1756,Z5418,Z1756,Z1756⟩,⟨Z2613,(R Z7058 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z295,Z4055,Z295,Z295⟩,⟨Z1064,Z4966,Z1064,Z1064⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5594,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2874 u120 120),(R Z7297 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z457,Z4208,Z457,Z457⟩,⟨Z1210,(R Z5116 u84 84),Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z6449,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z7512 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z663,Z4363,Z663,Z663⟩,⟨Z1556,Z5261,Z1556,Z1556⟩,⟨Z2396,(R Z6892 u95 95),Z2396,Z2396⟩,⟨Z3528,Z7712,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z4655,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5447,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2655,(R Z7109 u95 95),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4997,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1972,Z5634,Z1972,Z1972⟩,⟨(R u121 Z2961 121),Z7326,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4258 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1276 121),(R Z5141 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6744 u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z695,Z4414,Z695,Z695⟩,⟨Z1644,Z5308,Z1644,Z1644⟩,⟨(R u127 Z2441 127),Z6925,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3589,(R (R Z7757 u28 28) u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3829,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z938,(R Z4909 u84 84),Z938,Z938⟩,⟨Z1856,Z5492,Z1856,Z1856⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7153 u40 40),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4128 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,(R Z5063 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z5703,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z7356 u28 28),(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4300 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1369,(R Z5197 u90 90),Z1369,Z1369⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6808 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3441,(R Z7607 u40 40),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),Z4455,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5340 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),(R Z6961 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3619,(R (R Z7808 u40 40) u108 108),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R (R Z7823 u40 40) u108 108),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4473,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5347 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6976,Z2507,Z2507⟩⟩,⟨⟨(R Z190 u84 84),Z3835,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z961,(R Z4919 u84 84),Z961,Z961⟩,⟨(R Z1866 u108 108),Z5513,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2758,(R (R Z7163 u40 40) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),(R Z4139 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R Z5071 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R (R Z7366 u95 95) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4314,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1391 u123 123),(R Z5206 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6820 u95 95),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,(R Z7632 u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4523,Z788,Z788⟩,⟨Z1740,(R Z5377 u90 90),Z1740,Z1740⟩,⟨(R u114 Z2590 114),(R (R Z7005 u95 95) u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z1032,(R Z4945 u90 90),Z1032,Z1032⟩,⟨Z1905,Z5564,Z1905,Z1905⟩,⟨(R u56 Z2828 56),(R (R Z7255 u28 28) u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4182 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R Z5092 u84 84),Z1184,Z1184⟩,⟨(R u57 Z2091 57),Z5848,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3302 126),Z7467,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,Z4340,Z635,Z635⟩,⟨(R (R Z1497 u95 95) u125 125),Z5239,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2347 u125 125),(R Z6875 u40 40),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R Z7690 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),Z4581,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,Z5429,Z1771,Z1771⟩,⟨(R Z2635 u52 52),Z7070,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4062,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,Z4977,Z1074,Z1074⟩,⟨Z1952,Z5606,Z1952,Z1952⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z7303 u108 108),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4224,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1232 u120 120),(R Z5123 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2157 u46 46),(R Z6525 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,(R (R Z7526 u28 28) u40 40),Z3341,Z3341⟩⟩,⟨⟨Z679,Z4378,Z679,Z679⟩,⟨Z1574,Z5272,Z1574,Z1574⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6897 u108 108),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3550,(R Z7726 u40 40),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,Z4668,Z869,Z869⟩,⟨Z1822,Z5462,Z1822,Z1822⟩,⟨(R Z2664 u123 123),(R Z7124 u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),Z4103,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4272 u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5155 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6767,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3390,(R Z7586 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z702,Z4428,Z702,Z702⟩,⟨(R Z1654 u95 95),(R Z5317 u90 90),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2461,Z6932,Z2461,Z2461⟩,⟨Z3596,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R (R Z7835 u40 40) u52 52),(R u1 Z14 1)⟩,⟨(R Z754 u95 95),Z4484,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1712,(R Z5353 u90 90),Z1712,Z1712⟩,⟨(R u57 Z2524 57),(R Z6983 u95 95),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),Z4927,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5522,Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z7174,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4143 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,Z5766,Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R (R Z7388 u40 40) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,Z4320,Z599,Z599⟩,⟨Z1427,Z5212,Z1427,Z1427⟩,⟨(R Z2321 u61 61),(R Z6834 u40 40),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3456,Z7637,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z4540,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u114 Z1746 114),(R Z5392 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2602 114),Z7042,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1049,Z4953,Z1049,Z1049⟩,⟨Z1919,Z5579,Z1919,Z1919⟩,⟨(R u127 Z2862 127),(R (R Z7283 u40 40) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4192 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1193,(R Z5100 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6057,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,Z7489,Z3318,Z3318⟩⟩,⟨⟨Z649,Z4350,Z649,Z649⟩,⟨(R u126 Z1535 126),Z5245,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),Z6885,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,(R (R Z7695 u28 28) u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z4624,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),Z5435,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2640,Z7083,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z309 7),Z4071,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,Z4984,Z1079,Z1079⟩,⟨Z1957,Z5613,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7309,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4240,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R Z5130 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2167,Z6713,Z2167,Z2167⟩,⟨Z3355,(R Z7547 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z684,Z4391,Z684,Z684⟩,⟨Z1606,Z5287,Z1606,Z1606⟩,⟨(R u127 Z2430 127),Z6917,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3568,(R (R Z7743 u28 28) u40 40),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u50 50),Z4704,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5469,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2700,(R (R Z7133 u28 28) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z330 71),Z4114,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,Z5037,Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z5670,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7338 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4282 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1341,(R Z5170 u84 84),Z1341,Z1341⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6783 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3417,(R Z7591 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),Z4432,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5323 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6937 u95 95),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3611,(R (R Z7778 u95 95) u108 108),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z768,Z4494,Z768,Z768⟩,⟨Z1723,(R Z5359 u90 90),Z1723,Z1723⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z6992 u28 28) u95 95),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,Z4933,Z976,Z976⟩,⟨Z1885,Z5530,Z1885,Z1885⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7200 u52 52),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4151 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u120 120),Z5781,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z7444 u28 28) u95 95),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z618,Z4324,Z618,Z618⟩,⟨Z1447,Z5220,Z1447,Z1447⟩,⟨Z2332,(R Z6842 u28 28),Z2332,Z2332⟩,⟨Z3471,(R (R Z7647 u28 28) u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3727,Z35,Z35⟩,⟨Z799,Z4559,Z799,Z799⟩,⟨Z1753,(R Z5401 u90 90),Z1753,Z1753⟩,⟨(R (R u114 Z2610 114) u122 122),Z7055,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z292,(R Z4050 u84 84),Z292,Z292⟩,⟨Z1056,Z4959,Z1056,Z1056⟩,⟨Z1923,Z5590,Z1923,Z1923⟩,⟨(R u127 Z2866 127),Z7293,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z440,Z4203,Z440,Z440⟩,⟨(R u56 Z1200 56),(R Z5108 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6405,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3323,(R Z7502 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z653,Z4356,Z653,Z653⟩,⟨(R u126 Z1546 126),Z5254,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2391 126),Z6889,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R Z7707 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z4643,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1796 107),Z5443,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2646,(R Z7102 u40 40),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z4083,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4992,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1965,Z5628,Z1965,Z1965⟩,⟨(R u57 Z2946 57),Z7320,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4254 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1253 57),(R Z5136 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6732,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3373,(R Z7568 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z689,Z4404,Z689,Z689⟩,⟨(R (R Z1630 u30 30) u64 64),Z5294,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2437 127),Z6921,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3574,(R (R Z7750 u28 28) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3826,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z917,(R Z4906 u84 84),Z917,Z917⟩,⟨Z1850,Z5486,Z1850,Z1850⟩,⟨Z2735,(R Z7144 u95 95),Z2735,Z2735⟩⟩,⟨⟨Z334,(R Z4124 u84 84),Z334,Z334⟩,⟨Z1124,(R Z5058 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2010 71),Z5685,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7349 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4295 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1363 u28 28),(R Z5193 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R Z6801 u40 40),Z2259,Z2259⟩,⟨Z3427,(R (R Z7595 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),Z4444,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R Z5330 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2490,(R Z6949 u28 28),Z2490,Z2490⟩,⟨Z3616,(R (R Z7796 u52 52) u95 95),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z779 u12 12),Z4506,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1735 u50 50),(R Z5366 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2548 121),(R (R Z6996 u28 28) u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4939 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1895,Z5544,Z1895,Z1895⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7232,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4162 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5088 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u120 120),Z5821,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R (R Z7449 u28 28) u108 108),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z628,Z4331,Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),Z5233,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),(R (R Z6852 u95 95) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3495,(R Z7673 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,Z4570,Z804,Z804⟩,⟨(R u114 Z1757 114),Z5419,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2626,(R Z7059 u95 95),Z2626,Z2626⟩⟩,⟨⟨Z296,Z4056,Z296,Z296⟩,⟨Z1067,Z4967,Z1067,Z1067⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5596,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z7298 u95 95),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z459,Z4213,Z459,Z459⟩,⟨Z1222,(R Z5117 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z6473 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3331,(R Z7513 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4364,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1558,Z5263,Z1558,Z1558⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,⟨Z3530,(R Z7713 u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),Z4660,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),Z5450,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,(R Z7114 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z4092,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨Z1973,Z5636,Z1973,Z1973⟩,⟨(R u121 Z2962 121),(R Z7327 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4260 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5146 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2226 107),Z6752,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,Z7580,Z3384,Z3384⟩⟩,⟨⟨Z696,Z4415,Z696,Z696⟩,⟨Z1646,(R Z5313 u90 90),Z1646,Z1646⟩,⟨(R u127 Z2443 127),Z6926,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3591,(R (R (R Z7759 u28 28) u40 40) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3830,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z940,(R Z4911 u84 84),Z940,Z940⟩,⟨Z1857,Z5501,Z1857,Z1857⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7154 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4130 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,(R Z5065 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z5710,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R Z7357 u28 28) u40 40),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4305 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1375,(R Z5198 u90 90),Z1375,Z1375⟩,⟨Z2295,(R Z6813 u40 40),Z2295,Z2295⟩,⟨Z3443,(R Z7613 u40 40),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4456,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5341 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u108 108),Z6965,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3620,(R Z7809 u40 40),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
