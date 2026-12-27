import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s38563 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 981870486713761803) (lf 7010528450110397169700) (lf 286725)) (node (lf 11476967587) (lf 123152416636968) (lf 11476967587) (lf 11476967587)) (node (lf 1477229061658411016) (lf 8486484164185122619456) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 15906480301) (lf 747678904554258440) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098442) (lf 116557561364538) (lf 111063023042630) (lf 81000834017453136398098442)) (node (lf 3288703013) (lf 8412679162496524402732) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 9371972930014716657754) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 12348686344) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 1026906483658752028) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 1080980466318344244) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 1130525562193559572) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 828744804740546580) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 1144008871808172072) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 8855446061760190873654) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315920) (lf 1130534359494672422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162463) (lf 6494001593950499291158) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597575) (lf 94561490010123) (lf 90165322760228) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 954857684640104492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981897982156300426) (lf 8043735291414593568844) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203907735727) (lf 82468069883912) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 253959) (lf 1008911878707740736) (lf 1071964470836248644) (lf 253959)) (node (lf 1062944631225090188) (lf 9372026947921477763116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 1144040757645885542) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563640414) (lf 122052099489800) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 1008892084880883740) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1035951066443415604) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 1130534358420930582) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 7231844334202947633172) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 918834384642424872) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272032) (lf 1144019866924613690) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504023779) (lf 1130525564072607792) (lf 15504023779) (lf 15504023779)) (node (lf 3539301) (lf 101165136740374) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 3892740107) (lf 882796791798988838) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 864785690750566444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990904631520952460) (lf 8855473095452583051340) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194289) (lf 999887084514967560) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695903) (lf 1144034161180262490) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 119852807700532) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 16844980232) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 5972877333) (lf 9371900838335818137628) (lf 5972877333) (lf 5972877333)) (node (lf 12953526455) (lf 963870381587251254) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451359) (lf 1130494776672829472) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309887) (lf 7969759133148945661972) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 131948912001064) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1035945568885194810) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676901) (lf 1130522266879852612) (lf 15906676901) (lf 15906676901)) (node (lf 3408241) (lf 828750302701420570) (lf 3408241) (lf 3408241)))) (node (node (node (lf 139273) (lf 9060565044) (lf 909828291610361904) (lf 139273)) (node (lf 1333091880732491784) (lf 9371810775139363586092) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 8265123247394833252438) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 91264834125832) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1144000075715117084) (lf 11879587985) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 1144019866924613684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 1130514566540247052) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 7969714092754625363980) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 9371981903129110954012) (lf 50031738740763) (lf 50031738740763)) (node (lf 368669) (lf 8265060179407863906358) (lf 368669) (lf 368669)) (node (lf 122610245099679) (lf 1130507971080994852) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490125) (lf 7969903248337021779988) (lf 3490125) (lf 3490125))) (node (node (lf 106113677893777) (lf 112157300195368) (lf 106113677893777) (lf 106113677893777)) (node (lf 6912860231) (lf 1080990361923141690) (lf 6912860231) (lf 6912860231)) (node (lf 1108016365720846502) (lf 1130534363252768862) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408255) (lf 855785095008075808) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286731) (lf 94567328481320) (lf 7010555471708161441828) (lf 286731)) (node (lf 12013854883) (lf 1080989262411497512) (lf 12013854883) (lf 12013854883)) (node (lf 58829040083011) (lf 8412724209487914467392) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826572574827) (lf 882786895388639240) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552868493) (lf 119856096297018) (lf 130854232637510) (lf 112711552868493)) (node (lf 97318390292645) (lf 8412697176895033917484) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 1080983764853407834) (lf 14430134467) (lf 14430134467)) (node (lf 2023641) (lf 882809985133166600) (lf 2023641) (lf 2023641))) (node (node (lf 5704491029) (lf 1144000075715215388) (lf 5704491029) (lf 5704491029)) (node (lf 12282388627) (lf 1026938369496236084) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 1130493676490096662) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 7969669061156398088212) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 112155286732840) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287656606) (lf 9371981917422762115126) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025212065) (lf 1130511270018580522) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342687) (lf 8191102048734865047574) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 94567328596012) (lf 8781623046772594769956) (lf 1335443)) (node (lf 94569074278532) (lf 1026915279751774252) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 8043744298613848326220) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788341934) (lf 720660604922314760) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1187979) (lf 1026932871938015243) (lf 122052099571782) (lf 1187979)) (node (lf 3288719399) (lf 954863182198259764) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 137998775795720) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773386943) (lf 118753162035208) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5838725143) (lf 8043645193033766928412) (lf 5838725143) (lf 5838725143)) (node (lf 105015642841255) (lf 125351439925300) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804045) (lf 1130496975293464602) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 6125057704176870785044) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 1026920777309929512) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1026932871938015290) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 138002266783818) (lf 15504007331) (lf 15504007331)) (node (lf 3457383) (lf 7969849206241004863510) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 112159514787892) (lf 972868784883367974) (lf 11074183301)) (node (lf 819750800901554310) (lf 1008900880973905964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097415308) (lf 8265105231896812109908) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811091) (lf 101166075904008) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1080989262411497483) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 7114014772) (lf 12819226791) (lf 12819226791)) (node (lf 122610110882003) (lf 1130484879725854732) (lf 122610110882003) (lf 122610110882003)) (node (lf 3547567) (lf 6125012663782550487052) (lf 3547567) (lf 3547567))) (node (node (lf 2214764553) (lf 8855401011470265925660) (lf 2214764553) (lf 2214764553)) (node (lf 3959775259) (lf 100062672142390) (lf 3959775259) (lf 3959775259)) (node (lf 105785658223678075989245982) (lf 1130507970812559392) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293511) (lf 855785094202769428) (lf 3293511) (lf 3293511))) (node (node (lf 8191210140627843104918) (lf 981890277923356712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1026940568519524410) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 16844980294) (lf 1892455) (lf 1892455)) (node (lf 3506545) (lf 7969714100451206758426) (lf 3506545) (lf 3506545)))) (node (node (node (lf 106507) (lf 131950724382772) (lf 972874282441424944) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8265060173910305767468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 8855419057754612645974) (lf 6510223437) (lf 6510223437)) (node (lf 8523800679) (lf 792726996127137800) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1008918473160097844) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288983) (lf 1130485979774369812) (lf 6510288983) (lf 6510288983)) (node (lf 3490073) (lf 7453250294686092181516) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897477251082) (lf 819749693805658152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 9371864823832450269238) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699579551) (lf 137999715794980) (lf 140202699579551) (lf 140202699579551)) (node (lf 3424597) (lf 8781623037976501747732) (lf 3424597) (lf 3424597))) (node (node (lf 864779649745649808) (lf 1026937269984591912) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5973270597) (lf 1144046255204073530) (lf 5973270597) (lf 5973270597)) (node (lf 1974501) (lf 720652908340805640) (lf 1974501) (lf 1974501)) (node (lf 3539327) (lf 101165807829024) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607272) (lf 855785095276511268) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1144040757645852712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1026926275271098432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 999880487445102600) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552966797) (lf 126450682773515) (lf 130854232637520) (lf 112711552966797)) (node (lf 130303739125901) (lf 8855446056262632734764) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043744303020015894674) (lf 9371972933313251541088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089211) (lf 999903577189629960) (lf 2089211) (lf 2089211))) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1144031961552699444) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 138001058545686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408169) (lf 828747003763834900) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682645) (lf 123151745187880) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592305) (lf 954868679756480570) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764448) (lf 1130525563669954602) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473761) (lf 828759098526138390) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1089541) (lf 981879282806915079) (lf 792724798580326438) (lf 1089541)) (node (lf 1026915284114751620) (lf 1144008871808237612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 8265123241897275113548) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144045712428351662) (lf 738678302235164680) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695889) (lf 981902375571374166) (lf 999917870841004112) (lf 1695889)) (node (lf 4228243499) (lf 1026920777309929524) (lf 4228243499) (lf 4228243499)) (node (lf 990910679573217428) (lf 137999849668616) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1148555359906676926) (lf 1071975465952673800) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 118209782210711) (lf 8043699236229295472668) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 1080990361923141684) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1130511268944838682) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7969732111551181389844) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 105557411708968) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1144026463994478650) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1130511271360757822) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441003) (lf 972859988790263830) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1105927) (lf 117653515960331) (lf 828759099868315690) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1144008871808286764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 8855419056655101018196) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 909817289648668680) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 85765396955164) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 954868679756480564) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 1130493675819008012) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293453) (lf 693631313797922828) (lf 3293453) (lf 3293453))) (node (node (lf 1261056276323024916) (lf 981870487788011548) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 483381) (lf 7896071254737473241142) (lf 483381) (lf 483381)) (node (lf 123710025195679) (lf 137999447359520) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457353) (lf 999900282278887444) (lf 3457353) (lf 3457353))) (node (node (lf 53330676293661) (lf 105560230330408) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 1144034160575987770) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219110) (lf 138002265931850) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506547) (lf 101165405175834) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1155211) (lf 864791188308672523) (lf 8781623053369664536624) (lf 1155211)) (node (lf 95669055742090) (lf 8265096202707324796972) (lf 95669055742090) (lf 95669055742090)) (node (lf 7584096337) (lf 8855446079352376918102) (lf 7584096337) (lf 7584096337)) (node (lf 7986798647) (lf 101166881308680) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 819740897712701468) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 1080976068271767604) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288981) (lf 1130494775867523092) (lf 6510288981) (lf 6510288981)) (node (lf 3244315) (lf 101164465569804) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 954857684640038952) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 8265105215404137693238) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 1130500274633703462) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359063) (lf 828750302432985110) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453079184) (lf 1080981565829988392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5973270537) (lf 8855355995265201438784) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098538) (lf 101164465094664) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 774704907143184412) (lf 7969903254934091546656) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1335429) (lf 119856096297000) (lf 101166076264484) (lf 1335429)) (node (lf 55528357437477) (lf 819749693805723692) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 9371981922920320254016) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 792716001010696200) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046286980976582794) (lf 7114014731) (lf 972881979022819390) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 8855473077860397006892) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544182333624451366932) (lf 1080987063388291168) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941725) (lf 1071964470836232200) (lf 1941725) (lf 1941725))) (node (node (lf 116558702747794) (lf 864776894657544220) (lf 116558702747794) (lf 116558702747794)) (node (lf 11437512780695877238806) (lf 119853881704500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 1130514567211335702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 7969687075554907602964) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084556) (lf 131948911951912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389089) (lf 1026926274868150330) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 1130511270421233712) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 855785094336987158) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 1080958476085461003) (lf 101166210400294) (lf 1409392645)) (node (lf 30239724216359) (lf 7896026213243641315372) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713584) (lf 882793492458504200) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302663) (lf 1035945568885194763) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 105557411708980) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 138001460477960) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 666609715362562060) (lf 3227907) (lf 3227907))) (node (node (lf 963870386419851398) (lf 8412670146501176623132) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 1144046255204073524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 1130522264061280282) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522871) (lf 747678906701889556) (lf 3522871) (lf 3522871))) (node (node (lf 12819112095) (lf 119852807700520) (lf 12819112095) (lf 12819112095)) (node (lf 5704884293) (lf 1080980466318344250) (lf 5704884293) (lf 5704884293)) (node (lf 15369789637) (lf 1130525565012131902) (lf 15369789637) (lf 15369789637)) (node (lf 3211631) (lf 8191327228716233981974) (lf 3211631) (lf 3211631)))) (node (node (node (lf 581639) (lf 125351036878859) (lf 101166478917674) (lf 581639)) (node (lf 26940786647049) (lf 8265006130714777223212) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 9371981933915436531796) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 101166210138120) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 954848888546983964) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 1026926274868150324) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 138001058463756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 828750301761896460) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 8855464061865049227292) (lf 1269787) (lf 1269787)) (node (lf 532525) (lf 864791191127326774) (lf 532525) (lf 532525)) (node (lf 140202833862863) (lf 1130494776941264932) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260747) (lf 7969876226739257507860) (lf 3260747) (lf 3260747))) (node (node (lf 87046201075363972919820304) (lf 981896874993221672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839556) (lf 1080987063388209210) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007335) (lf 138003608223824) (lf 15504007335) (lf 15504007335)) (node (lf 3219847) (lf 828752502127362080) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155085) (lf 1080963975187660854) (lf 1071961177267748926) (lf 1155085)) (node (lf 26941055131685) (lf 8855392013067104190508) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 9372026971011221946454) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 104465953177608) (lf 2023639) (lf 2023639))) (node (node (lf 10403111059) (lf 954848888547082268) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880044) (lf 1008922871206674484) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564384981) (lf 1130507970007253012) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 5903633724897170210836) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 1026915279751708712) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691372703) (lf 8486484158687564480566) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 137999849930790) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359067) (lf 6272631657866327261206) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 119853881704488) (lf 2885984291) (lf 2885984291)) (node (lf 5973352457) (lf 8043744292016778559552) (lf 5973352457) (lf 5973352457)) (node (lf 16175177933) (lf 675621309442588680) (lf 16175177933) (lf 16175177933)) (node (lf 85771235573788) (lf 7010510435711887654948) (lf 85771235573788) (lf 85771235573788)))))) (node (node (node (node (node (lf 548869) (lf 85769020735495) (lf 7969759141945038684196) (lf 548869)) (node (lf 12013838499) (lf 1080987063388209192) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 981890278997311552) (lf 1663051) (lf 1663051)) (node (lf 1080994217999302828) (lf 792714901499052040) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 86321394720901) (lf 117653516009483) (lf 12348686406) (lf 86321394720901)) (node (lf 26941055082509) (lf 8486466138791496826924) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1035947768177016922) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 118759604551688) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1035913683047710748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1144030862041055284) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1130534358286712852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260709) (lf 7010438369321756573716) (lf 3260709) (lf 3260709))) (node (node (lf 2214830107) (lf 100059182432296) (lf 2214830107) (lf 2214830107)) (node (lf 140200551833759) (lf 9371954895824997842998) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457315872) (lf 1130500274902138922) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211615) (lf 828753600967917590) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204363) (lf 94567328546860) (lf 972867685371658276) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 963864884029063212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981896882577490058) (lf 8265096220299510841420) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203773452495) (lf 82468740972552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 385055) (lf 1035933476472012864) (lf 972885277557784644) (lf 385055)) (node (lf 1062946280693858444) (lf 100059450884148) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785989) (lf 9372026979807314968678) (lf 121510330785989) (lf 121510330785989)) (node (lf 1720444884563640382) (lf 130849266253832) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3691175955) (lf 85769020981276) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091735) (lf 123152416636980) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 1130491477735243802) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 720657308937617428) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 963870381587218472) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 954875276826345530) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789635) (lf 1130534360165761072) (lf 15369789635) (lf 15369789635)) (node (lf 3359079) (lf 972878684648833046) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 9328607284) (lf 7969876236634862157862) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 918828887084318764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 9371981929517390020684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177905) (lf 747687700647411720) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695919) (lf 1144034161448697946) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 123151745237044) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 138003205521416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 6493929530858903093260) (lf 3449251) (lf 3449251))) (node (node (lf 2214780937) (lf 8043744272225569259548) (lf 2214780937) (lf 2214780937)) (node (lf 12886417590) (lf 981884780365168694) (lf 12886417590) (lf 12886417590)) (node (lf 69825364418639) (lf 1130496975696117792) (lf 69825364418639) (lf 69825364418639)) (node (lf 3350935) (lf 828759098391920660) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 139646432919592) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 117654858416186) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 1130525565414785092) (lf 15369543845) (lf 15369543845)) (node (lf 3441009) (lf 7231844337501482516506) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2751602697) (lf 7113965579) (lf 101166881570864) (lf 2751602697)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8412697199984778100822) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 972868784883023880) (lf 1728691) (lf 1728691))) (node (node (lf 96767761850508) (lf 774704901304713244) (lf 96767761850508) (lf 96767761850508)) (node (lf 91882494582086001678942224) (lf 954875276826345524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 137998105182220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 828752500785184780) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 1144000075715657756) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 8486421108292781178934) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 1130511269615927332) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178833) (lf 972858889278717972) (lf 3178833) (lf 3178833))) (node (node (lf 123705863938193) (lf 1080976068271767592) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912925767) (lf 1144040757645852730) (lf 6912925767) (lf 6912925767)) (node (lf 16175128805) (lf 666609712007053320) (lf 16175128805) (lf 16175128805)) (node (lf 3441023) (lf 882806692772347936) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 3489988619) (lf 792723699068698660) (lf 286739)) (node (lf 15235080355) (lf 1144039658134208552) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 8855446067257749012544) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 81368558239752) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293049477) (lf 123154631229498) (lf 111063023091786) (lf 95118293049477)) (node (lf 97318390292621) (lf 981879283881033772) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1144034160576118874) (lf 14430134419) (lf 14430134419)) (node (lf 2023609) (lf 104458302767112) (lf 2023609) (lf 2023609))) (node (node (lf 3556941829) (lf 819740897981153308) (lf 3556941829) (lf 3556941829)) (node (lf 100067571941522) (lf 1035945568885194804) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610379350171) (lf 1130494776001740822) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 8781325800401094754324) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397517) (lf 116553870114856) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287591070) (lf 1144014369366818870) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025179297) (lf 138000118366250) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375457) (lf 8781397859094644441110) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 864785695783780396) (lf 828755801064947750) (lf 1597587)) (node (lf 125355869642914) (lf 1035922479140732972) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 8265105227498765598796) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 101165404733448) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 112157300195339) (lf 130849266335814) (lf 1187975)) (node (lf 4228259887) (lf 963870381587218484) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 137999044263944) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443678942) (lf 122052099571720) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5838921751) (lf 8412580074508629049372) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841239) (lf 1080989262411497524) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 1130500273828397082) (lf 14832803997) (lf 14832803997)) (node (lf 3326257) (lf 6272631656766815633428) (lf 3326257) (lf 3326257))) (node (node (lf 4228112411) (lf 1035927976698888232) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1035940071326974010) (lf 5033746499) (lf 5033746499)) (node (lf 1035953273856082082) (lf 16845832272) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506535) (lf 882787995705966614) (lf 3506535) (lf 3506535)))) (node (node (node (lf 13221666949) (lf 116553870114827) (lf 1071947978161913894) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1026915279751823404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 8486466160781729382484) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 855774093314916360) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1080990363466727526) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 131948912001076) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 1130485979237498892) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 828747003226963980) (lf 3178765) (lf 3178765))) (node (node (lf 5972959253) (lf 8265123215508996046876) (lf 5972959253) (lf 5972959253)) (node (lf 34638576050203) (lf 1080963973643714614) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 1130511269347491872) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342663) (lf 882806691967041556) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 1008911876090232872) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1035947767908483130) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 138003205521478) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539313) (lf 6272631660065350516762) (lf 3539313) (lf 3539313)))) (node (node (node (lf 221195) (lf 139646432870411) (lf 999895880608301104) (lf 221195)) (node (lf 90068884532267570048622602) (lf 8855355984270085161004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965261) (lf 9371927891819419615318) (lf 7583965261) (lf 7583965261)) (node (lf 8523800663) (lf 93463857414152) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 7895981168451274506268) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 1026932871938015284) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 1130488178797658132) (lf 6510288983) (lf 6510288983)) (node (lf 3522841) (lf 7969759128750899150860) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897410068490) (lf 94561892663336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 8043735279319965663286) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161194702) (lf 1130525563267301412) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3473749) (lf 828747003898052630) (lf 3473749) (lf 3473749))) (node (node (lf 1008894837821505680) (lf 981902372551442472) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294601) (lf 7822338327135587500096) (lf 4765294601) (lf 4765294601)) (node (lf 16108011748) (lf 738667307118723080) (lf 16108011748) (lf 16108011748)) (node (lf 9328607239) (lf 7969876233336327274528) (lf 9328607239) (lf 9328607239))))) (node (node (node (node (lf 1106053) (lf 105562176487464) (lf 882806693040783396) (lf 1106053)) (node (lf 1351717) (lf 131948912394280) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 8855464081656258527296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 720658405899026440) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 126453166161978) (lf 999917876880851032) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 8855464070661142249516) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1035951066711900256) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 107756837699592) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 7896026204447548293148) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 1008926169741606964) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 1130507970141470742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424553) (lf 7231817312605183361044) (lf 3424553) (lf 3424553))) (node (node (lf 121506840682637) (lf 125351036878888) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592289) (lf 963875879145439290) (lf 4362592289) (lf 4362592289)) (node (lf 123709958095008) (lf 1130534359763107882) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490145) (lf 792716002487304214) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 7969786164642314584102) (lf 872488965)) (node (lf 125355869642884) (lf 819749694074175532) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920055308) (lf 8412697194487219961932) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1974385) (lf 747685501624123400) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 1008923973335646294) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 100062672109620) (lf 7449468971) (lf 7449468971)) (node (lf 972894631594852500) (lf 138000118136840) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 9371864809538799108124) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 1144040757645852724) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 137999044624410) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 8191093040436098662420) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 112155286781992) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 981901273039798330) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 138001460543550) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 7969903249436533407766) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73735) (lf 119852807651339) (lf 7453277332776530870314) (lf 73735)) (node (lf 26940786663461) (lf 7822284272944942678060) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 8412724220483030745172) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 90165322481672) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 819740897712603164) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 963875879145439284) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653068439) (lf 1130494775330652172) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162383) (lf 7969687071156861091852) (lf 3162383) (lf 3162383))) (node (node (lf 1261056275651919880) (lf 9371927859933582409756) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 483373) (lf 8043645207327418089526) (lf 483373) (lf 483373)) (node (lf 123710025162959) (lf 1130522264463933472) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490121) (lf 7969849205141493235732) (lf 3490121) (lf 3490121))) (node (node (lf 4362346513) (lf 1080969471201902632) (lf 4362346513) (lf 4362346513)) (node (lf 1026932878448541828) (lf 1026943867054456890) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400238163494748198) (lf 1130525565817438282) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3252619) (lf 999900282681540634) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1269899) (lf 963870384875814966) (lf 882809992917844030) (lf 1269899)) (node (lf 94569476931722) (lf 8412670155297269645356) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510223377) (lf 9371972927815693402198) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 96761721257992) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 85765799706652) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1144026463994478644) (lf 132503030833297) (lf 132503030833297)) (node (lf 729173) (lf 1130496974890811412) (lf 729173) (lf 729173)) (node (lf 3277083) (lf 101164465651724) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 963864884028997672) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608856825886) (lf 9371909859828724056118) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9371954918370892693662) (lf 138001058676774) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3408215) (lf 720658409120333846) (lf 3408215) (lf 3408215))) (node (node (lf 1008911880453062800) (lf 1008926169741606952) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973352517) (lf 9371864829330008408128) (lf 5973352517) (lf 5973352517)) (node (lf 1630361895557480490) (lf 76970511663112) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85765396856843) (lf 972865486348484640) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 1597573) (lf 123154362794024) (lf 1071957877390688292) (lf 1597573)) (node (lf 29139809902597) (lf 94561892728876) (lf 29139809902597) (lf 29139809902597)) (node (lf 120410282221763) (lf 1080969471202246720) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332299202606) (lf 101165136265224) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7527046286980775231620) (lf 9329000506) (lf 972881979022901310) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 9371981911925203976236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 9372026976508780085344) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16779149532) (lf 111055641034760) (lf 16779149532) (lf 16779149532))) (node (node (lf 116558232961156) (lf 954848888547131420) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091763) (lf 1080983764853276724) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305051) (lf 137998776270870) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 6051252713483388846100) (lf 3195179) (lf 3195179))) (node (node (lf 990878240020267148) (lf 139646432870440) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691323553) (lf 1035933474257109050) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 138000521019440) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 882806692101259286) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 1080958477897957420) (lf 909828290939273254) (lf 2483134469)) (node (lf 56628540153895) (lf 8043600165833586163756) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 8412724216084984234060) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792661942320) (lf 87965628104712) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433735) (lf 1080981567373705302) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 112155286782004) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 138001863180296) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 666609716033650700) (lf 3252619) (lf 3252619))) (node (node (lf 7896026205551422750854) (lf 8486457122796149047324) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 864791188308705334) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701855) (lf 1130525562596212762) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391803) (lf 7969741118750436147220) (lf 3391803) (lf 3391803))) (node (node (lf 14966595743) (lf 123151745237032) (lf 14966595743) (lf 14966595743)) (node (lf 6778626117) (lf 1144030862041055290) (lf 6778626117) (lf 6778626117)) (node (lf 15369789605) (lf 1130534361105285182) (lf 15369789605) (lf 15369789605)) (node (lf 3285391) (lf 8781623039076013375510) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 125353654517812) (lf 855785096081817648) (lf 1237127)) (node (lf 1333091880732508196) (lf 8412580083304722071596) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 1080980466318524500) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 855775192826560520) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 1008892084880736284) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 1035933474257109044) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108004270019068054) (lf 1130507969470382092) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293455) (lf 7231844329804901122060) (lf 3293455) (lf 3293455))) (node (node (lf 32437539397651) (lf 9371972895929856196636) (lf 32437539397651) (lf 32437539397651)) (node (lf 532509) (lf 8855301946572114755638) (lf 532509) (lf 532509)) (node (lf 140202833862815) (lf 1130496975964553252) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293515) (lf 81369229738004) (lf 3293515) (lf 3293515))) (node (node (lf 106113677910173) (lf 1008918473160097832) (lf 106113677910173) (lf 106113677910173)) (node (lf 5839052867) (lf 1144037459110920250) (lf 5839052867) (lf 5839052867)) (node (lf 16577847527) (lf 138004682096720) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 7969732118148251156512) (lf 3416479) (lf 3416479)))) (node (node (node (lf 80999653353768227677749252) (lf 105557411708939) (lf 107764488126532) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 9371900847131911159852) (lf 3288703019) (lf 3288703019)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 107764488110088) (lf 2023607) (lf 2023607))) (node (node (lf 12013723795) (lf 963856087936040988) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 1026937269984591924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272279) (lf 137998641971220) (lf 15101272279) (lf 15101272279)) (node (lf 3277089) (lf 6124994653782087483412) (lf 3277089) (lf 3277089))) (node (node (lf 981871590588432522) (lf 1035922479140667432) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117047) (lf 8855419040162426601526) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018337) (lf 1130514568285077542) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391835) (lf 6493992586751244533782) (lf 3391835) (lf 3391835))) (node (node (lf 6644080675) (lf 1080983764853276712) (lf 6644080675) (lf 6644080675)) (node (lf 1477229061658427460) (lf 8855401031261475225664) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16175177901) (lf 693635708220506120) (lf 16175177901) (lf 16175177901)) (node (lf 954848888546885643) (lf 747687702794911780) (lf 954848888546885643) (lf 954848888546885643)))))) (node (node (node (node (node (lf 548871) (lf 94560953106439) (lf 8781415881189735350308) (lf 548871)) (node (lf 15235063971) (lf 1035953265466703912) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 8855419045659984740416) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 101165002031112) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 117657073008698) (lf 118759604551750) (lf 95118293082253)) (node (lf 3288702989) (lf 8855401020266358947884) (lf 3288702989) (lf 3288702989)) (node (lf 14295916691) (lf 8855473103149164445786) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 122058139484168) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 85769020932124) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 981902372551442484) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 1130488178931875862) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 7453160227091591118868) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 3892740136) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 1035927976967716918) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401054597152) (lf 138001058709546) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277151) (lf 747680006213517334) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 819749699241558060) (lf 972867685371740196) (lf 1335435)) (node (lf 125905692565667) (lf 981879282806980652) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 8486457149184428113996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452463) (lf 972859988789870600) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647215) (lf 1080969472745799744) (lf 972888576092618822) (lf 647215)) (node (lf 1433647) (lf 864791188308672564) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 137998104625160) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 111056043720712) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5838659603) (lf 1144000075715264540) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 1080987063388209204) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 1130493676758532122) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 720657309608706068) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 981884780365135912) (lf 4228128799) (lf 4228128799)) (node (lf 106115221553312) (lf 981896874993221690) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789603) (lf 138001461477438) (lf 15369789603) (lf 15369789603)) (node (lf 3408231) (lf 999900282413105174) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 105557411659787) (lf 91264834388006) (lf 11074117765)) (node (lf 127005875298467) (lf 954857684640153644) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097464460) (lf 9372026965513663807564) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990128) (lf 765702099425329160) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7600842271574581133446) (lf 1035951068658057312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 125351036928052) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 138003608223752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 7969669056758351577100) (lf 3482023) (lf 3482023))) (node (node (lf 5972959255) (lf 8412679153700431380508) (lf 5972959255) (lf 5972959255)) (node (lf 4228341803) (lf 1008906378532044854) (lf 4228341803) (lf 4228341803)) (node (lf 105784551419033653416149022) (lf 1130500274231050272) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 792714903646765076) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 954868679756480552) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 1144031961552699450) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 1130534361507938372) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457393) (lf 720660607472500762) (lf 3457393) (lf 3457393)))) (node (node (node (lf 335881) (lf 9329000500) (lf 1071957878195994672) (lf 335881)) (node (lf 58827831877675) (lf 7896125292435443646508) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 8486484176279750525014) (lf 16040845519) (lf 16040845519)) (node (lf 1126035161941164210) (lf 999890383049900040) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1204243) (lf 774704901707366428) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 963882476215304244) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973401685) (lf 1130525561656688652) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 7969732107153134878732) (lf 3408153) (lf 3408153))) (node (node (lf 85231410240267290920763402) (lf 9372026939125384740892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 918834386655871030) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612319) (lf 137999715713060) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375445) (lf 999880487445594132) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454621) (lf 981901273039798312) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 131948912394298) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 675616911396012040) (lf 1892581) (lf 1892581)) (node (lf 3473791) (lf 101165807747104) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548883) (lf 9328558120) (lf 792723699739787300) (lf 548883)) (node (lf 12013887651) (lf 126450951569448) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 9371954901322555981888) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574823) (lf 81369229328392) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112710479093893) (lf 125351036928011) (lf 118759604551760) (lf 112710479093893)) (node (lf 130304007577771) (lf 8855419034664868462636) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 9372026973210245202010) (lf 14698569923) (lf 14698569923)) (node (lf 1777849) (lf 104458973855752) (lf 1777849) (lf 1777849))) (node (node (lf 5704687637) (lf 7084369465202851627036) (lf 5704687637) (lf 5704687637)) (node (lf 3557072917) (lf 117654858416180) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066907) (lf 1130496975025029142) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 6051225691885624573972) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 117653515960360) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019320927797406) (lf 9372026953419035902006) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709890961569) (lf 1130514568553513002) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408225) (lf 6494019608349008805910) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 918828887084204043) (lf 8781415882289246978086) (lf 1597603)) (node (lf 1026915284114751620) (lf 94565113954348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104516) (lf 8486466156383682871372) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1144046262788145326) (lf 84667093172232) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1302673) (lf 963886877550231636) (lf 999917870841004102) (lf 1302673)) (node (lf 7449485359) (lf 981884780365135924) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 137999446966280) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555360443678910) (lf 130849266335752) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84023517546408279781031942) (lf 864776897476165660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 1144039658134208564) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 138001058578458) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 6493992585651732906004) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 100062672109608) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 112157300195386) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 138003608961118) (lf 1876069) (lf 1876069)) (node (lf 3539303) (lf 7969876227838769135638) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221798021) (lf 116557561364532) (lf 8191327237512327004198) (lf 13221798021)) (node (lf 1035927981061849222) (lf 94565114003500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 8412697198885266473044) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 882795691481792520) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 131948912394251) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 139646432919604) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 1130488178260787212) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 7231817308207136849932) (lf 3195149) (lf 3195149))) (node (node (lf 5972860937) (lf 8412697168098940895260) (lf 5972860937) (lf 5972860937)) (node (lf 11584834533905444192282) (lf 1144014369366425654) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025195727) (lf 137999447277600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408201) (lf 101165002440724) (lf 3408201) (lf 3408201))) (node (node (lf 4362346525) (lf 1026926274868150312) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182341) (lf 119853881704506) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427854647335) (lf 138003608223814) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359091) (lf 6493992588950267789338) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 100059450884107) (lf 972874282441506864) (lf 352267)) (node (lf 90068884532267569981440010) (lf 7896161321232462676012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448785) (lf 8412724221582542372950) (lf 5436448785) (lf 5436448785)) (node (lf 8523800631) (lf 972870983906312200) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422773267) (lf 8043555121041219354652) (lf 3422773267) (lf 3422773267)) (node (lf 132504104607919) (lf 1035940071326974004) (lf 132504104607919) (lf 132504104607919)) (node (lf 729175) (lf 1130491477332590612) (lf 729175) (lf 729175)) (node (lf 3162395) (lf 828759097855049740) (lf 3162395) (lf 3162395))) (node (node (lf 87421711769747) (lf 864785690750451752) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705583) (lf 8855392018564662329398) (lf 69823216705583) (lf 69823216705583)) (node (lf 8265145767599913156766) (lf 1130534359360454692) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490133) (lf 7969687076654419230742) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453079196) (lf 1008923970718318632) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5973352519) (lf 8043699256020504772672) (lf 5973352519) (lf 5973352519)) (node (lf 61030076604459) (lf 765688905285599240) (lf 61030076604459) (lf 61030076604459)) (node (lf 112159246352395) (lf 87966299504672) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 1138821) (lf 112155286634507) (lf 101166076182564) (lf 1138821)) (node (lf 29139809902627) (lf 139646433312808) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385855918090) (lf 1035933474525855808) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 738672804676943880) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7526974222789667537028) (lf 7114014727) (lf 1071978769453793374) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 9371972904725949218860) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522516036) (lf 8855473106447699329120) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056429) (lf 107757508788232) (lf 2056429) (lf 2056429))) (node (node (lf 85771907383428) (lf 8264961085922410414108) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512784544503578662) (lf 1026940568519524404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029609626) (lf 1130511268676403222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457321) (lf 693635711173345300) (lf 3457321) (lf 3457321))) (node (node (lf 720662262378037388) (lf 126450682724392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 981890277923356730) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958062240) (lf 138001058758704) (lf 123709958062240) (lf 123709958062240)) (node (lf 3514795) (lf 7969786155846221561878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 94565113888779) (lf 855785095410728998) (lf 1409359877)) (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 8486484170782192386124) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 792721498568917000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433739) (lf 1008923970718318603) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1080963973643681844) (lf 4228243495) (lf 4228243495)) (node (lf 990909030104334484) (lf 138000520839176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 7896161312436369653788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 131948912394292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034767) (lf 1130514567479771162) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408183) (lf 6494001592850987663380) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 116553870164008) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1008922871206674490) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1130514569895690302) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506539) (lf 972859988790345750) (lf 3506539) (lf 3506539)))) (node (node (node (lf 188423) (lf 119856096297012) (lf 792726998274670634) (lf 188423)) (node (lf 22542605918217) (lf 7896071249239915102252) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1035944469642133588) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 972867685371379720) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 85765799608348) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 981890277923356724) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621101266) (lf 1130496974353940492) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211535) (lf 6051252709085342334988) (lf 3211535) (lf 3211535))) (node (node (lf 1261056276323024904) (lf 8412724189696705167388) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 483357) (lf 8265006136212335362102) (lf 483357) (lf 483357)) (node (lf 140202833862871) (lf 1130525562998865952) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162443) (lf 882786895523250196) (lf 3162443) (lf 3162443))) (node (node (lf 6509830161) (lf 1144019866924613672) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 1035951066443415610) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012120989734) (lf 1130534361910591562) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3449251) (lf 6125057710773940551712) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1400971) (lf 1008906381149601846) (lf 909831590682116158) (lf 1400971)) (node (lf 95668988559498) (lf 8486457131592242069548) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901350691461298487312) (lf 8855473100950141190230) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2089207) (lf 96762392346632) (lf 2089207) (lf 2089207))) (node (node (lf 12013707411) (lf 864776894657495068) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 963886874261880884) (lf 132504104607889) (lf 132504104607889)) (node (lf 794713) (lf 1130500273425743892) (lf 794713) (lf 794713)) (node (lf 3293467) (lf 972854491232124940) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 981879282806915112) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608588390430) (lf 8265123229802647207990) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371950412022486253726) (lf 1130507971215212582) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424599) (lf 7969714098252183502870) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 1026940568519524392) (lf 1335331) (lf 1335331)) (node (lf 5436383241) (lf 8043735284817523802176) (lf 5436383241) (lf 5436383241)) (node (lf 13355938164155175485482) (lf 76971182751752) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 85771235524636) (lf 6272640672762163413028) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1204359) (lf 126450682626059) (lf 7969849213937586257956) (lf 1204359)) (node (lf 55528894308389) (lf 864785690750517292) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 1144019866924957760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735783) (lf 855766396733407240) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 253969) (lf 139647305891898) (lf 107757508804676) (lf 253969)) (node (lf 1062946280693907620) (lf 1080958476085968940) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522401300) (lf 9371981942711529554020) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2089087) (lf 5369282568) (lf 2089087) (lf 2089087))) (node (node (lf 954848892909928580) (lf 963856087936090140) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 1144034160575987764) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 1130522263792844822) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 6125039689778361270292) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489035404) (lf 100059450884136) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115288670369) (lf 105560230330426) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 1130514568956166192) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 101165136658454) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 1144008872681259052) (lf 101166210482214) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 8412535047308448284716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 8486511192379956658252) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317723467824) (lf 87966299193352) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695879) (lf 1035947770123173978) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 116553870164020) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 16844898312) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 7969660049559096819724) (lf 3285391) (lf 3285391))) (node (node (lf 2214780949) (lf 954848890023739420) (lf 2214780949) (lf 2214780949)) (node (lf 9076653869361651826838) (lf 918834384642457654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 1130534358689366042) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 8191102047635353419796) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 126450682773544) (lf 10671579287) (lf 10671579287)) (node (lf 6778691653) (lf 981902372551442490) (lf 6778691653) (lf 6778691653)) (node (lf 125909316706469) (lf 138001863196740) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309935) (lf 6051252716781923729434) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 126450682724363) (lf 882806693846089776) (lf 1368199)) (node (lf 1333088032240467976) (lf 8486367059599694495788) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 1144030862041235540) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 882796790993436680) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 1026906483658653724) (lf 10805715085) (lf 10805715085)) (node (lf 35737416572945) (lf 105560230330420) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568621101206) (lf 1130511268005314572) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3211543) (lf 720652910891106316) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442067) (lf 1035913683316555804) (lf 50029725442067) (lf 50029725442067)) (node (lf 434221) (lf 9371810780636921724982) (lf 434221) (lf 434221)) (node (lf 122610245099727) (lf 1130500274499485732) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391821) (lf 972858889278636052) (lf 3391821) (lf 3391821))) (node (node (lf 123705863954589) (lf 1026932871938015272) (lf 123705863954589) (lf 123705863954589)) (node (lf 6912794691) (lf 1144039658134208570) (lf 6912794691) (lf 6912794691)) (node (lf 16040911015) (lf 1130525566756962392) (lf 16040911015) (lf 16040911015)) (node (lf 3359103) (lf 6494001599448057430048) (lf 3359103) (lf 3359103)))) (node (node (node (lf 81000833945388945089052676) (lf 112159514787898) (lf 107764488208452) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8043744281021662281772) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 12348604424) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 981870486713958428) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880016) (lf 1035944469373550644) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272277) (lf 1130514567077117972) (lf 15101272277) (lf 15101272277)) (node (lf 3178789) (lf 6272568606372032331796) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 94565113888808) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 9371927874227233570870) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332689952801) (lf 137999850012710) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440987) (lf 828752501456273430) (lf 3440987) (lf 3440987))) (node (node (lf 2886000675) (lf 1144034160575987752) (lf 2886000675) (lf 2886000675)) (node (lf 1477229060987322376) (lf 9371909865326282195008) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 15906676941) (lf 720657306387382280) (lf 15906676941) (lf 15906676941)) (node (lf 954848892238331932) (lf 7969741127546529169444) (lf 954848892238331932) (lf 954848892238331932)))))) (node (node (node (node (node (lf 155659) (lf 94560953106443) (lf 828759099465662500) (lf 155659)) (node (lf 11476983971) (lf 125351439925288) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 9371927879724791709760) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929895) (lf 855765297221763080) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 119852807700491) (lf 122058139484230) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 8265123224305089069100) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698602707) (lf 9371981937213971415130) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 130854232637448) (lf 16577650871) (lf 16577650871))) (node (node (lf 3557007381) (lf 1080949679992504348) (lf 3557007381) (lf 3557007381)) (node (lf 12282388643) (lf 1008923970718318644) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 1130491477466808342) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 675621313334919188) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 105557411659816) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287656622) (lf 8855473083357955145782) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025212121) (lf 1130507971483648042) (lf 123710025212121) (lf 123710025212121)) (node (lf 3318163) (lf 7969741119849947774998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 94561892663307) (lf 8191327236412815376420) (lf 1597579)) (node (lf 125905692565637) (lf 1008900880973856812) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 1144046262788341966) (lf 999881586956746760) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 81605370723245044590002182) (lf 1144019866924613643) (lf 118753162035270) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 918834384642424884) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 137998641561608) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884026638398) (lf 972888576092618760) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3691241495) (lf 7822284264148849655836) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 1144037459110920244) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 1130494776270176282) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 7969714097152671875092) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 1008906378532012072) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1008918473160097850) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 16845832262) (lf 15504007363) (lf 15504007363)) (node (lf 3424615) (lf 1071957876451164182) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 112155286732811) (lf 972868784883286054) (lf 13221601413)) (node (lf 127005875364007) (lf 981879282807029804) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 8043744303011894837332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 792723697592205320) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1080987064931844192) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 126450682773556) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 138004682096648) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 6051225687487578062860) (lf 3514795) (lf 3514795))) (node (node (lf 5972877321) (lf 8486466129995403804700) (lf 5972877321) (lf 5972877321)) (node (lf 4228341787) (lf 1035927976698921014) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 138001058627616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227975) (lf 7969786154746709934100) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 963875879145439272) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 1008926169741606970) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062975421309026468) (lf 138002265882694) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3482023) (lf 720660608143589402) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 131948911951883) (lf 96762392526896) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 8043699245025388494892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130856783569098) (lf 981902373625217110) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023543) (lf 1071947978161569800) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 7084324429206577840156) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491159056) (lf 981896874993221684) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5973401685) (lf 1130534357749841932) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 828755799320117260) (lf 3424537) (lf 3424537))) (node (node (lf 85232590831888008332066826) (lf 94561490010152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 8855355989767643299894) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699579599) (lf 1130514568150859812) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391829) (lf 8191327227616722354196) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454609) (lf 1008922871206674472) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436399685) (lf 139646433312826) (lf 5436399685) (lf 5436399685)) (node (lf 1974503) (lf 693631310173929480) (lf 1974503) (lf 1974503)) (node (lf 3506559) (lf 909828290536620064) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 100064618266664) (lf 7969786163542802956324) (lf 548899)) (node (lf 15235113123) (lf 1080990361923141672) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 8486529200181396406336) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574799) (lf 972858889278226440) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552835717) (lf 125353654517818) (lf 122058139484240) (lf 112711552835717)) (node (lf 95119232770189) (lf 8412724198492798189612) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 8486529217773582450784) (lf 14698569875) (lf 14698569875)) (node (lf 16510550200) (lf 972881979022753800) (lf 16510550200) (lf 16510550200))) (node (node (lf 46732801187861) (lf 7527091322972686172188) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 1080981565829988404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 1130500273559961622) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375401) (lf 6125012668180596998164) (lf 3375401) (lf 3375401))) (node (node (lf 88521223348365) (lf 119852807651368) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 918839882200645690) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 138000118448170) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440993) (lf 7969759134248457289750) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 963864887317676076) (lf 828759099599880230) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1080958476085526572) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104460) (lf 8855401037858544992332) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9372026984762097385646) (lf 972862187813158920) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433745) (lf 1008922873824018516) (lf 1071975465952673862) (lf 1433745)) (node (lf 3154468903) (lf 1008906378532012084) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573217476) (lf 137999715434504) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1148555360443547838) (lf 999917870841004040) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 118209782145171) (lf 7822338307344378200092) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 126450951569460) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265136760400524181660) (lf 1130507970409906202) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473717) (lf 828752501322055700) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 1144014369366392872) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1080976068271767610) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 138004682702958) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391851) (lf 82468741365782) (lf 3391851) (lf 3391851)))) (node (node (node (lf 882795696851353733) (lf 117656804573236) (lf 8781623047872106397734) (lf 882795696851353733)) (node (lf 1035927981531652230) (lf 1080958476085575724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 8486484175180238897236) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 90164651393032) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 774704900767809564) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 918839882200645684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 1130491476795719692) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 693631313126834188) (lf 3244301) (lf 3244301))) (node (node (lf 5972959241) (lf 8486484144393913319452) (lf 5972959241) (lf 5972959241)) (node (lf 532539) (lf 7527136373262611120182) (lf 532539) (lf 532539)) (node (lf 140202833862875) (lf 1130514567882424352) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424585) (lf 101165002522644) (lf 3424585) (lf 3424585))) (node (node (lf 6509830173) (lf 1035933474257109032) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276964839618) (lf 1080983764853276730) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219142) (lf 138004682096710) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391859) (lf 101165405093914) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 100064886734902) (lf 8191327243009885143088) (lf 614411)) (node (lf 783720904639398026) (lf 8043735273822407524396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 8486511197877514797142) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 1071950177184858120) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 8412490002516081475612) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766673) (lf 112157300195380) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 1130493676355878932) (lf 6510288981) (lf 6510288981)) (node (lf 3195163) (lf 7969786150348663422988) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 918828887084204072) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705567) (lf 8043744286519220420662) (lf 69823216705567) (lf 69823216705567)) (node (lf 9371954918371161194654) (lf 1130496976098770982) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3539285) (lf 6051252714582900473878) (lf 3539285) (lf 3539285))) (node (node (lf 8265006124671624773776) (lf 1026938369496236072) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436399625) (lf 8265060184905422045248) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098570) (lf 792710503452475400) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 117656804573195) (lf 972865486348402720) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 1204357) (lf 117656804573224) (lf 909828290805055524) (lf 1204357)) (node (lf 29140078370853) (lf 1144046255204073512) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 8855473088855513284672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324271) (lf 747680004065902600) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7527046280383705464964) (lf 9060565050) (lf 104458973921342) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1035922479409578028) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522515988) (lf 9371981940512506298464) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056413) (lf 972885277557686280) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 9371765730346996776988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 1035947767908483124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224362949183415074970) (lf 137998776188950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522857) (lf 693635711844433940) (lf 3522857) (lf 3522857))) (node (node (lf 990879889489084564) (lf 7113965608) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691389105) (lf 1008911876090232890) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844512) (lf 1130507971886301232) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375461) (lf 8191147084731138834454) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 882806693175001126) (lf 2483101701)) (node (lf 30239321546787) (lf 7822239236948668891180) (lf 30239321546787) (lf 30239321546787)) (node (lf 130305886871749) (lf 8855419052257054507084) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713616) (lf 101165807435784) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695883) (lf 1035945571099918422) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1144014369366392884) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573102740) (lf 16845832200) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3219847) (lf 828743704692031500) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 8043735265026314502172) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 139646433312820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 137999044706330) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 828753600833699860) (lf 3424567) (lf 3424567))) (node (node (lf 10805829783) (lf 117653516009512) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 116555346772026) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 138001460625470) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539307) (lf 999881586957221910) (lf 3539307) (lf 3539307)))) (node (node (node (lf 319495) (lf 123154631229492) (lf 7969786166841337839658) (lf 319495)) (node (lf 26940786663433) (lf 8043645201829859950636) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 8855473099850629562452) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 1071946878649925640) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 864776894657396764) (lf 3288604689) (lf 3288604689)) (node (lf 26941055115281) (lf 1008911876090232884) (lf 26941055115281) (lf 26941055115281)) (node (lf 999917878962176150) (lf 1130500272888872972) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244303) (lf 6125039685380314759180) (lf 3244303) (lf 3244303))) (node (node (lf 1261056276323008520) (lf 8486511165991677591580) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 532533) (lf 8486367065097252634678) (lf 532533) (lf 532533)) (node (lf 123710025162911) (lf 1130534359092019232) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195211) (lf 882786896194338836) (lf 3195211) (lf 3195211))) (node (node (lf 6510092321) (lf 954875276826345512) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172895966150788) (lf 123152416636986) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 138003205521488) (lf 16040911075) (lf 16040911075)) (node (lf 3187075) (lf 6493992592248802672672) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1663115) (lf 1035927978913873974) (lf 104465953325118) (lf 1663115)) (node (lf 1417261) (lf 954857686116761644) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 972874282441244680) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 918820090991247388) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 981901273039798324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622509781) (lf 138001058529300) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326235) (lf 972854491232206860) (lf 3326235) (lf 3326235))) (node (node (lf 981871590655615114) (lf 1008900880973791272) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96114251522628260181950494) (lf 8412697182392592056374) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 6125057705276382412822) (lf 3490135) (lf 3490135))) (node (node (lf 2617548835) (lf 1035947767908483112) (lf 2617548835) (lf 2617548835)) (node (lf 5973254153) (lf 8855392024062220468288) (lf 5973254153) (lf 5973254153)) (node (lf 16175177957) (lf 972854491231649800) (lf 16175177957) (lf 16175177957)) (node (lf 85765799510027) (lf 828753601907441700) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1335431) (lf 131950455947304) (lf 7969876235535350530084) (lf 1335431)) (node (lf 55528894341157) (lf 918828887084269612) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 9372026958916594040896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203907735759) (lf 882787994900283400) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 253963) (lf 963875882433953856) (lf 972885277557702724) (lf 253963)) (node (lf 1062946280693907596) (lf 1144008871808679980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237843) (lf 1080990361923174502) (lf 121510599237843) (lf 121510599237843)) (node (lf 69826438225983) (lf 118753161953288) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558702747780) (lf 981870486714007580) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107957911) (lf 1026943867054456884) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853197) (lf 1130525562327777302) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 828750302298767380) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 864791188308672552) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 1080969471201902650) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 138000521101360) (lf 7181492323) (lf 7181492323)) (node (lf 3506533) (lf 909828289865531414) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 100064886702132) (lf 999900283486847014) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 9371765739143089799212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464516) (lf 8855446073854818779212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194349) (lf 972865486348091400) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433759) (lf 1144034160575987719) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 117653516009524) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 138002265882632) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 6051207673089068548108) (lf 3293443) (lf 3293443))) (node (node (lf 1543675913) (lf 8855392004271011168284) (lf 1543675913) (lf 1543675913)) (node (lf 9076653868811560468630) (lf 954863182198292534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 1130493677161185312) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 6494019607249497178132) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 7114014760) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1008923970718318650) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 138001863278660) (lf 15906676933) (lf 15906676933)) (node (lf 3375473) (lf 6125039693076896153626) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2751602697) (lf 126453166161972) (lf 101166881488944) (lf 2751602697)) (node (lf 1333091880732508168) (lf 864785693569187884) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449862223) (lf 9372026969911710318676) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 91264163037192) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 85769020833820) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446953) (lf 1080969471201902644) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951382) (lf 137998105100300) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227927) (lf 720652911562194956) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 8855473069064303984668) (lf 50031738724379) (lf 50031738724379)) (node (lf 434205) (lf 8043699250522946633782) (lf 434205) (lf 434205)) (node (lf 140202699612375) (lf 138001058660388) (lf 140202699612375) (lf 140202699612375)) (node (lf 3457357) (lf 909808493958610964) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454623) (lf 1035940071326973992) (lf 123708011454623) (lf 123708011454623)) (node (lf 5839118407) (lf 126450951569466) (lf 5839118407) (lf 5839118407)) (node (lf 16577781927) (lf 1130534362850115672) (lf 16577781927) (lf 16577781927)) (node (lf 3383707) (lf 7969741125347505913888) (lf 3383707) (lf 3383707)))) (node (node (node (lf 81000834017446539126980612) (lf 116553870163979) (lf 1071964475802632260) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8265105209906579554348) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 8855446081551400173658) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 111063023042568) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 1008892084880834588) (lf 12013756563) (lf 12013756563)) (node (lf 1080969475564863632) (lf 116555346772020) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123159866687700) (lf 137998642053140) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195173) (lf 6493929535256949604372) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 1080958476085461032) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 1008906379203444790) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332287299617) (lf 1130525563401519142) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473755) (lf 7969732112650693017622) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 1026943867054456872) (lf 11208532131) (lf 11208532131)) (node (lf 1477229061658427400) (lf 8265123235300205346880) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 15906676909) (lf 738671705165299720) (lf 15906676909) (lf 15906676909)) (node (lf 963856091224653852) (lf 828755800930730020) (lf 963856091224653852) (lf 963856091224653852)))))))
set_option maxRecDepth 524288 in
private def p38563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47363e986d6a36b344465b81431a8d20c6164914b000a01c48d5805d228e1a441c5838d018a0e3c1d2832f233620c413b91c7239a3654156844b1a2201548e780d305cb029c36986b30e4646d417251cf80aa112c394c2ad2372330405386350d831b6c17286c10e51473668881a91a59472e8e58d3b036234128e5c1a9035a347a8e4c2ad22ce015402c8d16a38f01ac0368d28a373036c0698cc0906307fc0228228800b0b2403891ab00ba451c348800507160e341c78321065e452c1d280c5233646e44188d851a22365469682b3035201ac225805522ce036c6d551c59a5606a468751c39a5206a468648319b2a20c46af51bf80e2063c8af483184f23612002c005059201740e181b9237e20c41248321236d46fe6848d3f028632ba418c1b9038620c46a28d0f028632d2418d147059201c48d58005106206e40e181c7033e017413c918d237e470606b80db1aa146fe159806d237e1c8c35986d31a2236b402a845f014d46fe15982e3236b18d46d551ad859201748c6c321049120c6164805d04920c846c240058d2a0b2403891ab053a451c3498019005200b48bf8831237202b4060819f038e06e404b8093084a109c0be8005038646b2002c02922fe07d434a82c923560a7403682b3236a015400291bd1a5636846ce80eb08be140c2f68415231a059a8dec25904f232fc8ddc2b300da1a4c22c85ed151609a438d86b70daa029c06b8d230a063552002cd5d1a4a34fc6b58d6701d6035c00251b985921a441c683211abe46de6ca8259196d46d634a82c923560a7434891b3071a0c841978d10a36700a48bf802d0d2603040e381c3084a343c6848d051a32347c13c85ed0a062a2a8d6d1ad1a1920c634a82c900e246ac14e914710620c841229157236646bc6c2514b8d2202b406e914aa3671a543488a0d142a18343228a129ac7358c65783eb1ac946be3488265138618444de51578d2225f44c0861112f520c6014917f005a006434a82c900e246ac14e86930d220e1c8ab838d071e025c04980c1033e071c0e181b9084e05f421291af1a1e34346838d1f1a12341468c82ad00da035c22f850304f220c48b351af8d2a0a7402a91ad235e46c6159806d1b3a359c6a78dd304f2035c22f9166a35f17b44be8353137d46b66a18d831a5236446c680d7055a01ac075800588be140c00251ab840e09d28d4c5c907c9469e10e8c6ca34b1a441cb8321070d468e87a82e0a3430aa402b8691014e459c36b838f0d760e1c38483110479467e1c78311070d4676164833aa337062c8c5519985c243d411e51978d2a465614f82a300ea0b148c851938546464610082748eb306e434986910aea15ac06181e507151bce21c8dcf1b8a0f9c6ed46bd8fb21b52002c1670dde1bcc35b86bd0daa1d6405380050821463e0dc8691057e0e6c1c5518d8de61eec3ac518b8d2646260398176a30f1a441c3838d057e0e928c2c65d0ca2016c02e833b22b5460e05682f6a3031a440dc8399071545fe0df9144a2fb03c4099517b8dc245e63dd870aa2ef1f7c3e6423380ea08ca874c07721d145d6360870ca2e71f6c3d75161a2c2376a8b8c323026545be38680a70d821b6a8b4c69322d108ce1628270845708ac00c8232a2db1a441918399070d028605180a122d707f411e516981f205ea8b3c2e122cb029c8b1c7230fae1b4a8b0c0db05c21c8c35986d3014e113c6e7515f8086024a8aec45b1b9d456e34880b901760e328acd14f1ad9455e3489155815a02bc1c6515380ba4546164914f83fe09228a6c4ab0235451e8a3868d1b5d1f163f286390d8b1b143e2514b874a0e2a8a3cddf228e376a8a4c01b005a08a28a3c3f9198d4516349838980e605ea1c3c389017e0e1a8a1c0c10715450630e86ac8d931b2439c513f89f21a3a89ec20904161992887c52d221d44ee0e78582a273021c224472d8fb61cb289bc66f07c6130a89ac1c7071644ce0618572a26319ec1a0868ea25f43b4017512d8ed2125a549c2df152544ae33686a4a2531604893c7670fb61e32892c47b092d448e09583168ed31f543b446e98d2219d435646c78d8e1ba2890c06509da389288fc3970732191434c911d8d1a165a3bcc7650fbe1de288dc0e105ed44660f285968d871b0c39b8316a22f1d943b8c7df0ee14456888866485db0bd417680c4a22718fc34d5111805200ac2d5510f83c2021c0cc510d8ce613ac885c12b0989442632c90c8a20f14a42fe83c7087d441635086370fba1f7c3df510389ca440623c8494a1ff005c01583d0a1fb03d408a50fb81e2045287cc115005208ba87bc2e321eb1c143eb8722a1e71a4434d50f1816203040f550ef816e02f401750ed8406081433250eb80ee3314874c4610849439e33a86790ad543962fc86011525438e23280c4a1c3149422250df837615b286ec44d08e9436e0db81ea8f031f5c3c041f38a4a11220f6c1f3015a07b286cc6010d35435e33a868ea1ab02fc0f750d38d222f9a868c0e1073a0bf2867c2c10c5d137632884d91785135e26e865509ad433665f8503198915be0dd81eb0b121a6a2b5c56f018215aa865c6010cb64326296869aa18f0b1c13847998fb61e62862c65b21871804860c5250d3542fe3ef87dca17b04040ba50bb8906121401750b9840e0b0c12850b78a6611f428250b589d211a4859c3e307f5) (ReplayFast.packedGroup 6 0x1a4c6548cbf03521094655802b2289237e16886b68c33015c36c870b014e1864121483784d220c605386bd0e351c663eb871890070d4451846bb91be481466a46b78d6e451c37c8803235e20dc8a386f910061adc8d780d700ae0ab4002921f196601b405386b30dae1aec384919f10620b6434a86590ca232f42f086450b96327a418c6950cb2194465e85cb0bc21914418519f83fa01b402b82ad0d2209dc65e85cb0e52467c121521f80ea0b14138827504ee465c147802903ea2a748bf91a100d632aa8d7c0d704ae46bc03a82c504ea00a4016917f243e487403581431a09487e349844b08a611642128dd0a35f487c8e991aea43f01b450a51af84ae035c3598a1582863432359c057055a029c36b86bb0e121b4c35987230d2207f48ed916b2342172418891af070e28541c7860d05cd1ade37c8057228e0ab400286910cb2194435b91c1195a095c2f08d4d08ba172c40e8a0d142248743048d43235e459290ec075058a09c413a827703ea468235bc1b923020e6405781e90d6e474e229845d1b911ade3488399070e0c448c082c5018602d402b82ad0d261adc21291b9005645fc8e380a70dae1aec38491d304ae32cc65e921b83fa172c12151d380ae45ac12085cb1b151ade3488399070e0c448c082c500ae0ab435b8cbf1b1a034c12b806d014e23b68e6916a8dbf1f4c38446b782fa1a441cc83870622460416280c30372200c156806f0dbe466c8dc91d304ae32a465580eb00ae1a4c34880a723a6473c36a825709721adc65585750dde43340b346df80de05f40dc8057055a483405386d50dae1adc35d871b0e12486c68688ed0dbe0624909521b80de015c15681fd22d617b412b826904fa3292909cd0d19e604fc659520d81a6033465251d3a38e015c05386d70d761c248b58d0d11da1b7c6c64a9d84a6095c65748df850609f46ad48038d22070c191916d071a02d406182c500b6200c6a1813301e233cc0a48cb2900733644018d2319b2016c09980f119d60524655480399b2016c34b8693026604e401580f1084a065c54e8803194e237c67e4a9d8d2632b46a788df84ae17b44df89f902be237a401c69302fe05240a58cbf198617b426690cd12a11be68a382ad000a1a4490a91d3153a016c0e1832322da0e1c1c6838f016a030c1628d6f026633646938d410342485c34b86930d2200ac078842519e2065c6bd817f0bda200c4a880a70a061b4c6bf86b30ae21be42bb81d8953b00148e99215228e1a543498d0b241a067c0d181a91a82349c8c08073228a466c06182c50056465c66986451afa35bc212827d0c6a35ec2f68a9ca3a7019c035806d1a4e35bc0df91d2a41b0014685920d228e485c1568691243235040dc91810732030c1c383112426473a90cc1431961485e2298d7ca39f015405391cf0259484e9098d78a42b034c658520d81ca03ac90652138d261a4425c84c10aea35fa908c0db014d483e1d68448a41b45fc693520b81820e324e9c691182a274c3068c1c8dbf01bc3498691238634a405386d50dae1adc35d86ef0dbe059c0968503097215d46c85209846606fc8a280f319e6462c0be8057055a1a441cc919b070e3354188803900f61b2c36686b30d6e1c14392824105c6181c3068a9ea40f068c0d48d22a40b09e466852038d22197432881b923020cec1c652019af6172c6e351ff8fb21b328b2d16505c547f6188916aa3f7172c69951f9a17e1e5a8bbc64f22ee1e5a8fbc045012547368e68708a3af07941d24c9fa3ae327a54dc609190d2a5e6bd8cbf23b6034c87b48318d222a5c54d8609106147d60d0818123e7029c03e91f18da61f5c36551ef819a0a0c17151ed8d222f8c3048bdea3d71a4c6428be102be257a8f4c45908ba371a8f3c6bb23cb1b5c05351e38fa61d1a8efc1c319b21a441c5838d071e0c4417387230d661b4c38280a70482477a8f0c05700b235e28efc1611a4d47760fa8274a3b707f411f51d98b960eac1f251d784ca2f828eac3ab09820f928e9d145058a00a413a51c5858a09d28b4c07122d247148ded19b1a8945a60d081a31a5645a468751b588ba366a20bc5ed0756140c20b4cd980e645a2418c69115322a743088aa085cb01b413e80cd2391001600291970466451c41882e51b0923b607280eb22fe34a2172d147000a20c434882e5074a0e1c19791b485cb23b48a380051062465c164869103720e2c1c6832f05ca33628dbca1304ca2702360c6c1014d0b96688827d056601b402e91b703520b92394c729106f114c66042e580aa033413e838f056601b441b91bd018a112c17251bd8d2a1a4c34880b103ce19146d585710c6a36b45508a8d0a6e2a4241bc077106e17b46d451b7871e34b48a2918b002e00a40be82291abe033401d91b7237701ec17091b38d9a46c63ec872491db451c0028d951063465c11982c900ba1a5c3498691064246041c3838d04920e3c05980c1033e071c0df802d03ea07fc0cc8425106246c46a28d2b19ae35746c18da11b3a0604281827f11d946c602a918d236246ec13c827d19a146c602a8d67237a46c28c6c69703321a4c66a8d5b1a52350c6c68d910506060428188ec9063070c059823323663432002c2c900ba00140ff918d1062070c0dc91b4a3a31f4c36f49d38d22307c60d8611182d274634889d113aa18244e951cf8dbe)) (q (ReplayFast.packedGroup 6 0x2edc27c84b0813f48a418b809f246a34bc6d281210e7233e41a1813d0d6e0e746a447398d262f34869865b01e645140e08db90a7a14dc5e184dd09f62f5a35bcac90d2a365c1d18739036a466c6b082a3042e293204fc3171592225c44d92290d220e1c04f87e9037e0e3416482bf0d6e1f746b98d9504a6357a35bc691062e2d2456483872452226c44b809f0d6e1fa634b8d2d19d60e640cb81071245027e34a8a9f1a5a1cec69587e91a4a085c129809f1a4e0a7416491aa8fd32a7c39d8d2b22a21fa4693473b8d220e5c1c34317862e13661a88ab2862f0d3c26c83170e7636943eec7dd1a5a44ae0dc918f22fe466c0148017232e08a23eed187037e34b239dd2290d221cec8ad83970fba0e3405a82c9059a1be48958a9f0d6d44ae69587e984ae32aa3eec73b073206fc0e18d231a0a1dee0a18caa8e770c5c91492351a5e1ce46cb839d0e763522399c0730d2605ec39981768e77050c65c47338d2e00a400b80f30e6608a239cc0730d261a5416883a3036a05ec8cd8029002e08a414f8cb904ea095c1618d748e670a4c0ce46f98df235c218bc34f062e13661a88adc869b1f6c3bd431786a248ec18b8693163219b434b87390e8a1fa435283550a6214f429b8905161a2c8c0f284fb0b210c5e18287330fbe1e5c3498b190cda48a434a8317062a048411d8b2f0bca2ca426c912b0fc21f6c39d877b069a0d4c1aa82630a0e28b448282a10c9202442d783bb15dd13663498b190ca2196c26c47338d262c6433686510cb61ccc3ee83170d4a048426cc5310a7a14dc58684d916451ade66486970d261a441cc8397037e05dc1c6819d059a01e49188127100a1adc65a52319a0e48c40a48ca8a4771a4491cc351166d136627d84d8a46f1b6c05352359a5e33246895233a31e465a918d23103863324191813301e233aa918cd05153e33a2917cd11245b3324696522b8eee1e543f347678fb61d9a914c9bf06a2265a913c351137d48962128db4a40f09d46c34b59871e2d6490390d2a44734f469586951a6e1914910c63517c9487e27b84b0a4332d645ce521580ae45ac11e91dd1a5148261cb8d2c96b31a445ac836506d630725acc69117160d9c5ac520786d22d228efc1e50745470e3198628a37f19ac29c86a499b301cc66c50cd837e0e3266cc27304e200a405f9144999306f466c418d80e61a4c079818d02f1239606e91be900b050c09f8ced23363322169c2d311c90b7669485ed1a690b4e16882d3000a027c40242d3813e0b7416988059ae6095c65b4541a19a32aa169c23305a6194432e8691059a0e3404f82dd067633648e391a305a20e2c1d2838f230a1a4c4c0896b12ea202440285410c6218b406285c90c66031c0f081e723be233c2b8853f02be34ea2a0c44b08c611942a0916701b637646e885031a6d15060b085411a750b76166869105a60e3404f918504660cbc2ee86290c62092c319844b08ca00a48bf91c723961a441c6832f07160e3c68880551b0a36ac15380db0d810b4e04f823305a21a4c32886910cb6067c0df81c3038e06e48e383a5070e137c18891c31b4e36b4169898112ea14f44b942d388b60b4c16e8d111a5a1304902c0eb239d470e349869114c2295c52a853d1b59468e15382a91add43de1d58010813f0b4404f86f9059a457c8c090f70642342c90c8d40a1ef027c16886f911ca43dc166918122be46bc11991c70d220e1c1c6838f0182071c318862d0c6617746858d6f242a35fc02a82a70d82468622d8d78a33f14f468f515f8d22070c191838ca1ef0b4437c82cd0d2206fc8bf838d0052005c1908cb1045209646ac4a9f81e645fa472c96b06a2259a0b6c35111c9028605680b322bd027e050809f059a460411991c102da005c8bf91c722e243dc54f8257153a32b46548049231b04f4653416d82da46348b8c05b038645c28c6c23302da45fc8e3809f059a46048e080a121ee2a7c12b8cad195204f40a28ca71986046c2558cbb197a0f9c66051578b8612ba87bccb3193f28546a14a9f859a0aa402b869103fa468422586310c5a172431990f723b505b604f82cd2302470405082a9046a015c11986930d2200a4011802b193e02b406081c70c6218b421285c90c6605b40df8093238e08a454e918d0d2625d44be9165081a2a5a0b6c02300561a4c060842500520aa411a805702da471c1148a9d12ea25f48b2840d153d327e01580230052027c166918123820284154823500ae08cc349869107160e3c1148a9d12ea25f4403916708961034318862d084a17243198a9f952e3632050c09f059a460415482330d22067c04e916d071a0e2c1888323071e46bc8a28029002e08a454e91a301411c766a781a31a310ea652683511459027e46f809f033e0aa402b82330d261a4464f8a8b12fa293454f8257153a05842a08cb3195607f48a282690052005c01580e501e61c7411690eb194e1f4c2e18cbf0d7232ec1d4803f0021327e46f819f228e08d432c8651193e467c8d791450052005c1148a9d22ad46be9038d050342341a8cfd14711be327c0cf82350cb2194466c91af0342467c65651af846a1964328919f195545b60cf8d430342068c6948cd91a19327e46f809f013a451c119916d230202d40618c9f238632cc12b9208993f08d432c86510bda327c8cfc25722af17848ab4c9f833e) (q (ReplayFast.packedGroup 6 0x6d40a1929b8c82355a94cc6930d222df41b38b42a41f06d412a929102b20ea405f80c1038249fc66481bf0cba194411a833f015a1c2c17e874103fa01b405986970d261a542f69297241e374a94bc2b524fe06d40cf805308be029c36b87d30e12090c2e581431a991d0634b869125261d04928929b1b211d0634b86911ad619046b692991ad11c2e0da8255252249fc66481bf0cba194411a833f0382067c06080bf0166014c348838f25020ad43859293252e356c6b58cd924c209d41788cd103ea18b403487411ada1a7c1ba5297836a070434b869124a2364494b929b8c82364c6c792998b261a7c2be8b82a52f49440cf80c1015a02fc34882fb0c5a0a4c6c98cd508be1a7c0349295814e0dd436c87bb0e7d4a4e6a192511a7d4a46068928f81aa3542385c2b524fe05641d481b50382067c06080bf00a61a4438587bb0e7e0dd40a18d5525171a7c92e8d56a4ff49fc945528da4a2361c06080ad017e02cc34b86930d2a0bf48ad86411b7617b46da920f8842483c212528b82b20ea40da81bf1992014c3488d071a26034415a928b074649ec12b839519d621ec1b588a699d733240da8d07037e344c1ca81c11a3e4a0c0cf80bf0d22029c8b386d304ee1f5c66c87231a1a0b9c132863319d62e82945ccc90382347c94181bf1a260ad40da8d0701a2067c06080bf0166014c3499285014e1b4c3eb86cb250e332c019922319d203cc0bc817d00fa109c2108d190856346a944ccc9036a341c06080b30d2600ac07280f3084a00446748d190812061c03e5287999206d4683818d029233a2942c06d00d234349308ccaa507116c68b527f836a06fc189927ea50306fc0da927f8286352293ec4c11b6549ee6cb83131a1d1c2e15781fd00da1a4436c870b014e090c2e486130c6245746f052798d220afc86646f1a3a21bc25accb5917391af600880a70d7a1ad293bc7870e3d49d632086289abb35746c1919180ea4642939c3230e7549c634881fd0e820dc41ba834b0d3e497c69e47418d221cf43a087d30f0e1c2436d8243014e172422f915d058218c2935d26b1a7949461009250a4df10946b3526d80b607142668134a4d70d2c6c9526984020a7a933c64121a149960789170a4c7190417e526180e20a2c138525f85824976320862ca3e347c4053525b808a0a3c1008228a4b31f6492bc6d5014d49566c1834b1b2d494e03a8d38a4a301d41448272a44704fc91151ad83fe46b218bc4d9062d33de09f8cf6a49f0d2c133524d96220d445e2524b88fa14cc28352478a663242922c691037e0afc1c5523f88f6125290fc06d04cd0ea604f919f075248fc9229247243d49261ab834f15912f9659a835117c9491e66480730cba194434a81b5228a466c00e923306720cfc69c829f01c20e7415e82fd0bce092a91fc3a9233e01cc90f81b5228a466c014923e87530ea490f417780e61a5c34982bd05ee02b406f817719df4514079819c8753467c66483a9248e34240398693036a05dc0c4813f19dd491e8cf809f248608a4922ccc90cba194401481ff22fe0cfa921c0730d2e1a4c00b8049008a05e40bd81b503390ea61d4921ea46348c456443a9a4520ea410b924186a62b221d4d19f00e6084c0da919b228a00a41d4923f8d2a0a8c150923d857609d2918c34f15b9487e04f921f068248c291dc7870db6029c91cc45108b63722402c0730d2605dc34b914501e6067403c8cc9100948c68cf8cc900e6027c34b86930cba194419c8a9f037e05dc0ce8079100b201467492238292341a90fd19f1992027c32e86510d22487c19c833b037e0b241c5521fa33e33248d5c4d90d1a0c5a8cfccab00ca48a2368c7870da1461e06a8d36a2b7037c14982f692470d44491515180e2037c14991f6a1a7463c6954d39840e0b0c13a493d927a2bfc0848904927b041c086893c8d7f1c7c00887870d7d33ae66486910182070431688979a3e1a7c69047e9857a092238ac7c70e291dee69b83ef1a651ce63dd86d889b31364683814f195113660a3814519590c5e68e8d530286330a04fc31709b20c5c04f869106d648e218bc69321a62f3444b83170e7234143f480f1026606dc0e28d3b0a6e1dec5eb47e9862e1ce4682809f16b2486434b86930d22196c67591511a7607143f48bd70ad613342588d3909e22eda3f4c8970fd22edc3ee81388fd31a5c8ad81970fd1456e0f287e8a2a31ce46758693179a434c04f8b59243214c429e853717862f5c3bd87dd03ca2edc3f4c10912451f7634b865b243d1dee34b85928e730c5c44d90d3013e2d6490c83630d261a446648739124605dc0bc80bf015a03040e081b5002e03cc68f83a31a0e33a434f81871a42332c31682f101251ce666483170d262f3486986970e7203cc0c491450382347c29b859317ad1ce618b8cc90d2e196c39c84b10d262f34869869109f213f45e1856b233d1ce65db8cc9062e33a40868ac889bb0af48a743179692027c189889716b2486491483171a5a349c26e839d244634ac1658249195607fc35bc2591a4913763bd8d22862f2d240958bc302421a4c5e690d30cb60c5c07991450382137427d8bd700ca14dc6624317862e33c435b8ced0286329a35bc89711361a4c5e690d30d2206d40bd8177005207941248bd7018614dc2b88d00862f2b245a4812b17861a5c32d8105021a) (ReplayFast.packedGroup 6 0x9d46a14d539a8a117c90e86b31a851bd63858d2301d601ac0cf80ad017e095c12a8d471a8a4a4c39d83971aa501860a181210e1602fc030929b0dea34bc9018d22a53706ec0e38d488deb03ac0358061071e35640a18121033e02b405f8691256a1bd412b8255251a480c1c38d471a8a4a4c6a9c31105fa4a44157929b08be473c25e868d1aa54a360cf80ad017e014c9038d971ac20bdc17e925122b6190494682771b0e336c6dd82af0192117c41b46f5817e04840a18061256a0e3c6ac80c101661a5c349865d0ca21a54370833f199e1bd415482af24f6361c13a9261005a336c2128db7088a36d4215850313b11bd690380eb00a64adc11f870d0f0e1d2495c8db50a061bd295cc0c101661a4c2128db3074e130422d83e4a56f030405f86910b9218c46dd927d8b9636ca37ac06b033e1bd48bcc35b02cd1f3e3ed87cf0c9d333e90380eb033e014c667823d0e1a1e1c371927d0259333e06080bf01661a5c349869505520abc6cb8d8704ea49840168cdb084a36dc2228db508562682370c0eb1ab2050c09080bf00a61a5c34986910d2a480c1c383110dc2353c281917905520abc6a28d4324c2333c6a88445085627628bcc05301d6067c94b870d0f0e1b8c09684c11a991b860cf80c1017e02cc34984251a9a00b42608275025a350c37082af22f245aa95acdb924063552030c38f1ab2050c090870b0cba19441b18313067e018429a92ad10624aca368c06b056a02fc05980530696057c6c8827504e249840fa827719ca08f4064803300f61b4438652b38d2226bc958c367133920c603582b5033e02b405f805304ae09546d08d6b05ee0bf4928915b0c8209dc6c88ce51bc237640fe834b0192114c4188266a55f07f41a5827704cd4ab60dd92999a9a245e1f78d508a6b34ec0dd8d2280c30c4c94c82b50242194432d853100c214d41b3853d09be2d0229ac70b0a6a130469945358d2214c409086510cb6137c5b9406186c60484385853103924a640cf869100d603ac29f836702be245c0ee8b830a6614d4030453f81d601ac0cf8691169a14fc29e806180c2473a6acc14302421c2c06080bf01661a4c32e86510d22196c6938d41240606ec19f8d751afe356494285031af610946bc84df005a130413a8d6f06962d041b48bc4a50b1a4c348929906ca0da45e84d59828635040dd8d7f234202fc09092031aea1974328833f0e16349c035819f018202cc02986930d224a146c0862d0c6635646b7827504e200b413b84251af6140c95582f11ae2034c15586c0a5571a4c3488b53180e0dac5ca4d59828635040dd8d7f017e04849018d750e16349c34986510d22196c1a58d5917422e5429e84df1725356605f8121028635049018d750562030434892851b0218b431981bb1afe46840ed8d591ae24aa61ce8d729ab31c2c693806b033e02b4059805301a61b0413b827d04f2334c8fb8d58a50b050c6a081bb1afe02fc09092031aea1974328833f0e16349c348865b0d3e4a146b7834b169a04ac26f8bc4a50b050c6a081bb1afe02fc09092031aea1a7c15c91a10e16349c035819f018202cc02986930d2209d4138802d040209dc2128d591af6140c6038d73073a35c40699284a54f0fbc6bc52a588a23722950c04902294a7e1a58370a40f02fc05981f503fa481a94ec3ef1b654a1e6d9923b87de36da907c033241d488e2e48630a41f060403d4ced9b2649446b648b587de35f2385c1b50e1648ec943923b036a07046649253241e22d491c8cec916b1a5c328865b00da350c6c584c109be164c6c7857d116933b6929923b036a33b40a18d4299db48ec0da81bf1992067c05980530d264a7c91181431a924a8467682b1006603cc05381790da605f43eb86cb00f609dc13f929d1a7d4a8e15882a71b2d4a86667818d19d94a7e0da9290a53b07fc9218228a5130ac46d9520fa47606d40e0920ea50f050c6a0528584b2459a941c2b91b254a061ca82e69ac7030405986931ace10941d68d62a353494c8a78d5a84a3030405f80b901661a4c6da84251b6600b41d384c12352094293fc1431a9d453e05f80b9229d456618880bf0172456291dc70b02b20ea46648d0b24a6343493f8d190bda48ea93fc0c101661a4c2128d171a2b0eb41f58d14a47734848eec0c1017e1a44675c5dd0c611c2e0ac83a9036a07040df8cc9033e030405f80b300a61a4c32e86510d2208d419f927f0e16341c6898d1f01a20ad49418ceb250a4a1c0538ccb0da61b5436b80330fae1f643e986cb0d6a1c248ee82551a12494468681fd2512090c0bc85c902fa18c403d8d2104ca1a7c5a651dd817e02cc8b5823d23ba3432675ccc9037e1c2c68982b5036a341c068927f0cba194411a833f02b20ea402983a31a1e095c1ca887119d51c2e0da870b247603448e08d44a4771c2c0da923b04ae050c6a2523ba4fe06d40e08cc9033e014c94082b52446050c6768d55031a333c034929724761c3294bc0bf016645ac11e928ba3ba350a385c1b503821c2c907c1431aa91d0622f915c8e171c2c940927f199206fc32e8651046a0cfc34881430e8226ba8e6d1cd04811d060da80c1017e1a44945470b82b20ea40df82550e161d049468d608e8302fc056870b05fa06d412a929124fe33240df865d0ca208d419f81c10e8201b40fe929d241e4a5c8ad8d6aa53b)))) (q (q (ReplayFast.packedGroup 6 0x9d401681f5084a1b440378d349b13471c69481fd0da1357e22d8d32999b356c4e980c1017e1a4437186310b92150c0db819f00a601ac6668d5f251e1b4422d8d4c9abf02fc05981f503fa4ada6aec45108ae3742666c0d100d6356c03089d301821a4405f86e30c5a18cc0cf805323ee357466680a7072a458c1734d5d817e02cc22d8d9b072a1c9c0fa81fd04ea362a6adc257199b1b8c8fb8d9b07de367a5a6c34b178d01864e980c1017e1a4437186310b92150c0db81c30c3201840cf8053246a35249038db900d6034491c86d104ae2d324e9c6e30a86070c4e982b505522d368fb8d9693a71b8c2a181c31aea0aac8fb8d708dc7150c0e186e3114f229c15b82b91ae9229e6c082b51b751b8e2a181b70dc6355c0a78daf0d1a377a438c3eb1b891b8e37185430386186438588711afe36e469d88a71b220d2c4e9845d1b99274e4538d9103fa1c2c69d806b033e030405980530d26029c36a87d90e3609b42f689539ba610946e683ad07d6370a453c70b1a7601ac0cf80c1017e02cc029869304ea00b40fa8201084a35ac6e9825508b21b442e58dcc90e31b8c2a181b703861a4c3488953074621c44538b4d13a635046ba8d7b1ae21a7c66649d3817e356c4e9825704aa35726adc1c3036e0e8c05f80b30d261a440fa81f7240e09d46ae869f1a863634666c3950a06301a4e9c45f033e014c03580a70dae1f4c38481c3036e0e8c368823d0b960c446d9869f199a274c6a785032509333634f89d3072a333494249d380d6117c3498691180e274c666c5031b39229e2a181c3036e0e8c22f870b033e02fc05986911a4e34bc6918d2b1a521a7c12b839504ea229c0fa89d290e3150c0e181b712a60e8c22f870b033e01b44388d271a5e348c69581fd04ae0e544e9495388be1b8c38580c101661a4c4a983a91a4e333416e84251a6635661d68d5387d634c2666c70b033e02fc059805304ea498492881f5199a3494034825523f61b424a9c45f0dc6150c0db81c3033e02fc05c80b300a601ac05386d70db21f4c3dd87090f0a21c45a689531a8235246a78d4325261a7c281827504aa1524014929709720c4409b495388be1b8c0cf805300d6029c4388b4d0db21eec3c286d30fae1b2c2a181c3017e02cc6a9869f12a6140c6c6827124c209dc9078ce09aa701ac05f80b31b0e09c49308277241e336a4a9c543036e067c2a3857d1b1e1c2c05f86970d261a449308199039e254a66ac34717a1333e34986911b0e363434f8503190d2d3606080bf01661a4c212802d075a09d46c483eb1b1521c632c86510bc2150c0db92990c32150c0db86970b26070c34892870d3e0d2c5f18bdb0afa20c66e4873d8b9635f2371c543036e4a42368d16f047d18660e2854380c2346c1f78d168a7f1a4492e42e5817e02cc0fa81fd04ea3432030c65d0ca204840a18d5900c20b941b18313067e186441888710a860324956831306c6048438581c90da203ac18982b5018202fc05980530d2214fc1a586e1048208f42e481f503ee18c413a8d5d1ab6364c66a869f22a2076c5ae46e1833e1a4c38687090f0e1f4c371873d025a0dd429c853d2556077c5ba45438626186441880eb00d60ad41b181210e16067c02992ad03921b4437081f7047a1c3438487870fa61b6c371873d014e04b42a18374921b11746a646d186c61c2c0e48dad1b420e7495586d1167521c60a18d5900c20b9418981210cba19441b1833f0c3220c415a805301a621c448692ad1bc201ac15a8b4d1b220d2c4ce4b4d833e030405f80b30d2609d4138802d04ee10948b384591ba5243602982b5062618640698871106201ac385819f017e02cc29f890d0d3e117c94a490da2c249ac13b827090e3030405f86910c6218b42e486330deb1bd41204831856a1c2c0cf80c1017e02cc3488535242a1c1438487d70fa61c8c39e83750d3e34f4316863323ee34ac06982e68c330c4c15a870b033e0304029825704aa186469185351a5a34ac692839d24a2461c43892711a51186612a825706260ad40cf80c1017e014c348806b10623514948929303fa0d2c5a683710e7a1cfc3e987bb0e12186412192231aad20c612a825706260ad40dd86e1106236b41ce8da08dc302fc348853f06963574370839d25562d740af8537121a07745aa46e19b0a49446af453f8d2614fc5a142e59ab2050c090870b017e4a6c95a86e11a9234bc03582e504ae09546d28d97073a4a32172c70b0dc234bc0a18d491ab2481c090865d0ca20cfc05f929b256a01840298ccf1b4a0b946a98dbb23ee49ec0698726a3ef030434880bf24b9354e3858d2f00d6481c090819f017e014c34982b708be274c93d927d047e1c343c386db0e92029c95c80c91b6a336c2819261180617b46c349d3856e014c06980a70da61b5c3eb87d30e461c24173823f0c66181c2e489d285cb1c2c697806b240e067c05680bf0166014c0ed839d24f6034c15487271b76117c8b3827704e2361c172827919b647dc6b047278552030405f86910c6218b42e48633047e1bd687a82e68dc302fc090814325364ad40308d590e16030434892031a461bd4370872705520abc15b8d451a86355c11982f10c591c9e3858d2300d6067c06080bf0166014c3488d47072e35140698d531aae18c431685c90c660b9c39387d30e1208fc8ed928aa56f) (q (ReplayFast.packedGroup 6 0x225e8e386930d2233745e8816b01d6225a66ed26b069634346c8869f0982152260ec17d0e16018492991c7121a067c02989d312a6029c1b88183037606dc36c87bb0e7e1b543ec871b0dde0c9405c815f1ab233746a58d5f183a361413b8d629b0b030405680b30d2e1a4c34a80930132006c0238425087d307632d865109be1a4460e8ce70692332a6afd25312a6454426e8c1d19ce0c4434f83769a97196c32884df0d2201e40c28c1d1a060d246744cdd817202fc0cf80610e16494c8e38325121a274c4a98053014e0dc40c181b7037635641f586d50fb21c6c1b180c101661a5c3498695142a36946af8d851ac609dc0508cdd1a9611126b1c70b00c2494c8e3826704d607e46b685ed1ac5369605c80bf00c20c941b1925306e2060c0db8a15015a1a5403c82a11b4a077c17b4da586e2060c0db81bb07d6196c32884df07e20fbc6eb8dbf095613fa6acc65b0ca2137c3488d931a1a0d246c84a158cba19440ff84dd04960ce42f390d086e3274c38580c101661a4c50a8d590849060e6d281830e16018492991c7121a067c02989d312a6029c36c87bb0e7e1b543ec871b0dde0c9405680bf01720d2c0b2800b04ce09dc1b885e705f537166a1817f19e536960308d97a4a6245e1f78d8e8307060c48b4d85818202b4059869308420254670850319c9357e025804307d633726a5c3ad08490dc612782f706220e3c1b84d01871e0bda60ecd1f1a023394075818502c9306e32d85310ca2137c349869117a22f1428184c11a31285603092530e1627461d482dd85ba34f24a9c2b1250524364e9872788ba113c6ed46b7a53636e40dc8d5487234694688432580c20c941c88d9723ba00121c8c061064a0e448da91dd1b450e4619283911b35103e2f6826d04d6002c1b08164801b0ac41a5800d001e05ac207826c87231c2c0309253238e0c946c182b1033e014c05386d90f761cfc38583251a5601849298d830696067c06080bf017202cc8ee8da30722351435b8da1038a050c68746b7a4a6360c158834b0d261a4434f8bd106ee140c1888d9d084a14d6016824887231944348865b036e06ec68784df1b420d26260869f17890c9603091dd064a1c2c0309253238e067c02980050c320e4494d8d491a5e36ec6c38db9036e243468980a701d61b5412887d90a061bbc1a4816a87230e440309253000a1864192870b0d22274448685351a46350c1d1834b17422e742f689528a6b06ec1928061000a494c30c839113a21c2c8e3819f00a6029c36986d90fae1eec391873f0d6e1a7c29a8d9106960dc4188914f0e4e35aa35bc70b00c2494c8e380050c32067c02980a70db21eec39f81b707220dcc35b8d0d0696341235bc70b00c2494c8e380050c32067c02980a70db21eec39f839106ea0c441b986d30fae1c8c0db832513a21a5435b91a9229e096414e82e10d7604fc4728cf28d6f1c2c0309253238e067c1a583a904ca453c35b91c893a31c2c0309253238e067c0298d571b2649ac0dd8de122ba029c36986d90fae1eec391873f06e24564393c25904f20b821c8c0530e160184192800524a618641c8872692a7030405986930d3e254c0dd8d4f084a35341d683eb1a95254e06080b30d26254a486c90d08be11740dd8dcc8e4f494c8e3819f253635246978db9036e48e468980a701d61b543ec86ef04a2140c8bc4251833e48e405386d70fa61d1c12883111b661b8e26091ce8c1f01849298d870e16471c06080b300a61a4c01b81f9002209a41d385ed24490c960309253018202fc05986930d221a540e58d5f0c5a00141d18a1513a2183c1ca82df1b76361c6d28325005a07fc212829d1b6a17b44be432580c202fc05c8249064a370a307cd5f00c2030434880bf0c5a00140e583a3142a274492986190e161a54371860f1a7a364c393829d03fe018405f80b9049236bc19281431a41183e385806124a6471c0cf80c1017e02e405980530d26183c8b38259183609248d49219005a07fc2f6926e98371c2c0309253238e067c029860f014e1b643dd873f03960c441ba83710c12467c1a58d85064a46aa371c70b00c2494c8e3819f00a636ec30786e322cd183e348860b0c1e30724e8c0c10d2202fc31682db05b2306c4e88dba98370b6416d89b105b20b6c0608691017e18b4385806124a627449354a15839601840608691017e357c31680050746494c6e29161183e2e7c60d82651b26361c34f8d91038a28528b0d253072a0b548db8d869b8b018492980c10d2202fc6af862d000a18640e583a30e16067c0298dc5238e1a443608c1f173e306c30a926b1b7537161ca8dbb23a60e54385806124a6471c0cf805322ca1b8e12c86e31b87050c6894d5f8d2a274c3224d5ba3d2373c22a8dd4999b36e40e28d1293a747740304727872a0d2c52046e39ac23694192914e8c334a8c1558d868a87029c8b286d30fae1c8c9408d8704f23582030c70b033e030405f80b300a61a5c34886190a86070c0db86e30c5a18cc4e980611a4e35046ba8d7f234201ac0688727074635c41ca86c104ee09c46b785931afa0d2c2be8b968e4f47dc3714061817e1b8c2a181b70c3202cc0298061199a35540688d5b23ee36841ca872703ea07f413a8d90999b274c06080bf0d221b8c31885c90a8606dc385819f0166014c3498d5b199a348c0688d5f1b12) (ReplayFast.packedGroup 6 0x43d48b54183830633366ec83ef1b99150e029845b23ce150a635c0d30192335a2a1c0530e120fac6bb8d9903fa095c11f453584f6099a0c1c53505960b0415280c3016a140c0d6806b0d26060c2a1890d884a0eb44868c6787de0fd46de490d942a372244bc1fd0d6f095c368454380a61a446e88d9d1af6035422881fd04ae029c36886d30b921f5c31387230c6609ec17141838a6a0b1c0c145358a8614d403086970d261a4434a86b7121a18b4318889700ee1084212802d0042006c1d680c50892022406f85e3045a319c60dc3ef142b0fac6df48978d22243431885430a0636d444b86b913a71774901927e921b14d42a186b70a0606b403580610d2e1944348865b0896118c6e38db5112e37441c684df0d72306c06a831101d6130429b91cf177e0a9c2c9918f1b391ade28181ad00d61a4435b862d121a1c2c48b490d80c21a446da8dd11b1a0e2c06a845100ea34e41388d7b05e2367412b921c8d6f01ac0ac8697016e112c2318db51ba2363406a8d3904ea35ec1008d6704aa48746ce9261231e33846a78199030223522a1c54306c6018434b86930d221a544e982630562243403b8463084210943168631005a008400d83ad0c66031422480c701ba022406f85dd0bc608b450a86b68a87016c1b181ad00d6018402986970d261a4434a89d304c60ac4486807708c6108421280c50c5a18c4016801b075a031c319844901ba022406f85dd0bc608b450a8dc91af235346cd845104ae150a50ac1ad00d6014c22d83ef1ad235f46a88d9f04aa150a486c5031219274e281890d0e16060e0c18d8a921b02846e3453582c2058c4868535142a0b344e98db8942b347c4e98db9028635548c08dac8a6b14d450a82cd250d285634a8a1500ee1a4c23184210d2e10941d6844900360084016870b0a6a0184348862d0c62031404480df0bc608b448b8c6707de35a46db8c1d1b3d319e6d98d651b36307613c82d2922f245c6c54a158a6a140c48686b91b6a0b340a18d4f230236a2486c16302c224344e98db9059a457c6d649d380d60d2c6c880751a720b1c38582751afe374c0fa8201056a35ac01b8dd900a6035422680a70daa1f6435a90f71b99243602d8535121a36cc16680610d220e2c8af85030d2e1a4c34a889700ee118c2108425018a18b41d682f522961122486c535121a0b3491d490d8d2a140c44b80770d26118c2108697084a0eb4224805b00c2031406f83ef1b6e457c8a548979b6a0b348af8da88a6b140c1a585351b16371c385c075058e09d4016869308c6109229ac34b03050d261638d8e8307140c34980a100ee118c212802d07de363c163827481430fbc6e840618e16028406a8d3700c2028406a8dc882b737842608d2080c3274c32d815b037619440db84df0372028406a806124a6363c68d8db70696376c6ec86910691056e94880a18e16028469980a10e16018492991c7033e014c29a815b036e06e40dd86170306029c36a87d90dde345c6c58db301d60d2c0b5453581421c2c0309253238e067c06080bf017202cc029815b037206ec6d986170306029c36c87bb0e7e274c29a46b99a3e140c68c4535a4a6362c1a586931b9e3734281869f1b8e0ddc21283110a69056e0ad81c501421ade6a681431a2d185e94492531b15105e6e784531b910e462268dda86e31f4c35c432592a631aa0adc15b064a018438581c9234a02846d3415b80c202840c192531b161c2c8e3819f00a6070c6d9834b0562029c0ad86d50fb21bbc38d89d302ca002c13382771b9a1c2c0309253238e067c02980a70db21eec39f80a1064a02b405f8dcf0d3e34041b94183a54a37320adc06124a602846c581c31b660ac438591c7033e014c05386d90f761cfc4e98dcd1b660ac41a58dcf0d3e0dcc0e68d4c81430dc40c189d300c2494c34986b702b628545e680a1038e361c6dd88970bda36d2050c6b7142a105c48689d30e16018492991c7033e014c30b80a70722028407583ef1a35285620b8183142a071c6e1929a942b285435bc4170306274c03092530d26194432d81cb037206ec35b8d871b76225c68984df098236d42f6850318cd056e0ad8417030624344e9870b00c2494c8e3819f00a630741c880a7199a185e34986510d22196c26f8617228d0e4620b8183064a1c2c0309253238e067c36a87d90dde059c07583911a2533360e38c6b9b0e0acc6dd4c1d8306285429881c72536050c6664a15882e0c94030870b039246946a38143082e030405986931a3e140c68c8d150849105e0c1890d13a61c2c0309253238e067c0298121038633346c38dbb0566029c36a87d90eae225c20b8db4912f060c06080b30d261094128c3eb075a36c20adc18313a61c2c0309253238e014c34986510cb6057c0ad80a1039606dc0dc81bb0d6e344c26f8d871b7613041598c670bda094230bc2b31a1a36442608c670c2e31aa050c0a103860c9403091a50c1f351c0a18d10814305f40c1890d13a60c94385806124a6471c0cf80531b0e36ec6a482b302fe06040538cf919b61b548a880a10fb2358413b86b50e36183a0c1c90d13a60c94385806124a6471c0cf80bf0172014c1b18953014e1b5436c87d90f761bbc38d878506e2060c0db81bb112e307466e81651ab2002c07480eb04ce33a413b8a1511ca342413f8cca99bb0184929834b122d))) (q (ReplayFast.packedGroup 6 0x366c12b896104ee09cc01481f5047a0c4418981331a2d258615c82e30c6a372245ac07504e209d413b81f504021b4c3eb87230dfa0ae46cd8d6504ae00dc110835705c1227603a82b900d606ac02980a70dae1f4c384874700c222d46bd92011b3a095c11f824103ea003c188831304ea0f9468c80bb113922d603588b503070eac03a8053014e1b5c3e9874700c21a4c34885cb07de0f9425c8575018609d46cf81f50d6d057603a806b00a6029c15d925104a209c413a827703ea05746e386d50fb21ad436987d70d9601ac0298d6519be00dc0c1415d80d6014c05386d50fb21ad436987d70d96258401b8cd11af6334c1d5815c99a3014c2e582550da1258636a87d90d6a1b4c3eb86cb00d6014c6b38cd1075600cc0aec15d00f50d26040834912c1356636b87d30e12364c03a8d391b020d8c453806100a633b415d825503ee09d411e801f00520c4418981331a410d263488465069233ae1658cea8693258c68083491a9b344c6e38d15889a3722689c455089e3742680c2ab056a35c21a4c96308ca06ac03580530d22029c36b87d30e8e1c241a48d8b199b319c163922298cf014c6bc8d8b1b3601d4163827504ae07d411f43498d261a4403084650aea12e402980a107560f942e483ef069218c24b1c69112bb119492f483181d60c4c8e74081810233323a0cd7f1bc219643288dcd080f17841b9c5cb17bd094615d92608307258c03d840702bb057400840818102060c12883730e8200149434741830602041288373057a344c26ecdb706ef46946d54373835a01ac1a58377057a34041bb82bd05621d0402980a712c21b6434f87bb0e7e0dca1bbc37701aa376c34f869100be270a1bbc2b104c61d0402980a70db21eec39f837712c21a7c1b9c37310621a4434a864509ba367a418c6910d2a19145f486350a870fbc6cd44dd97d20b7c4e143778e82014c05386db0f0e1ef436c87bb0e7e01744b0869f06ee0dcc188838f0a86017434a861b0c660bf406f84dd05420be22a1c5c9049d119e05882fc84a30204233818304a220c42a180d301aa36dc15f8d9e8a87060c233808104a220c48a380770d26030c21283ad054a1d040d6806b12ba0afc68a85430b961be24aec95d1b6520c603b8693018610941d682a50ca219642f08741035a01ac0298691069620c405380d51b92376c34f873d17c520c615286510cb217840d686910db21eec39f88710d3e0ddc5f18c67138608ec6be425184a220c46a5c0d101a603546db8d9f19bb463c6a848318102060c128914705661d040d6806b00a6029c36b87d319ba20c468a46f98df235ca418c70907de20c268ad1471b6635e43598d9a99bb060c3a0806b035a020412891470566014c05386d70fa61c2466e8d1380c21a441f78ce19b660e2c1cb8da699bb3724418c2b300c2014c3488d7d1b6e07f42e5838d0622090a128c1830ca219642f08081035a01ac348834b0562258434f8be304a2035441842518d3e1d0402980a70db21eec39f825106ed336e1d680df0891094634f86910ca219642f08be304a2172c45a42518d2209446bc49619b9e1bce1f78dda84a308ec4e1408183060184348808104a2494c6c382c9071a0014197918f193d0946040846700ee1a4c48b86f301860b1421282511b6525761f58db08de7245c0c1914708ce018434886f312ba229c15682b7071635c41cb8d7292bb1a4c03b8275005a108c213827104ee194432c85e10e8206b403580530d2a029c36987d70d961d8c4b18cdd08724984048864512c214dc4ae91eb08ea20c24aec6090c1a47b40af895c8103259423380770d2602040618425005a336c15d8ce104e5340606980d51b3d33860c186510d26119c32c85e100ee10941d6842110e21a7c4b0c6970d221a542248645012225840af8be717c6181c5f449618d222582438c8711b9d336e0c18cdb1b250206379808112cb494c6cb8d8a8de7034c06480d51b1e367c9308ce28103060c1b188a70ca21a4c23386590bc201dc3a081ad00d6014c3488695014e1b4c3eb86cb0de61a7c66d827104ea09dc0168423084e02040af8be717c6181c5f4864524c233744b1c03300fd0206213827700a6029c36987d70d96194432c85e10d221a540408cdd24c20244322896192ca258c303896099bb338c1f78cde99b71a7c0c186510cb217843488d8b1ade172c1a38be28de701dc03586931b2609c413a8277005a08042118d6d084e1bcc01b807f19cd227625c813888cf060c2818dd50e8206b40358dd101aa119c44e8d8d19b636d416482bf1af63674359c2570d65336e2818dd11baa1a4434a834b0d3e336c15e8d0099b7140c6ea869f0696196432886910bc248045f1489d9ba237543488695058a0aec6da86451b3a1a7c31a834717d1119e2818dd101aa060c6ea8741035a01ac03080530d22119c66e8d8d0566029c36a86d70db21f643e987bb0e361c2439f8cdb00ba22746da838d000a0cbc8c7927f0d7122766e88dd50d221a541a5869f113a031467080e11a0319146ce863517d133866e886970d22164c6a7857d17b5336e15980610d2235ec6708db5071a0e2c1888cda99c335ec0fe82b3035a01ac1a5869f04ce0d641b94cdd80a601d469c82751af607d410082b71ace095490086d088cf060c2334cdb80a645ac12b8da9072e367266bc25705ce) (q (ReplayFast.packedGroup 6 0x346c25c864109ba434419b81388b9b1a44395400380064a72006c7d90ead000e001844b089e114c1368dce80070034001826d114e1a4c34880610aea12e41f78d790e4e345c26683f91b95105603b84208007003423288a7254e01ac0d58053014e1b543ec87570e361b4c3eb86cb08c2030c05b806307de17346e38b4d082a10442f68003175900361f7800d1b65322e2288dcc801b00341f7806300c209b4460c6930cb219443488dcd1b9e178434f8c8717a2322c4608607069632346c58d61857601d41388d5f85e603126a5c0e103d500361f78db307de018c029800d1a95335634f8cd48a931a7c2a44d4b80c61a4c3488dcd1af2373c34f8bd10696362c9288d6504aa27f2006c1ab0896030c05b806b08c6371c6bc82b5014e1b4c36a87d70fb21b2c377871b0eae2d342088003001a2eb66c5825104e2337c13b807e969b0ad405880b700d6109c214842b1b7a337c12880471b164abc04b4a139ade0944669474b8d2e164c03186931bc2355c6ac857d16991cae2e4927489bb02f409a80818356030c05b806b00520394078827502d6059c1a58dc480c7018c6a5808109ba3722040ca130e961bcc04080050e5502060318a1301021a4c34880610aea13743a586f3228e114c92984b900d60af4395838d231e0c441978d151b16345c15992048e971374040806114261d2c8a3872b175a283e34a86450cb219443488d791b36178412b8635141d2eb634986910ae215d434b865d0ca20afc8c7838b071a165c1cb84cd06751d2e26e8a1304da1d2c6cd8a15855235e23a5ca1304da137439586f580c2014c34882cd07160e343168631071e0c4431985c91b3635e412b86f48e5713740318db289bb284c03184dd07de1cac37980051b6d1cae1f784dd1426020403580530e56451c22e873d142a1d1c3e986d7014e058432886590bc21a546be86450b962eaa395c3ef09ba1a4c509874b0e5611541f580a100ee10941d68dbe8e9735f41548d9e8e570fbc26e80810d261a440308a130aea12e403180531b6e0b341c5862d0c620e3c31985c9175a35f46cf83e504ae1d2c17387430e552eb61d383ab19a2374226ec063175a0fbc26e4d1582b21a440d091af1a92344e197838c99d7494c6c74cdd81be25925d6ca1300c60204035805304da451c22e83ef175a1cf43a387d30dae029c0d08ce119ba3522670d18f1b6d1cf639e83a707560284668c69317c301dc2124bad856e35f239ec45d0d261a4403085750972014c39e83e49427018c04086590ca21a4434a8465228e2eb46d98dc917c2366c32280050c6a35e42f08257141f283c5098611142d2f8603086910186018c6708bad80c6020423291470cb21944348869507de36dc5d68d9f0c8a00146be85e10b96095c5068a0f0c1228425d6c0610d22030c03183ef1b6e0e2c1cb8daa975747b45f04a15855a0adc6b8415d8d2e1a5403c842b088a1a445d68bb10c222eaa031c15d01aa018c6e449bf8626101e2f68b4880c702040ae80d101920354671807101a6367c4b0834b018e0184349869100c615c44b284070842354421c858b1139259602e82bd0189018e040846100c5101e1368dd11bb617b4203496199c609446c7495d9b260944673406382ba035406480d301020d246e88d9f19c609446c7834b0bda018c4df440f8dde1c6c20744078cb219442038d7c921b1a442298ceb1b9d22d603b869308c210941d68a14913b0fc41f58dc082bb1a4c040815d08c201dc486483180ee1a4c21283ad0042108434a82bd018a037c0f9415d82ba344c6e3815d1a263452167c395173909b6348925e82bb057415881ab00d6014c05386d50fb21bbc38d82cf04da103c6e3426d859e02042e68dcf0de609b46e346f38d2233aa29fc2bd0a7d09b634980810d2201842e685710aee0574158806b0356014c05386d50fb21c6c36987d70ec60d2c6bc81fd04da102c6e786f30f5e189c31990dd1b911ebe02985c90da2095c6cd46f385821bca393c1ab00d620c2379c5cd0a7e373a2e6c4651b9d105e1b08266859f0b3c0ae82b100d606ac02980a70daa1f6438d86ef0142103e1a582b1035601ac20742cf81021a4416784171baa11946754417913a0b2c37942cf8e4e0574158806b0356014c05386d70fa61c2436a87d90e360d2c04085310d220b3c6bd8d9d03fa095c13691db0b3e17bc2e687af0fb61f8435089c2859f0574158806b0356014c05386d70fa61d1c36a87d90e361bbc36987d70e46098c1b1808100c21a4c348800d07de0d2420b85750ae20b3c25c83e507e2172431386331afa367c6eb82570b164a046a8489d82ba0ac403581ab00a6029c36b87d30e8e1b543ec871b0dde020400683ef082d1c9e04086910e4e25746ea472782ba0ac403581ab00a6029c36b87d30e8e1b543ec871b0dde020400683ef082e0b046ed441780c2014c3498691069215d425c83e50b9218c46ed434988ca376a0aec1ab010201ac0ae834910e21c2c393841690e3362c2278d8e86931a4c348806108c215d425c8077084a0eb41d38021005a0d8c02989171a721c2c13a88a70576029c36b87d30e8e21c41a489611af10d2602983e507d6172c6bb415d869247a44b28349057206ac040891702ba22740d5806b1af20ae402980a7116a02ec4b0c0750dae1f4c38486d30fae1c8c15c806100a6) (ReplayFast.packedGroup 6 0x9b2438c00300c2034406480d51aa2338c8cd8d368e7b000c05b80610d261cf41f78d37199205ec68d80f30f5f04fc67f473d80061c1603086930dc734cc66486db82f6345c079813f19f514d606f80e10339017e0d781b31a3e332469d40038006034c06a8d9f00be000c068873c80c735d48a386930cb219442f08db30b96320a02fc00301aa032406980630d26367c6db8961069626e402f800286ef014c66b40a5872a2e52001c0a51b92000c052845508b6374445a8dd882d34a1495540efa36a368a076c70b1a99000e001806301da05a41bb9147000a03bc34986590ca21a444fe89f90c2217844fb437782d203b405280610d220b341c68377054e14d4188806b1afa0cbc3798d1b1b92183c07581a90dc514d60768377054e01843488169059a0e34188838b071e0294035805304ae45ac38687050f0e1f5c36d8723014e0b9c0d686330c1e18b21bbc169059a03b405280610d220e34188838b071e014c6c780751a7208cc13a8d7d04ee07d412b82a9233105a60528db706ee05a4052800300c60d2c348869317a22f3434a86451186376a1bbc37724a602946c74169814a14d4035805301da000c1bb92530c32029c36a87d90e361bbc6758db7014a018c0358693069622240b58169001603a40be826704ee09f413c8cff19c635a437980490162024a1bbc377014a37223a5c075014e1b4c3eb872311821b4418881f5250a09cc13b82e086ef02941bb800300c6194432c85e10d261a4434a8d7d0c8a376c2e58a9b190914d60d58db686ef0ddc07680a500c61a4c6be85351b6d0dde07680a51afa363c6db82b500ea0b1c13a8271035607d413b874a81db02940018d9e814b000c076844b014a113c2298dcf121a1bd46cd8453089e11346e780630d2635e46d98dc704ae1c2c1bb88708df30d2c1898b428a6b095c1bb40ef84ae1be2076c3ef000603b40778005141e451a077c0ef07de14d46d9925300061a54076864507de018c3498dcf1b1618d41a58bce8a6b03bc001869501da19141f780630a691d2e0358053014e1b5c3e9870900c6095c8b3823d06224a122a1c6930d2218d434f8c8c8a6b19643288dcf0bc21d2a077c0030a8503b61f780610d2203b4166838d01de0c846d340ef8006366c0778a150de903be0308691059a0e34188806b00a611946bc8dcd04ae0aa40d6921d014e23b46c540ed87de000c031806b00a6322c07692530de618642328b4d1b66362c053834b0daa1f64377871b02d6002c29a40ed87de351c1f78db307de322c302800300c601ac02986930d220aac05386d50fb21bbc633834b179a2f440b5800b01de03b43d78bcb0b3e19a42e787cf8f9e1e923d7c7af1af1319e001806b00a60fbc64582ab014e1b5c3e9870918ce362c3488ccc98cf000c031806b00a61a4405b80c308ca2d346bc8db3056a095c05386d30dae1f5c3e987230e12319c2e486290c6645941738277250a09c4188916b1b15319e6bc805323b6319a645c0031b352a6e54d8c828e9718d43a54c898d3e172c64348c38c122f3a418cda10982343a3a5c6930d223234644861119091bf68d182af1ae114fe2e491c286ef0d2c4dc400380c2000c1bb853f1b9214fc225845508b61a4c3488dd91ba220c42b8453f88961a4c348844f089a322c2b888311b8d0dde00182bd00c214fc1bb81ab19c2345220bc6930d220d2c34f8bd086ef14fc0018377082d0036053800d0da9183e2328dd8882f14fc001925300c6014c0358db7082e363a29fc003057a018429f81ab1a2a463c94e453f8a7e000c0308691057a0e3419791a5231e183a29fc6fd00060fbc29f86f31b66494c03180610d261a446e685711b9e20c46c5834b179a185e2f68dc68a7f01ac029800307de185c053853f0e9636ca29fc6fd0a7e000a3a5c6fd00060af4929805d00c6056403086930d221d2c07080c51112230c34f926a8e971b643dd87850a62000c92980630d261a443a5869f17a2151c1a5857d1a851bf60018cd5234a1bf26a3c1ab1b6533561f78db30006494c6a383ef00c61a4c6e78cd51b160d2c5e685ed1b9a11846e34cd58d261a4466a4d478006494c031806b00a611945a683ef1b66362c20bc34b0562029c36a87d90dde1c6c0b4816b0016105a5a6c1ab035a36e248bc39d24c51cf60308691057e0e2c1cb918f1a8d000e030869100060afc1c583970e7a36aa460d1cd014d1cf600182bf00c21a441c583970dfb0fbc6d34003800636dc00186fd089609b46e4845d1bb51bf637e8003118206ac035805304da229c05386d70fa61d1c6ed873d1b91230603186930cb2194434880b70186119423083491b9235f46e885e10b96320c5e58c870bda0d9c30489171802321445ec2f104e11bf60018d7d035601ac02986fd04da229c05388a700c6018434986590ca21a442f088c1169a172c45e8c831796321c1a5869f0c1236446b08c84969b1b543ec871b0dde06ac031806b1ab11bf60d5800300c601ac02986930d2202dc0618b4d114e029c36987d70d961bf46ec8d7d1bb61a7c5e8834b1b1e2584928827504e200cc6b48019005207d413b8255044201ec083817d022a33fa6accd59069607f45d6c41702d12d3606180bd0356000c031806b00c2014c32e865108c637446ec8d7d1b920eac15a80a70daa1b5c3ec87d30dde1d1c2e691d507ca))))) (q (q (q (ReplayFast.packedGroup 6 0x34c06880010006434c691436f80020184349865d0ca21a441b782a507160e342108073199205ec901833b00520e5c13a86fd193d108600080610d220a941c580031a4e0aa49048d2a86df0004030869306de01cc0bd8029238a108417180030752014c3488475228e028422e8459242e184c30586151b16095c4e18265152d11d6210844b06de000466482e30d220b3431886f508aa274c68c442186de00041c882c5084201b40378d8c8843000c1d482e300020dbc1c882c5059a02848a387af0bda1acc6bd439180c23324000920310090dbe17180031a5634d4693836f089a34da1b7c257000634d4037800100c2014c34880a7243a1b5c4a98d290fa60b3438491fd07190b8e000800300c219743288691057e0e2c1c68397245a0cea000c003000248d4697869300e601840bd80f3027e33e20c1c4650de50006210800300c21a4c34880010306494c30c834905c61a4c03b800300c2014c32886910d2a196c1b78dcf1b3634cc6c580d3199205ec036802b084a108c2258461084e029c6e486451b9a137c36986350a861a7c3eb8c790ec614cc23a436f8d2601dc382434988c61bca171c05f08c215d466888b5075a3324266889d1a65060e349800100ee000c03086e3000200d4349807700c2197432886910cb61dec664817b067e00ac21283ef08c2346c6be8ddb1bb2137c189869f09822dca01ac00300c2118c668802b075a451469883eb1a65000601a8dc70bc6000401a80030752494c6e785ed1b15000601a8a15199200040d78d16800300d450a869300e601840bd80f31992319c2f188a7084200d450a8cc90cba194419f81830002090622c839080033364349807300c205ec079889719922a6c1a487dd00de014c05386d70fa61c2436987d70e461b2c13b80030752095c17191670c0e4a143688241081600040fb831300fe34241478cca8693343c09f8cf4830732346e740358bc600d492989530d2601cc030817b01e63324645415b941e3482050cd9d1b0617b46d140358bc6108400188a706de332401a805f069222d201ac4210bc6229c1b788971ab600d41f780a11bb635f40378183191900d62f188a708420dbc0398cc90d2601840bd80f30fba178c21088a706de332439e869300e601840bd80e50cba194419f88971ab600d435b8cd904ee056a39ec65b0ca2137c32c85e100de375468c8dd32402130445c415b84ae194432c85e100a6056c8b391650b9647b41b288c08d6f367493d8d0f106201bc8e7403586de332444b8d5b00a600d447689611b3a01b40fe92010d6d0dbe32886590bc2356c00186910d2a34f44a98d2b1a6a349c2e5873d0c8a34dc5d5863506de328a39ec5cb00de000c695825701a61a440c18d3b0d3e28421a4c3ef06911b6e4b6896b06ce26022f1c5e3142a01cc66480610d261b6a2f1c73d0de61cf43bd8cc9116a108444b869300e601840bd80f30cba194419f85e3058e00d463348b58006018434986510d22196c0d781a500be341c2ba85710b16136a44bc06101a2034c8de8c6a806b0eac22a806f1a021a4c039806102f603cc6648053014e1b5436b87d90fa61ad438487af006a1f76685813f19e100d6349807300c205ec07980e51992014c0fe8011006a33d46748257062645aa3d7c69300e601840bd80f3199227422f1c69300e601840bd80f30056005c00e802919921a44318862d018a09d42e485e3018e1ebc2ba85710fba0f5460d47af9a02000c328865b00be137c3d78d9d1af634646e9825709820c4c4d147af80a601bc22a83ef1b1e35f444b8d9e8ef7000c1f78d368e1b17741254619a54618646c1470580c2185c0bd80f319920fbc3d78d1a8c2f000c3bd4421a50e22d403086970d261a54382861724a60af429a895300ee10842128cdb12c9185e382800300c21a4c386861700ee1094699802b02f5185e38688b50e0a000c1d48061142a14d415d8dcf0c2e3634646c69300e601840bd80f31992000c1d485ed13a333cc09f8d0c92c31a4c039806102f603cc6648a9a8e1b1c1400180610d26274438286930d2201844b08575097215c445a88a70ca2196c3868cc909b6162c03088048e1b356c00180531a7a349c69a89530b960eac92883e51a4a1d240fb82550f0e1c3411f49618e0a000c030869312c2274603b842500560eb48a28d5292c3194445a86590bc2229c38280030752018432e86910cb6356c1f78cd5199214d419f84df057623b4036815b0bda48046e98d190d3e32320adc69300e601840bd80e51992000c02f8d2102b6360418991cf01a203244b045358d2e1a4c29a495380062742382c8b500061c141a4805f199a494c4a98dc9017a494c66a8cc90d2602dc030817b005203941a4844b0fd20c444388dd91a36363c260806d239d33560018d36999b1c141a48ccd1b910d2606180b700060ea403086930692118469b8dd102f617b401482751b1d333632888b50cb2178438280030d22196c6ed8d371afa37642e58cc90d3e346c26f8c8d898231da476c6510cb217846c8890d11d91c161f787049917000c1d49213153617b4633cd19027e33f254dcd21027e340a50ac0031a65283e2f68d0c92c3355c8cd8ce6921b364c2e58d6e91db1a446c98d6f1a1a1a7c1898b888e0b000c05b870491870ad46b7453580e6462c0bd801d01e614d406248b58e7a) (ReplayFast.packedGroup 6 0x5741ca84650ae215d494f859706261334654400380060b72171c0010d261a446588ca9198e15046628313082d09b60b580a683930d2c0aec6970b2600043498541198a3304656857d178d02763498b491686102c59e400380be194400180c104da19642f080bf01661974348809d1af63754900815d067e34641898b47170a2e241a583670c1236345ab88bd170d05766e886970d2206dc0e28d4f0b26374c2be869f192d027600180c104da229c32886590bc2356c8f0806b033e1974171833f013a06ec0ae807904a207241bb83730692284a1b9c31306e60d2c6864377875207561a584068393194432c85e11ab601ac6c08d211bb6373c6ab926b062603ac06c8b4707c6473a0aec6510cb217846ad91e10d2e1a4434a8445033207240ea8d7d19a63504215815d0302243c1b5893283ab1a5434b84450a86137421241c99b0234846ed8ce70a8a0c4c215834b1679027632e865105c60cfc00180c104da19642f091e100d602fc05986970d2a07540e4809d24a209441388275088a0ddc13b81f501d60e4421084730a06150c954816885c7000c060826d038a0b8a04ec09d1b2115160358ddb12ba33b46ab842b019e00ec8fa400380060b760008caa8007000c02fc0011971000e035805f000601d415d827104ee094492881ab000232fc0008cc708b232c402b82dc8a871a5434b84450d220c4c68d8ccb1a2e10ac0ae85cb06d6310a239c25104c61a4421284dd142611cc6be44258d2610945bc44dd8d22172c6e48cdf08e710ac5b2861116d110965c2840b16c50e460358d211bb625746768dcf01d60e42171c6510cb2178400086930d2232c46638cbd0a823224662405f800232ac0008cb900d6017c0018075057609c413b825124a247846a682e2884337646e68d6b19ca0e461d5803b0856033c03f837180220dc436743778d2a1a5c22286930d221ae468d8ccb08562e9461c836b16bd0b8e0008cbf05bb00046588cc1195e329415a803b0856033c031d1f100fd000e32c86510006017c16e81ab1b6a35d46c391470bda17846d980630b9605845ef405f85c634bc4b1805e85c7258c5a64003800232e432883910cb2178405182dd0cba000c19f834b05c635ec68c8dd524020c4c5a342e381460e4416e834b0cba1944001833f05c50dce1898d171a42056c1b943499afa0d246a042e3800232c465489bf198d07561a5865d0ca20cfc32d84df05c60ddc28181d51bc1105e34f8b7c875319643288d8b0bc224341a38b468723000465580030146258c1b743778d2605a45a18bbd073a04ac688436f8cba194419f80010d2632c46548cb90a821be2001c0a30006018416e42e386961a4417185ed17ce1a7c3a042e38d2e3784281859305c6376a16ec2dd233d0d2606c9259081d0b8e349834b082e2f1c2be8d5683ab17b43a04061800219643288cb1197232fc663834b0bda17841b98cbc800709b40008cab08ca000401a8003198900d60008cbe800747842258003014600d48e380610fb21b543c180a70a06112c07082c100b6000432e8651198211cc2a284b90272245c19b406188ca1c6c37785030002018465c4003800232ac13680a3006a119400182e3069207546aa80d90c1d0d266e880d91a9d07561a586970b261a4c2818bc703aa11cc6a842e39b6e03646a44061869601845d6416b800232b406c8cc081470004659409d9b2619643288d8b0bc224346674035806a0ac41578d74806b230c6c34003a3c2119422591c7014e1b5436b86d90fb21f4c3dd86ef0e121cfc001803501620206160926280c3002c0fe816b1af6140c6bf403588ca000401a83111956000465c805b000204cc2a08080806b0e3c8f08061253e00d46934061a3c235d401ac2c10d2207f4395824280071b643dd87850daa1f64377844b1b0e36346948d8f1b22350c281857d0a8a12e426e40018d220184000803500060b241c6832f013a028c8c791af06de118429a40a3813a000c1a48000813b000400180610d220b241c683210716494c04e80a3074a466c8cb82e305a644ac35d42e380060004051800500c2027403982c900ba462c348838b071a0c841d281e1018a119419780351a1e06c46d040a3813a000400180610d220b241c6832f24a6463c29a80a306de11948a3409d8002000c030869105920e341979253006a472c0c18952800700040308693000601dc30b8cc902f600ac21280c308c2480c1b7400380020184349861700e605ec01491c50d26185c039806102f6005c0148cc905c6000400183a9013a451c05080a32336465c16982290d75028e01a8003075245b42f6871c813b000454f8061231633241718035013a028c34b8691059a0e2c1c69203071e0c448b6819d22d20dbc232862d0dea18cc1f783771af90dbe664803506de050c0d88d5486df341c0d38d1e806b00041b78871006a0e441a4c34900090e462f18061000221c4210803586de01dc0308693006a05ec015842501860e4201ac36f05c6000400180530cb219446938d331a56095c1548035228e178422e85cb1b12207490e436f80020dbc2a18a9f0002018434882c9071a0c8467b800100c21a44164838d0642000c91745e380c200048c788048a8700041b7806108431a44164838d0642000c696436f80021974328836f0842332444b8475a48a49e41cb833a8843)) (q (ReplayFast.packedGroup 6 0xe42158062813f017c0018159014a027c04e9253000232fc659815d0bda331a053c02b07ad029604e8003000232fc0ae8cc70002494c65985ed08b20ac46648ca900aa32b40d2806f057a33040b580a70daa1f6438d8757014a05dc13b8269001e07e42098caf0856456c65240a58db21eec39f86d50fb21ad41588001199232a402a8cad034a01bc18880730d260e3c1ba869f198a07040bd8733197a03940798caf0756329c0fc803d0021027600180a519921974328833f000232e40da919b02b2027c664809d02d3000465b409d873a05a400086970d2a32c465f8ca90626102c222809c814b017c0018cc90cba194419f80a4813b02745a740e980aa015c68540a582b2027c664807300021a4c3488cb1197e32b46548057056a01bc0d283130142331c22c85ed196633649288251057609d413b8caf194a00a4065803b00c6451420581c116fa1a7c66240a180de015c00082c1198205ac22680a70dae1f4c38480a1048607d40fe82751965028616085cc80070b7402f80a5069606ac050800324a600043498695196a03a40e4818313722e5416a8a47053a07fc0ea41838002060c2a041c98006075400c81c881d3000465a8cbf0d2a331c32280e88393494c0e480dd00e2000465a805d0d261a5416581d503fe32bc14e82790126291c0ed90e30a810756165805d0e1907260008cb5197e1a5c3498695053e329413e8a4d148e111413341ab8142000c92981d5064a02941a581ab24a6471c0008cbf198e103c3ec8cbd0daa0eac0e480011982331c2f6845901c20af40e982f704ee09ac38f87870eb611b420941d582ba000a0e9c001073a32da0aec2bd0d22177493a40a58006494c05140a180be000465f800301420e8c9298001196a02940c182ce8143017c01a80a10006494c8e3815c8393356c0538059112a17b46e7415d8356494c1928001198e32cc22c85ed0696225420780ef8fb21b5413640a180060af434880a108ca4972050c0011972000c9298001039232ca030c075218d000e16e805f000232fc03581ab000634040ae80a100c21a5432280ef228e11640ea837703a60004660863504e203740008cc1037632f40f8858b07da330a138c00119821a5c3488695194a11142158baf06ce311204ec691013a0d9c5b441d580060574077836f0d2a1914074914681df34040d5806b071e451c22c80ef06ee074e03a8001196246e46608057014e18d439486d304ee1f5c139872304022a7417340efa28e1a54322837701d300046598cc1069617b49104061800232fc07780a102ba000c000914706ee018466284591a0206ac32e86510a061a7c0b4833f036e01ac00081d301ba07a40f8817d031e15dc653854701d21e240b387430ded074e3498691117e0e4490680af014e07c436c85770f761e142a340ef800232fc001815d00020184658914706ee0e3c02b80ef00021504662869f0d261a444fe925b153903be22c83771a0206ac0358391017602fc0008541198a483434f80a70db21eec39f878506ea152418884b902720b8a030c15d00c2028a050c03506e602fc05980030746057432e865101de071419f80a104e20e4414781d31a8235146838d3f0626094c959841683a709dc32e8651067e05a468081ab00d61a440e9839501ae486420681d50752342c02a86c10c120d1c5d043a9a4321a4402b86c122ce18241298b5d062634220eacd811ada015c129916683a71974328833f1ae249ec1c9841681431974328833f0746340405081d31a82350c6ab8d07062607520e9c169035601ac1ca80d7243210340ad8055014e1b643dd873f03a617b46b78313082d074e0d58d811b260c4c94f40a1814249545ac40ef80060e8c0ae83a91ae235140778da31b42015c0e94373800232fc001815d06e60ddc1d48407084300046564417868e2cea203cd01000232c48a381ab00d6035c02b8459014e1b5c3e98747072a00043498691080e15d425c91d91979101e03a8001018609c413b87288753000c1d1815d00021a4c3488cc7195a150466283950d3e301a1c8c0750d2a464c13841d39a0206ac03586930d22140c34f8c0703ae074c2a380a70e721e121b9c003074605741b782cf8002331c6598cad0bda0d2c167436f9a021a440508d711b0649546d1889517ce2e741b4840f0fb21c1c90d8d9a82bb0dcc001815d00ea0b1c13a820106de07d4680865d0ca21a4406081b70c620cfc2e48377037606dc0008cb10a82331454e8ca900ae4a1411f80eb06261b821b9c6950006057403a82c704e209d410082a306de037400f8d01035601ac07680c508ca47841bb82c700ea09d4100827104ee00043488cb10a8246e454e874b0a7e45921b7c00302ba01d4163827104ea080413b8d01035601ac00080ed196a00046588cad23822a7402b839522cd05760ae8373036e06ec1b780a286e70574001865d0ca20e8c1b981c5067e028c1a58001196232d46568ca9072a0c4c59d415d8002057465f4377800232d21b9c003074602960008693196632d46568541069602920aec00302b90d26226921084cf102c521415d9a0206ac0358001196233046598cb500ae036c226834b03fa029c36a86d90fb21eec377871b0e7e099c13b827d04f232946578071008a057447280dd194e024c074817d02c905761a581ab00021a5c3498691195a) (q (ReplayFast.packedGroup 6 0x23061ae8a48917f246c1ad8b90917b166c2d844e388f2138c24b48b98a6a1e5a45ac6150fcd229e29184ae823f03cc0b94119823e005c08c489d8c121a8a44bc481095d22562fd85ea912316bc438c6b30f610f66349869a879f0f3c00d83d890bb1b1431e4831877a16ba40ec5370b05201628e848109611fa63b387990b5e192424a47df890212d23eec6b10f191f6e34384de8fb31a1c19c47d788fe12ca3eac47f09611f4e1e385c68fa307941d047cf8f1a16023e6c06b00de1e2423d912d0ef91f1e0eb85848b4716942d1802e8f7b12041b747bb85d6357a3d9c6210c3e1ea42c947af8c4203123d4c1e303ba03123d3c2f107451e8e42e835111211e7617886448f370804137479580de01b42ce85f28f27118c315478988f614223c3c2c521991d2602b874923c645d48f28009047d1e1603880dd01891e0e00b82288ef714b488780c500e206623bbc51f06e51dd63e785d08edb011c04a4763882a2f841d681f28ec30124117475f8a4e06723aec1bd01f205ca3adc601088d1d5e28683488eab02c4057862c8ea719fc2074751837a04ca3a7c0f3036a06240b9474b82e64624080836e8e8f06dc1cd81f08e8b16ac33247438e8604fc0a68fb28e873c140a38f608e8314ac34d473f8aaa163a39ec1b903d1028605090748e771bdc1e8470983721c2239cc61f080d1cde15f80e107360bda399c39b1fcd1cc633f855507511cae0e281328e530b0432082fa8e4f071c1c247238bf21a6a390c5fb05411c760e3871c8e3f1bdc1ea433386660cac332471d859a438a38dc52909611c5e1ea85fd21c11c4e1e9802d045d1c3601683d28deb1bd434d46ff8dfe0e12384c18f03d11c1e18891ce8e0b0a6434d47018a521a6a37fc2cd080d1bf633f84068df7170c1ea44238dc2108c08a85bb01ee1a2c33246f983261a6a37bc3b1075e199237ac045053210f404b46f38c2a1602377c2a904a60cf2376c11b0a56066219ec0cd00760a0c3754335866a195c19e46eb80d246ea031c06900c51b4602b86d08dcf01b492746e3856a1c9a370c04921f1150600085408db3012411446d78d2643aa0b2c06b02c908f602b823c80ff01a403f407b80d201ea1f2c05907c9090e02b8242847f015c11f412d80aa04b2208c06f082101f6034807c8dab11bc21646d38faa1e9a366c7d50ee91aee3ea874e8d731f5439b46b78faa1c4a35ac7d50dcd1ace3ea879a8d631f6c3ae46af8fa61c02356c7d70ea91aae3a287308c9f1d1439046198e8a1c5a30bc7450dd518563ca87928c271e543bb460f8f2a1db2305c7950ec1178e3ca87528b9b1f1c3d945498f8e1ea22a2c7c70ebd150e3e387508a7f1f1c3ce45118fbe144229ac7df0f4514663c387bc8a2f1eec37d40118fb2004228ac7d90dfd144e3e8864e8a231f3432740118d6a004226ec2c504e911d602e87e888e719e489f446d8d224502212c5fd21c9108e02490fc883b01dc20e409b80e2026a04bc071012d092602e8248883f01dc20f441780ee108a126c05d0499092e02e824a849f0174127427580ea09d2137c07504dd09ce03a827288271a44358440f8d221ab2203c6910d550ea634886ae872b1a4c28943758d2614521b9c6930a2d0dbe34985108267016c099413980b604e209dc05b027502560388094812701c4049409980e2026209bc05b026d04d602d8134869301cc85e417580e605d20b9c07302e505e60398178868f1a4c28c409f8806027a192c07524790b9e02e90b885cb000466242e38002330a167c00119810abe0008cbc84e3000465d426d800232c2135c001195d09a60008ca884cf00046534251800232920e4c1b70357016c8be41a5845a060e2fe869a82f7016c0db813282ef180414e4167a3621c6a0adc1bb0b1607aa077c1bb0ae903962b88573090e145a065d06104ae39fa050d03b06263e7a04fc0030cba194404f8cc908e9027e001809f0e7605a204fc1690622000c8c782bf00de1a441cb9273071646bc0e3809f01960c440508003057e1a441cb838b038e02b48c79273235e03a40378001196233146598457055e07f417b827704d203bc38d40a1813e000c15f8691072e0e2c0e3918f24e646bc03780a101974944128823304ee00046558cad0a8232bc65280eb00760604065807b02ce1b2c3eb86ec8143000c15f8691072e0e2c8c79273235e02cc0008cb119660abc2f680a1198d027e00182bf0d220e5c1c581c70182463c93991af01d21a4c6858d051a0e0b9468f86b908ae039404f8c03069e2f32072c00324e60afc34883970716071c68286b9231e341c34b869304a206646658181014b24a41a7891e813f01bc3488d0d02b60abc3188d1b0b9203648b782428007000c0b4409d80d20334141803b00f5000e04e80030002027c65f8cb900de06d48c5818902fa466c6648001196a32a49068ca5194e0aac02a81af0072029403d86cd0fb21b541a48cc0814b000413b827d19b232ca04fc0011972027404f92530746000c6648001196a32a46568395231a00046598cb50d2a0634652829f04fa0d14520409f8006332432e8651067e02741d18342813b027415e925300ba000c664807300021a4c32e8651013e06d48cd80e100be462c0bd8535031200a422587e904960ce41ce82f70bba09dc1928cbd197e32a46608ca5194e016403781af019e) (ReplayFast.packedGroup 6 0x2ac68a8e8100ba40f402d8fa10026007c687880f04ae0954831901905e208b2686c0bd017602e4055805d00b6423c7d0903d1d02345c2b68d0f0a3a203c12b825520c6406417d829521e5203e40b812b101d003e02e805b09fe003c6868d169a27420c3a4ce810da30fac83e445d84ae0954803400f80ba016c8478fa1207a3a0468b800f20ee0f961898065101d003e740805d207a420c02d8fa1097202e400e86a921220adc2e5845d19ee3f4403581a91a260e6c83180d304ae1d24368800f07c9345e05c80ab1a2b07c4689c05b1f423a040a18fe89a2310343e747718ee21e2a687c05d00b634361bd83349a1717e438044e388f2138c88b910c89c70434271474985521d22684c65f0cc60842683c0ff01ea065a682c11b022a340e29584ae9a03030405881f099ff0b246894cfd875a107267dc681081d33e6286838899ef157c1c44cf5a27a0922679c27704fa09bc7354cf1835203ac0964ced80aa06c491b4ceb81ba062c0494cbf876a1992645c04b07a5226e1ab8aca912706643af889181e60e22447c55509ee163a444c7a9107d22164428107021a24e2442c90102122bea440c63f0dd1187630e887d8cfa101a437c47f0d0e19922dac3bd093a1dac3b7853f0d5616d442fc64b061d216e1de88438b3a16ba41fc5270b252046340837b07511fae1dd85ae8e671a448a38505859a18a2206c4ef08130ef43f444058f8218f212dc199032e010c04b42398c12167444885ee846f14dc28240cb8c0e167c2f740a78c02024414f40a1802e029a04dc0470135019e06580a100cd032e065883f00cd049e83f8e8707d64222065c06701960d4442f40cb8ff2208c05a8025049201c403a823b019617fc15085c31cb240dc1f590388197208c65385ea81931acc3e140a186a22032033c067042621bc41182770ff2216c64580b500ee01c4011801500ea0094124881101420c2c421822f060217fc44d829f05a2032c11c823b11261684064812380ca386a064c8430fd601c401180150256049c44286830cca11fc2438881023622240868eb70816103470280c90066018a065cf8304b6396409f87110e5a0c3a050cf9f207639fc05080cb02861cca033c7eb10de208c3fc8c8b016a01dc038806700ea009415086010bfe0924408887d1136223c091821d1085048e80b8ff71dc63df47248409080a08e411b81270246032401986bc9047208c65f88288ecb1d943b884c48e2f01dc0388027002a1c5c2204ce9821232e2236c67d08d9339e1418ee699cb08642db4497820a125a3bac23b0ee9338e235863699c31ca41cf4cdf82563e9266dc4fb1911208e1a98822999714946654cd7a17e1a8a66ac60f0929334e2fb869a999f14b42224ccd9e3e3c440c08eb690d3146c4344ccb8bf232ba411c3511045331e038801500ea009411782a0998b01c403a829f053617fc64f4cc38a7e1cba653c07100ea0bc46534cc18d320a7a424c07100e6212265fc35d108532ce29184f70fa9146630d8519246d32c678d81811d6532be03b8071088924ce2ce85b090d301dc039854f06e9216e05a80b300ee1a441c680029093149c0f281988ff3322c05a807700e2005403a802504921fe4376839d073207940018cb1197e210c40689330452208c657821910b6219413288690d3614b4290884910aa102c774828320a521a642b80750bfa17dc424886908de0b6482a4caf80ea32ca499c399073a01d46578932997f01dc376839900060e7465f852b0d360d746578351105132be00a8025195e17fc1174cb3996633041a58ff91c96095c8044cc1a0023de41898ff4997f01c4011801500ea01cc08d819b0d320a7c1a8835d105132f62789124996320fc4374c8d89f2319e23f884d8cf2136a3fec07700e6147465847f58fea0424083884c8feb1fd408687fc8ff3319c64687f898cf0d546334cbb8ce6448a65cc47909ce125a65bc6730256139c08484c5222e125a65ac6ab0edd1bb60388023002a01cc3768194996701c403a80731d8e3f2c13e8fcc996312041b94caf80e201d4039829b05420e74656c699033132ae00a8025045132a62eb8664994f17ec14f4ca58a7e16ba651c0b501520bf264fc015004a08ba361c6c30fc532361a887f4907f0d4441f4c8b804602cc0994c898cf21a3a63cc18702fe3b42635c0b501520bea633c35f1085310e0c28ee098730b0c103824a9837011c04b4c0793d20eec4eb420f841a083c3324c0380da0a9c91b4be783fe092a5e6c58b0ae52eb62bd857f1d552eae33486a2973b03845c2c1b901892df62928b65886e1a6a5b1c0e1037603125aec1b9057e0e6c1c24b5980b6135a5a4c59d0b692cee026871e953719e40dc8a9a8e871d0c59d813f029a3eec2f68f8e96772cec0a38efd0bda3c2a59dcf410bda3da254dc1f109f62a5e1a1868e949b10ac03e4a158a061042509c3f907ea3eb2508c049023505960d480eb02c9283e15f838493fb01d416280c493a70b2412449d181fe0e224dfc04d0b8608ba4d1c04d005d25962d389638d0a19924b0c2ef0c02022414f4167854e0b840b3921e92bb171c2fe85ff0135254e0de80f902750bfe14b80df012d0be617f80af05f124ce14e829f0326062c38282dd01460d2c02f49298a5a02440ce4917857e0e32487c765121b42fc35048ed959a0d7452848c39586)))) (q (q (ReplayFast.packedGroup 6 0xf4c6a38e77084e10f430080db0552094c6fb803b050608fc417c129105d33ce3928d931b2e016c1f683e91c463a5425f8d9d01760084009801f0b2e34c434d8c890b7e43441e98d471cea10f4300882f19e637d26cec021002612b46cdc52507a11c9673e8e8307da3a0228ac5150e4936662fd869a87c30aa40fb8283047f018c03f83e10d9e1b7c11f4d97817a02e402d865b0d22194434984db0ae936466c88376917702ec00f827704de22ec6f582791bd922ee13e82831c89227e45d889f05b620ba6c9ceaf1d420fb47554c1d983a028a6c8c0bd00ba0084668809f813e00d26c7c68d1d0136363468e7c9b1735dc00784fd1a613626010801307aa060c1e84d879cf60f9c7404d859d2e0f9c7544d8387de428a6c0ce9f213e0fd48534d7f817202ac0f581f102fa063c1c786ef1de9206e6b8881b1af9356e02e90471ab641126bed02307f240826bbcd771c163d6c1fc8f5d0d1a3d3240dc255103535de6bb83f107de35ee7a7868d1ec535e634185e10cbe136a6bbce11001e016c6fc8e051aee37f40a2868d1c1d35de2c5872f9c1e0fb470647158e5e1c5412e4d758cbe194c26d4d7380ba4124154825500b63ed405c80ab02863fcc0f581f102fa063c1c7833d1ded35c62e187609adf14a43ea4d6d9f36050c7f146d18da2420a37dc02100261bea6b5c43d0d3535a66b48fc5030a3b726b4c18702fe3b3a6b3c5bf0d3534fe21d869a9a57180404884489a470e640f84d198756104268bc51d0d35343e6878dfd1bc606046fd4d0f9a1e37a40c28e289a1f061c0bf8de69913008400985f90b7e0f4a3f6c0b9015607c445043e580d201bc3f68df1087239fa007c00f07ca207c34680b90156007400981f11142345c1f783e7229a39ea465c8a31cf921d66448874918f166c2d7487988f244da43bc2f10749207e1f2800f017a02e4055805d00b60074009868d0d12207c6878335067646143318877023621e426f8571114207ac290869b10e6229446383f5027e3e6a452c8a5116f0fbc1fa8f54914b382c1f38e089143016c69f487990ee13fc1f2487787ca1a3440f8d0f001e02f405c84f90ae6421c1f78e84903f0f94346800f103e21dc1f783f500b63e7483d813f09563d3243bc3e50d1a017472c83e5103e13e4346800f114211c445b88a510f2179c43b88c587c639f2452c12b114922de45d85e7116d22961f2868d00b6386a450c875118a22ca40fc8a1114a0f94007868d103e232a644c47110f1232e010801307aa231e73d83e71cf9231602d88af8256386a452c00f1142207c1f2868d0042004c1ea88a387de0fd483d481f9196207c40d48a187ca1a34450805d00b600740098f83027e046c79b48a180ba3962439c021002616fc1ea481387de421a407c10d09390f9645782e3001e02ac02e805b0042004c00f8d671912348c439881322620f947128e9f1cc60f9c74b880f119608bc1ea83d31caa14a41298e77072e1ba434d86010e51203e01080131036203c40f8d2a87cb44c402e805b07de358c7d8904707320f9484c4813817202ac0f88d63017202ac0f88e3f1d3e016c71280bb003a004c409813d1c1e046c6a38d1907c6228c45088c50bce0bf446382df1ced228e23881d7114a179c4514d679d5e35961f790ac9ac7016c1f78fb11a87050c7f7481f8bd211c440f48af915e19e46a448cb8bca17a46a1847110f208ec4654d4f8602353a6b0c4bf1eed357e7fd82592061351e33c8d469ab701741f683f91cbd353627784e5116534be12982551ced34ae6a383d490e702f405c805b0ae634bc2b8400f817234ac05581f110e6003c02d801d0026356c6af8d61028a052c6fc8d4d0235358671e8d5f80b6051c0a78f729ab73aa47f9805b1ab3050c7da4d579efe39540a18fda9aab095c0a68f2c9aa738640a08e029a9b348c6a64d519f0e050c7ef4d2b90e6348c007805d1a56412400e80131a92351c08d805d00b6354470b814d1df5354602e8147028238026a7c59b117a19c48bb4d2b801e21cc6918d2b115f22bc6a6cd471a9313b427a88b29a8f016c6a2c47f09b522be27984f5115d350e43a823b1189348e05e80b90cf2348a695c00f1d52350c007805b003a004c7da8d2b0cf2136c23f811b027e3d8a695c05b1f6a0d04407825720da0e740a18ff290e7003c858805b1f6e003c439814700b63abc71384bf1d4121ce02d800f09ae350c4598d451a8e3abc439889f017202ac0eb81f11c8121ce02d8e27068221cc0a28d2b073239026a3c00f00b6135c03288169a8b016c02e904d1cca051c7c44d43801e322402d84d700ba424c8438fa5207e12fc34786770cf622de45b88730476205a697c48709b5322605e80b90d1e3224691c6750ae5003e0078d2f1a4534fe69d8d3f1c0a016c6a0c13d1c3534fe02d8e371a7734ec0a181491e0134ee78f813f1ee134e6121917b025934de711813d1c1934c600e8013023534be05e80b90ae613e400e80130d1a34bc08d8f4e9a5f016c7408d2d827e3e82695c05b1c4e0c4c74848139036075c4094d259d0a3e9409f8f509a471a34847490d921a1e2a379c6a50de61f9a690c60104611dc63b8910c9a3f050c0a48f069a3322cc0eb889e801f1a340074d158d3614ac29683d09a1b148434d400f801e11cc68685e91a29345e02d8f9d1cfa050c7f24d158172) (q (ReplayFast.packedGroup 6 0x16743f54d2d901601a40368287043234b26a1c37b19f534c603780cb0f2a1e8c696c5e510b1348e10c88bc9a430af41274d158432097445e8cf98f321c42676c029002e08ba644c3d51ade0f4a621c31d0499300e0ff824c975b198c19d4a9b87322a6a493c465038e1aa42b848ef8cfe121c2af84d4917f012408e48bb917e0d3c1aa89268027004c6218fc89167148c25848a581c21652450c10119f1227e240839490eb070408f4873819e114c031484f8cca1bdc417c5a9005d20966af82571759207e2ee824e8a1f118428785708fdb03e48b846b98d721fb4471821d11dd1fb610b821912011ae646788dd043e234217bc0e103d207c417b82fd0c97149c6cc462981e20c7c09946278c4e030c31440d58c1a1a8c3f186b90da60c5432585d0807f011c049400f80b60354007803f0fda0fc43ffc3ef1f691fb602d8e2507da388a37dc52d03391bd629484b48da3062c04a45798bfa0f9629290f286e311dc26f400f801e00fe346803e83ef14042b64051a43e49dc6014013830e05fc769400f801e04fc0098141001d004e06a8d85001e04f471f805d1cc60b8c01f8105017202ac01080131d5201440f581f107323a3c1898d1500ba016c34c8873191212c443a81a58caa198c19f4051801e041401f813d1c7e017473182e300b60084009801f116601441ce83991cee3a3c34d831310e616fc25883d30caa198c862843d067e069445d882480a322cc06a800f020a00fc09e8e3f1d52113c02e8e63017602e405580510042004c0f4817d105e1b444398c890b7e39dc25887d507a60aa406d90cb084e10f444f8df7025201a401c91f2807f003c01f81f7027e050474141f7807e035402d8e1b07e23e8a01fc00f01aa016c01f8e1b07de34b201fc00f020a228406a80b9015604fc452803f09823a142c5881f03e100fe007810502d200fc3f688b30d3613f4439403f80ba003c09f8e591d021bd472481f7007e008400983e506e20f441e984a70b7e15e21f2c00f02d2041445088b303ca1a6c082887319661ffc083884e86e3003c09f842707ca039c08288a101aa02e4055805103d605f42968579087a10dc6f88e7f019e01f41d583708deb004c01085c307a61bec253801f1a4215e201fc00f027e05a40558039007e00f46f88e7b1c921bd40108013087633b206ac00f00b6348c7ce813f01a9348e346800f01aa04fc02d8fb107f23eba679c68d1f6133b625383d0975b095480540d5801e39f406a805b16b3050471048b38042004c2918d9a9163149439148ad8cbe12d206ac68d1d3d003e007868d01a91b4632190d081ab1b4406a88a59b0e39f240bc8a51c191c9629880bd0172016c010801d0cb61944349826919a2451426f84c10a8222c2368c725102e0fd4368481b850601fa40bc81701aa003c346907a8da30354368481787de0fac06a800f0fdf1a3483e40d581aa1c96346800e847b07dc11e457982d21a6a06ac00f01aa12ac11fce051e9a0fbc7a740d581aa05a46c440d5801e129c11f80d51a623d3211fc4a71a62381206ac0210026003c25383d10a5a00741f7811d1e9d003e06a800f0a622d6400f87250af21fbc40b823f1ab622b48538fef07ea15f440d909e915b016c6a683f707f242747d784ad097a22b240bc5310af21fbc5ac88171a9a0fc41f684bb07d222b42568e94902f14c45ac805d00b6007c5d683eb07de428c8248fb51ae213048128255102d1fbe05c80ab032207aa2bcc01d0026149c291811681ab003c2988b5900ba016c00f80d507c21c94679857908b622cc73b8ea91c4a398c06d82a907ce130474b87ef1ae233b472a917503ee094c11e83131d1e163c05c80ab1a462eb2459c53116b2163c6a445798a622d6402d8e9d1d3e38842bc84bd0b1e22ca679c53116b2016c6a38d5b1a860fe47d79067097a33ca6a1cd5b0a62016c00f90a720d23ec41fa909f1ae235f42c78d7f1a85351e298801f07d60fc41f790a320da35c4812858f1ae533ce12b8816905f0b8c34d47258e4a20bc7ae83f91eb520be1f8872f87de3d8a392c72f1c15035606a83e18e4a0f841f883ef21190f8684283f921050356007853101aa16442988b5907c220bc6a48bad8a622d6402d8e3f1d5238942be84c1116520be02d83ef07e235647f943e18a622d6411f8d491ac6429a11fc53116b2016c71d8e9f175a388425e88b281ab02e4055839d0b1e07c2007c0bb1aee003c6c5823f000203541f783eb07e220bc1f090a3211a165c8688c890d3520be6ce90a287c308fc06a8d771b160fc41f583ef0002017402d80510042004c00f904921463ed4836869b1ae2034c12b85bf10e640941e98d47006e109c300843d1dee0a0c41783e081ab35dc0078d8b047e016c06a83f9028e3eba06acd5b000202ec02d80510042004c00f90851f62429c1fa80d5213e36746b88597204600dc698869b191216fc86883d31a8e41a42138b7d0c0210f415490a51dea1134679423f9b16003c6bb8d931b2e1c9411f8e9f1ab63a741f98e93003e35c47278d9d00b6388474e80bb00a2008400985971a621a6c64485bf21a20f4c6a38e73084e2df421e860101b60aa474d8df3089a00ec679c283105e018a11fc7251b26365c05d805d00b601440108013003e33cc7128e631d520f9c74b8d9d1ae239540fb85971a621a6c64485bf21a2) (ReplayFast.packedGroup 6 0x414e76790b6a07f0b6c16c89c8a077118420a503785b218e2818c4890cc910fe20183b7087d405e00c8029023540261dc846909de44a491f50018a7231527fdc6150f913fe616f89749f5f3ebc7fac04703353f9e23e853322193f7e29a87be9f9b181c64b4a599f9a296416f89769f9b0b6c16c89ca9f97118420f4fc98772440a7e2c605080d3eee0868cbc8f9f3eec2e342378a6e1f3c11b4fbb8d323ebe0cb819b01ba025a7d1c019005a0f424b1c5a112c53e2623285e081ab19b406a4f8388c215ca7bbc53909c53dc620a8f6988c2118c6e64f619ec22c742998b109ec314e429b8b0485770aec7aac0df05f53d460958fb29e6f119486f46ed815202cc0f886ec9e3f02c42b64f11818602c417d4f0b832e066c06e81f09e0b11942074f01818615b277ec3ad083d3ba629987cf216d3b9e0f083a2951b0d745464ee188fe13e4257450982b2142276ec5fd21913b4e3be86cd22193b461d684169aff11fc6bf4ecf8d9a1df252fc35714bd369629b8da49d6f087c10e89769aff13e46bf4dd58d0a16a43324a2b9baa28aa759c4690b013a4610f89749d0714f46364e6b8432266a732c3ad1915392e10b89fe9ba3013402484b494eb0d7453a4a6f86ba29ba3cec5fb0f39372e6e88a2c9b870ef466ac85b19aa1e7a473c8e71b8525b610f821d12d9370e6e18dca91cf0d5c1af88e69c8314b489c4e2989de0ef424a4e27875a37ee02683d49beb184433486a0950f0d745434df381ba024a6f4c5250b1d379e510836111f1378609984de9bb713cc2da4dbb821a36ec3cf4dd9843a26026ebc5390d4137561b089028bab175411d89969a631854309860f0cd611e429c8d309ba702fc0f44dd186b22b726e7c76f0c2e055a6dfcdbf15c1373633a840691cf0d744734dcb91c60d6447a4cbf876632fa6e4c59f0c2217ba6e1c35b1b85371e1ae88e894bf0d7452f4dc58caa0e526e1c3611439370602280949b7f184456d4dbd8c9a126a6ddc60f093936e610e88bc92730d7c49c4db78d020ea26dac3bf220136ce6d9835f06a21fda6d9c7f306aa21023fdc35f0ff536c6348867f0cc936a633b85e09b4f073c4954da58a72318a6d1c0f3022936861a88bb2973f0d445cf4d9f805200ac13a80c317c1206e0f2881a9ae702fc0608d729b3b0b948a3869f00bd1f3e1a687ce958f0d3c5634ad795860d3c56b4ba186a22e826cdc3571b2f0d445ca4bd186a22f426c9cac1069e2b526c8c1590331362e180830e97eb0d5c5fa4d898056006c08d4d878f7619126c2c35511f935fe33c84d49afb183c3cf4d7788c60b1c6b9c275005a2f826b1c1bd01f205d26afc4630c59356e8b98d598f8218da6a6c68d1c6d316e238863698ab19a430686a08f6f16743db48c998aa316a419c833119131563068c549a8f18243088c949a7b04ac8904d358c12184462b4d338c1218445984d31892a130c1f385809a5b122c3324d2b8cea1ce23bcc47b0f121de424a4d298a7a31ba693c48b025e1f6a67fc01b045d32e6231864497230d3c5624ad195a20d441ab8b9095a32af41a78ad0996f02fc0f84c59869e2b32621c60718b12f361f185ce8beb167c30885f490730ef488148279072209a5cec04d089124b61e582270b8d248e3068baa923306d406248cd86be2482438c8710b6120d615d82fc903f20d440f48c9920a0d6c56e48ab8cea0ea2454c89911430d7c1a8892091332b0c1aa88fe912722341a8835f1235223647c8355157921ee7938f630afa3d9a431cb310c222ce241cc35f124520d61ab835f06a22462419c35706be24b2416cac506aa240240fc81f06b60d3c4794827959220861aa8904903f23d41aa8ab89037149c44946eb819a1baa3a3c0e10e8d1d4601d881a8e2f149438b4725857e2e72385c479196d1c260dd8bcc8e0f037438446e785621b9a104c20918851b5e15e881e8a1f070428744318a5a34aa05ec2c124cd02ee0db81348173070c67f405d81f21d4202dc0010dad0086035806f1a6a34cc0368d2924a6349c3858d3d0cb21944218401f8d2605e4015918901822f840df8002803b007c05d8275003a02e48a291c700b609a416e80eb055e008434980bd17c200d422a8d9100ba09b415486910e4a0b942ba84b90352000c90191c10e0e0e323d8c1c111411d5e0e08756885f105420f8481075a12d2034c42f00d20a1a2fbc465058e0312218c5cb0bc21e8a034c35d10421ec40378069104e20e42fb84311065209e3d8806f00d217fc2fd84311191208646685fb1069201e23785808f6b0d5c1a8887a885f0a1c2178351113117ce16883a2885f0d441ae842f0bfe209a217c3510f6201bc034806d100e17cc3da860b08d610ba40ac1e5107d201e2ce888c83ff07fc12447b18f6217fc2fe88068f631ec4454860106ba20ca403c35d10591ec61ae88070c0222ac3ca859d0f621acc3db8814900f20d43ca859d0f621acc3db88069017043465c47b7843a16c2327c4fd0d1d0a1e3db8867050e202c03780690bfe1804327480b90420b6440547b780de01a42fc85f70c9f218c423885908631e543da860b077610c2143c06900da34b443385fb0bee208443188590f2a1edc32782870432202a696c8631a621edc3278d471a5a1e8a6a4c6090c71351e69891730f82181c31c4d2d9a621ec43598d2d104217fc3008859108e))) (q (ReplayFast.packedGroup 6 0x4a06165824ea4ff070c09c527d8ece202a93dc2d10c7949e60268230a4ef042424e52758a620dba1dac65f072a0dcc1da8fca9b9f373c24e52738c122a6c499527188d60eec31b80c90b5d494644e836324a149be85d84ae8a9315243f24d5b8916136a2f7cd5b0bdd49ae87484d4a4cf013477552638abe46d2930c1b502e5497e89e824c901301d4038829b1011227e28e889ea1bf11c486f525d8ece1d328dfc1431efd1b0e33586c3237d0c561828314a4b7183484a5259890e157c26f52558cc2194c19d45f19cb2172c73e42638f3245cc45e85f10426098c14e525185a20e7a927c5ff115a171a3b1c4150bf21d8a922c20f04e91d6e048875a925b180449647d38bfa1f4a3a8c0cd0ea11c1e1cc8706a2db14848b648978a3a225a6aac0f10175223e291888e888709546aa444188861a6422042ef85de0ba406252158a36485208bc04b21fe045a91ec675080e0b34455523b87c648e60328e9ea46b43fc8cd522f8f3216da916c67d0c4a103a915c04b07a148962148ff2a447156c2c9522183ce486290ec6911b311ebe30f87aea437486420783a907420e7c5b1c2c116c548661bf837d0189485e1be840f0582477a90ac54f0b25484e15182a105d209d2908c04700960652907c0bf018218b2223c07100ee111a906c12f09b54826097833aa2f301cc03880a9016645e28fdd18f00051d7e0f2875ea05311ec24d501da03a47ec814520786a22672902c4170005480e9198002a40302bc65b51eb836a0e2281ad03504aa39e28e6c0c1082a000a818c6872061415e57c923f162541464c7840b131135061a78a1a9a7734ec71b8d411c090b4e1bb82d304a1400e4c583b913113ffe1e28483096934b63418d2c9ddf06e48e681f099cf41446738ffe9dd701dc8f54ee59dca415c777827f201d3b96772827905063baa772cee504fa400a8fec36906ce28ca8fdc69f204d30761bb8003183a09aa8fbc351172545b60b8916c99df1a6c677819881cb03941ba51f5837a04d28f9c2d504c1460e05f918285a708cc169827d014547c660e8376a3db06fc1c4478380521e0a00ec01d03320674039917f01e62a7c025800323d70eb401751cb86ba472a401c353100547a68f18f271c1e050c78451e785e20a8a8f1d1e11c4a05247ba51e1827a04fc71f4c1d846630728bfc02d00521a4c1c4917f018247766688002a3b718143ce4c5986760cdc0e1813497432e841ab8c58a3b3003c85d51c78cb61a6a8d4c3b90865452e056914aa2fb0b241254f839f060dca877c2cd0c6140be1ab8ac29ea714847a94d0d8d2634327a9c48f02e23d4c7fbcfcb06e53d4e290917d072a107c0b890ee82df05bc1ca4cb9997210524e1d1a91ea51a1634291c90cc926be4d789c306ca27524cfd1c72562267a22ed02f1c9211747fb4bb595f20d445da51d58676474e07e8664a39b02bc056838aa3930c1c8e444cf899e132c33251cb86a229228dac48722f940be8da902ea3930c2401751c786d20dac4d851c58596092a8e1c1d7237b11a42c251bb83860e2a6dfcdbf15b946de5ed8351164d46d612c82531cb146c62348400a35f14ac85d802f022212c28b5d16b069e0d5c4c2516ba2d6261a8d0d1a113a946ae331833696830d9c1b48b40a3533ea409f8e8ea05f40bc22e8e70a34b0c2c37b51a1869e270a8cdc04b0235333e0488cce988b11a46224ba197422b828ccc67b2319464e07a80f70cc946361848336a31706ec2b9518783720e2a8c2c00f005d1d6e296875aa2fb14841b7517b86060c045a2517983e206528bbc0fb09b545be23487ee92470d9c491516588d245928b6c48f072945ae1a889b0a2d311a45785165877213bc85151638a4e1a6a8b0c48d083d457e304910488331064870515d888a10663b1841921d1456e26d872b09a945661b98574a2a3163c2cb85590f51453e2ce85ee9d9f14f4767514d86ba263a885c35d13153b3e23e910a9ab3019472a44978aaa125c3984bcd8c0e2f322dac10d0b692a6e3cc8d58892f149c27d8cdb0b22078c54d415988f219cc0958ecf098a05643b981970ece125a8a5c0b10ae945063468f9a8f67149c3d98406a27f14ac258513985da0e92896c6830cca20be2d3882ea2570f0425a5129a4561312891c0651c91445e16c826084f7182413d51018d5a1b2a028c2a700a143f606d8635055a4592767c67302563b3c2834cd799ae1efa6edc10d1bb543e645590c70ad943de04686fa9f9b188c2f54c9b9a8e3f3464d4e91843a3a426e5c0651b96339287ac5e30f3d43ae59a8d1189e2344213dc2191266032413d46b38d661e3a735c4f90fa937666ec835d1cd537666ec8a30a1cb14b43914a8d951a2c6a438c52b1dc10a0616f863884f7167431c827b050221c42f8490d827e3e522c1c90d0b0517c62ce85f0a1c734cc3038b329a2311c468850df881a356286ec2c70dd1434e2cf86710c0e433611d85d0a18f1ba423288aa9d9f3b3c26250bd805a1242533c49b1afa210a3eec35d14cd10b63ee842ca173102c21650b786b20d5c51250ad8fd21d342004dcb8f3e178c2004a6f94de2bda52fca5f1b95429e33a8a969da711f42998ed324954296235842ca127065c0cc90858086046a3b2c4790ec941fe058857287670ecc20b507581fa04da833cffb0b011dc63b88580a0c311c482ac0651d51) (q (ReplayFast.packedGroup 6 0xd044088d4306f6179c9368339066a0c1c8e252ff86720cec1648ccca5fb16fc2f552e58b364b92977c53722751f5697783a88c5311fc3ea84af00960f4c01583b1075a135426d81c522e204cc314800310dd4bee1db8f1c94e704345394ecb845608bc2fd9268984f13348fa47c5877a0eec61346a78f8a1a9a54fc3511381249e4938199033a2a7c88986a91d952fa659c835117d1249e2908527124d4be626691a4a5ef486471087aea5eb177494052f38cfa1564978c623080d4bbe1d0839f16c6103a0bcc17302f207041b74c07a5de301c4ee4f8d809636241ea4f7980f23afc7bc82831f1909f603c827d19cd374e0578dd2980f0ee460352ef877a301a481c9030212041c57e51f9a3f2210a976c4490a3e2f8422052eb8cfa0ea237fc6ff0751285694192651c4204ca1a5c34b02cd115e22b8a14a5d3066402181968d9302a405981ee862b0c5436490cca5cf17ec68b505d81ba3f76021809496a32d045a845838a6e160a61bc47108d230da216c469085a46f27ebce711fab418c71ac3f520b9217e42f8fd51c6a09547ee4fd584b2094c719485f9fae38c412b8fd4845b00a400b822c88db15ac0e3846c8e5b11bc31b45b18f321cb442f85b0a5cb0efc2d752e387921bd2970c60105454b7e2918596980330041a78bcaa5bb00ac00d8114a5b7042408688fe927f24fc084810d120d24fe49f810716014b6696b8937020e2bda96bc109021a23f296ac1eb01c20e7a969cfa11e9e04fc7404c7d98ca14e463e52d1a1e215ca967c6550cc60ce2966c2f1073d47f67578eb10d3e3a3a8e9c47f22513be62ff85c69d770d4c5614eb9838e15ca720c02f21760f0478e40ab815639049338444999f18046674de38cc2194c19b4b85859a2e126c1c1191a7534e621c8ed099e3011c7754ccda27a092a654c6a922951b7e5f0841f0a3e0e52121c02904e904ee16087af018a0bf42328810801707041d44009838604ea003c1af00aa0c4c00391e5239e1b7c0058242800f001c0048d3897c703ec8e946f18de23ae24d1c6f713452d5e0e2813485ef06e417b46f19d760fbc6f1416599e21bc40b245db8bb632a25a3c7af0c892ae655c8d831d2d2ae61f383eb1d510d6690f835306b22ae2558cab1199929065ab8be306ca2e2251fcb5706d20d9c5a34a35947e28d4520836b14c128fe8fe8a3f06ca29425aacb5506d62e5a761c147029a053c77c4ebf9d7e09fc13c8ec29d7f3afc13e8f7aa59747243ec52c98032025414d48e9a59223a408688e2a593041c0848a2082df14840b7521f86ae0d741a88a408443487c1a88220a58f156439c52c586ae264a95cc04b023924ee1a889bc920724ec08689028a1707042859188a51f0434084890897fb0d9c1b48b4491af2ff40eb81cf11ad2ff64e581cd11b503962b880e501892f1607f817296e72f145b9836517f949e64c3896d13993ef61ea802d24f13c3600c92b8998f17ec6634ebd88de1612223c5fd088d004e0098ebc888f14a41e384468e4301c403a872081cb1a4c05b80b300ee01cc0724ed984fe09f47964ed78c02432276ac13f1e9139a601986ea996332c47864e479daa3ef40c28f1a8ffb02dc05987fd09fa13e42b64caf8bfa32ba6f7c1851dad35a66b48ed89bdb01c403a8deb9bda391c6f582791bdd391e13e827f1c8d37b66f68e45050639a26cec487068d1c5638a830e915b00b4015830a8eef14a41e388ad0fa50e46015848d0eee4a3c1b742c78122180417880a721920e448cb80bf01860b1c2b88d9c8473112422283b7080608e2961c5ff0d354b0615092bf81be02528d3c5a5044a1f4a75bcca71045392e4c88b1f0432289a547ceb71c962a3a3d6d1a713d91b2636487aca57b086451052bb809a08bc95cc02d07a94ade1b18baaa56b07942c852b381120a8a958c5670e71433633890cca55f021415152ad870604d23f7c7ef21454aae33285e1255344f495450219ca60fc4810470d80321c32954c2c906520922937c5ff054546ae235863ca25314a41e384ae96c711945b14e218cfe15a41d4431584760c5228ac0530a29307634a829d1839145602a80591c410b8606982a703f200dc13c825905c2145411041d98afa076268bc6931a2d3f0e33591290d493f06295926e9e4711fc3ea84af009643ea78cc04b095d3b2e23292a695633c645588eca9e4303cc07b83949e3b14ac25a4f19830e3b2a764c18702fe3b2260cc65523552d5e60c8b9b06d62d5a78ac6270c5611941d44f0f858e09d276dc529096d3b36766818502fe3b6a766cecd030e3f0a76ccf0f1d713ad676c8eb49d7b3af478c81811e4d3c4e78981811e413c3e79181811e293b6678781811e393b2e76c817f1d952ac60c28fc0947b4aa4558821714794aa610e821914314a9e166862ca54b4a940a781431f294a969538e18a37f4a940a791bea54f051473b52a59caa051470a4327849e092c193913ca54700a408a529f804e0f4a94ed19302294a6e8768760a533148c34d529788c233f294ac01f05b9255e00b8956a52728bc948c351149d4a3e0e08172a34b071409c416783f209e40b3495780560f4a48ac02d00564692161c91511b608ec4ab4207840e0b0c124528da4be093c07e80bf02654a2e0db8196a3eb03e48fa52898582119c86752878bf60a72942c51b0a9e0e52941c0f1026d) (ReplayFast.packedGroup 6 0x42458c8d0d12090b1e0ac92410a524b9c487915d058e2cda333c15909ea2c8a2eac60d19ad166686c92408a0f0214071421182b213ac591405f82b2017c25c856b0d26141c59a82110a3e1c8a108c159164613ac5778eb30c2a0842283c05f02b22c8c2388507132e01946c7454b8d1a3fa2283c159164611c42759055132d0ffe0dd92d0848b0dac18286c284231a4c3cf85e90bce2ca459789970b36348c3f58a2d15de17ec28f869a80bf057c59b805f06c6084443c8341259a4902108cb37098a2aca02fcb3702be179c59785e91652166c4cb86a50fc21f9c3cc86151a461fac5168aef0bf608440ac8b2309ea44ec482805f219108462fd81591646071c27a913b120a4324048852d246633ba0afc15f16522cd40ac8b23166e17945978c550c1a1f943628c5a82bf2c3459a899702be2bfc0ac8b2308e211fc27c84f500ca16043c786bb08020edc1dd8f7915dd060e122821082bf05648758b2282b305640af8ab3106605640c183412262336c2c584fd0b32360a0afc99702b2060c2a58b350a0e2c342aa8b370cda057c3068b2f0bca0ffc292915c87ff2ca427d8cdb07fe05644828aef0776175457f8119079e4c922eac5230c51141e25c8599132e056448281830a621c2c0958aff09fa44820afc1830a62152c59a86a10fca1b14882863908d60b7c16c8aef15ba28b4300815e87ff060c298854b166a199c33d86750cf219dc5598b37161a2cbc62a860d0fc61b4c1f185d482b3056452f852707fe43cc4cb854b166a056456e82df03061554586854f163211f47af85310bfe18045948aef08d60eec31e87c10d620d34219850700f236420acc18307fe156c29381590aaa16642a78f5f071203cc88e8d3a898b0dac56443ff8a962cd44cb8f5f0a4e165c27084fd09f62bfc586859900ca13141ff87d11566258c56e82df0c79258e1a081288fa304ac3bdc68d1f41131659b84fb161a19ac0c18531098a184c3f386a506c6492456e868d0fa113162a58b3508d62bbc59b84fb161a19ac27e8aff08f213840c18531098613141f3812b15661dec3528363106221e656e8367159120c61a087d08ef713ec58684fd15fe11e427089970ef62cbc7af87e10f321d9c24c8105125228b467293228ef72cdc7af8527030614c42a58b3518aa1f8c366859709c213f427d8aff10f22c320acc52703ca4ba40cc81830a6221842aa854f0ab6156433a90f3161a2c6490b877b05fe0e8c2cb837b09c213f4559815915fd1d6627e84b08b33060c0e288270a4e04d401580fb01f203c43ac80fd0b311d6634990e9032e1d640014599830607146c38aff161a166432386670cde199459785a116520ef48cf88388b33209c0c181c50b3220c409c8183038a361c57f8b0d12c62cbc273923b132d20c629381830b16309c93680f1032d16660c181c502722ca45868183038a361c57f8479024214c433d866509ce166426287730f3220c26c3c4fd026a03c407e88b28be7149c88c415f85a2149434d815f03ca02448cb85f2830748e427d8b0d09fa2bfc2708db50306361c1ffc7c30d7610041ff83bd07c62ca42f28b2e8307152c59a923909f62c3427e8aff09c236d40c18b37264e18f43a687671f922bbc4cb852505b228b43008f450d354c9e31b860d165e265c0328401077a4c8e2f28b28a47348e456e927b104d4ad696e83d2a4f7149c95a5239871e20cc293858e825349ec1d241258252049435e50b38d3618045164db59b6a2bbc29290b322bb24141b08a2d0c0248e2859c5250b263d7e0f292309e8b1a4c172853d163136d62a5846b1669060e2a58b351b6a060c29185270a4a146c2c68aef264611ac58c890515fe04640848f651ebe3c9428181cd1e2e2b746b188111e0e2acc0958b0d0e6222e60df9188830722e46da84fb161a373430284fd15fe13847a292f303062cbc5778fc907721dac2a190b29e8b164c45c8db509fa2bfc91e88ab0a962cd4430886524421c944448add120a0464084915d1e8922e66da84fd15fe13ec5868dcd0c0a22ac91e854b166a2184432846b0b262bbc99381838d224bcc597866f07c6060c594859b077a173e2e788b90b5d4c9e9108889106536d66da858ea64b04242798f58a647146c2928f70a6430d54564531f8d1a21da98cc52309fa163a91cc15f0d35152e2a592309b6b149c413454b904e152c40a43bf877e36d48cfcd7d0b5d457616f899682bf2414349801f233e2b240af8b189b0f01944cb490fa63243ca2a5d3192472152c66d867909f617a44878aff0a4639ac23f862922ba136c2cb818f1e45243e91c85e91652179c59789970aaa2cdc2a58b190aae154c98c853110c2219423d83bd121e181427984950ed614fc6728d871459243e1de8669121e13cc24a52398bce2c3491c84fd15fe11e42708531165e44dc3b987670bd220e4594531d8bd22ca22e7c59b0b9d4c6e0448418a473179c5978b0d07c6265c2769238a63317ec920d24114594c5e2a78dcca62b08142dd8760a62703fc93053118d06136a987c59f0c221742986c74b06e94c2e2b0816ea613085c10c8b2aa55b1a0419b92ad06752a6e3048a9b1085335e66b8636989313d427984ed18913de629484ae9d8312ac7c6483780da20da75fcf791d7e3b02983c0e103e14c1626d80f122b54c0e02584ab21fe046a980c67b2262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x606723818503023c92723c6f102fe3b7a48cc0731231061e723818702fe3b1a741cf611d062c4a066c0cd1de6036c77640cd819a033c83148e78546239a002c00523b929161a88a44983f00140014aa184f23b8a30dcaa105aa307a156c453055a18d430d4fc98a4612da25ad0bb09693f0e25f84bd20d500be247802e9f83149c0cb402f891a00ba7afc69524a60a7a7a9c40f0ae9293601c818514993d162cb81bb0b1d22fe45f92b90b8d3c0e21d876c9db312ac08c4ed59daa39e264ccc9b19313b3e231841e8bef01d42fb4ecb837e2f122d9c59b043a16ca741cb270a7a2c1a648ce8319213ace5ab833e82db0d7c1ae816c9d2b153c43e4e9386be23aa6fcced90de12d8e2078b630751375e0ca819d0a4247b2153c06d054e4792538c4f514e1142e3d888750a1612c2668c1c108c245140158cd09bab4b7421743fb89ca440c92e83fa9b97166c3f54db58d02153c1d44d91870248b26c0d1290cbe1f4a698c4f509e62be268cc4f923a51d463a891b323dd337e00a929e80c7033c0314cdd83721bfa371c44d0dc5316e70381471e05309e0a28df8975b01c414d4b3f859a0e2a4a0d28f1282041c581411d8056006c08e4b37a59e0b2428c490b816a472459b410f9546242c0878b3e8697034c1a54b378d0e467496540638856018a59ac10702122af2031c44d00c52cbe06e81e896530bf414d4b238cc24bfa58cd07720b618d483c4b0d978a44540b946a78c121a9a57fc31f09b52bbe33085e095bb0ad4158902a9593195c32e86632489002607d800882f305e41b9491d923a2afc1aa88fa923b0d7c1a8891c957311c42358c30956719a49874a5f89ca34c250ac0f11429106e3358dd68723106c1c84833805220ca516c4551a311d66291875885770a2c15d435984ee0d624cbc52922550b4e8cb82d292c701c466e490f85e24a1a482c5fb23cd1ef628e87bc9197063c82e48658cfe4ac2211c0490845218618491d490bb114c87e4833802e3d4a413c66b1d9d20860a091e08fcb0c1c6ea473981ba1db2368c0dd0da11bce024912e8dab045408c804b112d199e2928596846301240178115142208c41e28fc08c93011c1d6843907a5146632a8bac836706cc34f85188a1b14342cccab907e20fb41f48e948a1b360428683f707e63a72286d09d07f23a4a26fc8cb210513160898111105d10b6164824e88133b2c151405f80be48c21ecd0f521690b1e3b586050d8a1cb211bc4f90c5211ca0acc1590b09084629c86f282bf17ec3a0415990ba1e4202fc1591646057c58684eb02be2c341088b370cd60564591853900be0b1c59a823715de11bc1ec8ab30682423a1ecc211166e057c58682c7166a05645918539046e2bbc23785810f1642fc8008b2f0f1e1b343c68799221a192426f423782be2c342048b1908fa08dc1a083d9156508de0af8b0d08122c6423e81591646084459b866b0a720b1c59a842d0cee1a3c27f8471046e1bcc20183630006258a216c15f161a05645918211166e19ac29c805f058e2cd4597862724b510262048ab30682057c5868211166e19ac0ac8b230a72017c1638b3508e2423a204c51f02be2c341088b370cd60564591853900be0c4409583d908ee0e544a98fb90d1a337a1ecc15f161a04ac0ac8b2304222cdc29c84c51f8508462168aef042214c40af8b0d11562b240ac8b230a662c6420488208423056459182c7166a11bc10885810f221b143c786cd0cea057c586872d0c0a350c2078ab3221a2b2423e835516320f64482421182be084458643d98d22148434d837d02b22c8c1638b3508de19d443088650e5a18f41ec860505a228b420385ff0ac6486404281e1195a0674286929b0a0f491414d44098d22148434d815916460b1c59a842d15de11bc33a815f161a218443284e9248217fc59484090e5a18f430282d1080e158c90c808503c2038a204c3bb02b22c8c23787c10f921ac420486150daa2bfc2c08403090249d2216c69126422414296859887b30b1c59a863d05b2265a0afc66702bd05be0f083a482bf209c482816f0a5a12e41638159164610b457f83d910662ca42fe869b0d221a4c59b8b190a6e057a1ecc15916460b1c59a84710a5a0f643a68401000216621ecc15916461d9c206923f16522c642fe83d8885b0b1c59a8159164611c4413890502de14b443884f9076e0f1c594899705c6372c859416f904e24141638b3502b22c8c577842d0a0e37340b7860516321cb43e087670e7248fc4874739876e0ee43f24507885a2bbc0ac8b23058e2cd42378827120a218443285310ace16043c886c50e5a18f430282d10dd248640f0899705b2141c516442d95de056459182c7166a11bc59b842d0a62017c2c086470cd21e34597879909bf179439c442d966e2bbc0ac8b23058e2cd4237816f163214dc80490b109f22bfa0b7caef0cf2056459182c7166a11bc4138905236a121c8b6840302de35fc26f8aff02660ee41a086d5085a182c0e587c90251258e2948598904f05f4413490f9afe2bfa43cc81106f60d0489884cd26020c243ec4833876e0ef43f2c87115fd1f8e09582448e731fac59446c38ac61ce2352c6910e810b1e0ac92410bf62c8c3528aff058e2bbc2348827059e1d0235dc5fb05e23b2c8f346a58cce4c7492085fb077a179c597859b0b5e1e7c307849d247e) (ReplayFast.packedGroup 6 0x4a62047c08f0096112208fc179083e030408f930a9d97198c7659284a63b012c1eb52e38cca1bdc252922aa4a30234027521f810e1bea8d7c6090f821f849288638a33b153c90a8cdd99ba0ea25dccb0106a22ee23a9c7530ace46ba7dfca4514420d4c55e4a4586ba29125cfc36b157d14261db85089137226c5cf8ade91370d3c44d4f55a63a2e641a88ad88837182420d4433857e3d5203cc07908653b2609b9283090a22ca4e2c97105b62712398c5550e620e642ca4eb5a2ee19926f7d33d11c60d4c4794dc786be371a6d2c1cf0b0932466d28c909a5307140e183a8958f2b1c56d4a4186a20d5c5cd4a3f947e290263eceb51d9237bc7df4aa38faa4b1c1bf919d227123b663e85371a51233e97188cf06ba2342401c80311d928ce519835306a22862519ca3306ba2a8a5f9cbf306ca2ec26a0c02b0912456a525c1db0746071c0e184d68aa3292c562835314510d6690f83591a82287222fc1df0aa106ce22f81b2a67b0d841aa8a1aa677233c1af89669b83370414e533981ba0a7a99bc17910094cd630087009d97153c7655291a5224cca5a5cab506a22d2a765cecb07514cce51783531595483e907838ca66324541e84a4b86a20d7452548dd93260d7c46e532f81e22d5a780c0bf1e014cb607e8338a6570114024819ca06346142d1903099f70e043108cfaa5230d7494849b586a226d2994c0f723354c9e05f92ff815a0bea8fbc6530cc2196432f92ff01e204d405f81c323ed2a7e54f8998a64b146c2a8c5510b250b4e1698002802747d4009532393960d5c4c851f78b4a092c6f14ad3a3ee2b4a906c68724192cfe0df8b3e9b83370414f41ef816203040f75321a222464a8f3c6810706479a98ec34f06ae2b1298dc51b0d354c3e00b80969923324463d530b913e11840bc5301890e4c2a97bc1db074105e6240851d02f203cc1b9496ba5e20d441ae896a9b3b46d43ae8d9ca5e326141a98966a5d33a444c7507f815a41fa973d0c91f5e306c0568388a5c70d541b0896aa5a3199434b84b0a5971a4c240866485a7027c16952b19e324612952c3c91dd515ce2b981c106e54a7e295865f098a12c2947cfa102863a0278ccf19096120fe2ba883ea50f20442328d42a4eb189431180c4802703c400951d390c23162713cccf1c4e10c2896c48922593f2e048852d033137568e98091237d14262968508910337547e5463fa1ae1a4434d863f223e2202933c20f04e549764ab84b48acb159445581bf113d44662ac9118a4b73c542075241a3b212c2790c69905451b5679086d48207040c9719184a4733c041c250d5815e4352919c1b7027148c605880c103d10bfe02382fea44b159c062522183c2076c1cc90c7245a03128dfc52b100a12c424290c89edf46fc9108fdb028e3dba910d1bf1c613fc61cd8b629f673fac9128ff088533ed47d684291f65486e07191aea4331a341d25217922a0c2c3a251e1a3c20ea28f7c823235d479e2ad83a8a3cb19fc2b392f0a19343240cd51d38a56201425884b7090a120c1e991d3008e432279bc3a91e6e103a8f0c7bd23d9475648a83d2a3a73b8c1e9488981be0bf2059c0b3017e2222658c8651961454629391508133037c04c46f382563eb2007c00f0de512d600784b48bef003c2fb4919801e24628e4c00f243500be007802e96c7003c5b1490b801e242a262c00f09891f5600787d48463003c118482f801e20ba896c00f225932c60078cb099e3003c67849a3801e268a8d9c00f24cd04ee007813a970b003c5c24e41801e39025a3c00f168d1a1600786848b47003c2d140e5801e0392177c00f05dd46be0079218a33b003c91047af801e1eba775c00f1dd5465e00791aea323003c8e45139801e44e2427c00f109d27f600789fc8e4b003c39247bb801e1eea3c2c00f0f091ea600787a88e3b003c38e42ed801e0bb2062c00f018943363d290cca2c345cc3d24f9f9f3e3eca8aec60107c93e7e3468f9ea2a3003c8a8513b8a9e4a148b083749bc3157c6f0512f8a9e20523d9c00f0d021eca895c32324fd378624388ab06fe204433a916d1bc1222600780c11111448630090f2a1fb146c87e511d86820dec6a18641073d353e10e8d4ea233003c66585f90ab61eec322931b0f5d1d6e13a8f0f058a103a284c0910eb6066c20185088e7f13ec39f51158c020244150510da3220a7a0b7c00f0faa0dfc90d82ef02dd1af61a8805e82c705840b186bca17b00a485e4ca5994a1daa882c51d09fa43f62a7858ea1eb153c20350eb9ff61cb2864d1eb033907ce2fc81f2a1770f047bc42f787360bda41ac0e110692f8e5f18134996b32d46c54bcd8b3e2f3285ac8070e5a3f162988fc4a09b409c7578255209942ce71b8e850afa3a0279ace611ca6094c73a4f2d9e6a380c12a8f2c8fbf14743ef490d921a3d1a84ece1704a6385277fc14d028e3bfa841c85f254a053c0a291bf04a6385a7c0c2551f0141e66f58ee5028e3afa83bc097032941ae2ff8740a0bb04ac7ba505581224b82815c5ff22c532962cd8ca4a00312ac8cd45cba02a172c80d4ff58a46163a31bc6070c6d3d8612c8e629dc7012c7fa434989020d22564c2c515913b7e2348471175d3b1e803868d201d392e97c927f1155391e29584b68de7464c25286f29c430e0c7104cb1a5ee48643a94a8f951e392a0c3c1871961)) (q (ReplayFast.packedGroup 6 0x26ec3db8bd6a6db0d444d9536b86a22e929b4c21d245d13de27b85f2959b24241aa8acca3630ee48d84a5186ba0d445284ce38c1a338a61dc21d145d308e6118c3aa6b723a41b086b894eb22b465f483d843e25ea415ca7515f920a641e882906ce20aa7eec34f159d010e0218fdca5af127491f92d6a287030c8a1520d904a397c7274b238cbe1964591510788fe48341e683c5220d4d3e2958017022643229a1d30f1035379e001839702d1096e0f2852704b522fe8c988be8fbf379c3ef4183860e060a8c6d18d16ae0cd20b3c2e106a2059a98dc1c5113d280639c83a48fab0dec34087d493c3280423789e0a49f14ac77c9343249d415e1a88bd8948f0d445234ebb944a0d4c5604af995f22ba41dc9056944f3aec513517786a223526f7c1df26b505b60b68dee9bcf4b7408f4dc79b8e379a8a5c30b229540d65a083e3147d21ce15b88728cff122c33f91771b6140b6343866509b60c8c0014fdda1323f740578274a00b40d48084e6fa05a401412a8e6ea5831a442ed513da17a44f2759c51f243536de3408eb31b6d3c7e16c900e965301d403880a9016a2ca2739c0ad1e3d397e4128e5f04a639ca90dc6910e451d168768744a2c3081c7c347758f1a1f0485a47218bf61c821bec37d24590c1618287748253072c09450cda43624d423e89368197032c8b090d284c7167413190cca48f49fc09c81b70f4d486e23d8479128512d69a784b4a3130dfc0b950eba4360e8a7fdce5107453af68758ebc8c773fec31d50ad877a42b28a5c4871b613cae09591409e2748f43154b558a462d547fa4ef58d020ce45ab83a89d9b13f486b4db5a5f21bfa69bcecd1e261bc268fcd1f1a6d34d6465859698871cac621406180c208cc2074c5f83720ea2621d1710751002e8c481bf001530366fc8f2a97fb479c3d74b55a29607a23c9cdb523ce153c8a7851b07021e4c986436586ca2ff45aa4b4f89562d3a5c9c4650ae92e0e75f813f1bd52dce77a8df6969f04749af41e99e8a07a42cb4b3d967a0dac1b48b8e967b2cf41b38b4e8e13340438448c9988634d4464436597b630341b28b8296a302bc058862e96832dcc5a8836b16822e4a62ec6e502a5310e62f8c4318b9325e64b83ed21370fe47514c979d5a0fc485548ed91da325a84cd2c105393f4e349931a9f8b426c74783ef21313e0e7e28e369903491c6404c8783623f4a2eac6690ba931de7c1839491db23b4643853318ed325e4768c969def11c45b34ed580ca2762629ced51f3130ee62983b91875308e1dd83bd1845397623d8dc29caf397472b4ef59dea3bda0d1c1e50842068434891df06ee483c46f41a18342068c16e8cc904d14d9e8ad802b24d544b625581169aaf070426b4c7d98fa343a6a8cd5704aa3542341c68326093d5e696912d230922de45b8f5707d63d6a22dc45b08a23a729b2cdff04a63802501c02b07a9278e501846908e2278a501ca0323ef11ac4ed40b3838e02ca509cfb514263892834ce7720da0fbc83445a18b4247da7dccfb9027e3d9a7fec52b0a5a0f3a63ec18704aa31f277ac3f907de3bd272ccffd1cb14d8e09f8f9ca07b0afc17d5039809a0f4a819cf79088e476272ece5d1cc20fdc8204e5d87f20fcc72e4ffda0720fbc81e4f6188ea274c1d14d2f9ec234bc72a8257201d3d868198f611ff94d8672a902507de408a9afc04b07a94d76813906f04b23aba9adc1e70f5d24369ad825712194d6e79d813f1f0d4d661e7850ca6af170c2865355879e137a97fd01507de40627e2cfc51fd13ef62e18fbca08b411473083ed1cbd41161f883f92089395e72b8e62a08f398c82383ef2091410e10c8e4c9caf410c1f590469ca302bc05f81ea9c8b394472b85ed1c89483e166920ea0cf39b475885ed1d4d335e238906691470b3c13883e7055d1d263048cd689bf137c4518748a417130484451a7a4fe46941d448a391460f9c73d50df8186482a833d0670c793f161fa8fe29027204c8474d11a1be3f146884917874a0e8448b82bf25fd35366a68e3e87f70ee41f183faa20f168c8c8886e896b12d43bb4fffa232164a25ac447078e14a42fe8fff0892011425a91a7012602c45f09106a277479c340851b0a9e43d49868463083e44ec0158172a29f1a0487a443f8f3245cc421843f229d2596240934d075a0dca342c965105e1a12284d125247e0414284535380ea01c415052af86be2b52787c351171d365e6cb8ad4959317fc68647218e421eec95780c48caf195c7878ac9081d4d463048ce2a69f0f1c3ef534d89023fdc44f534b80ca38129a4c2d51509295616c8a54906b415441a9114a68f043445d5345826e34ea9a1c1130222168a9a0c23b15b54cfe12b905aa51710c47758ccea44b0d7c35c51b180ca46c24b6c96d24f2086450e4a6988e229a283bc4710c6d15a62b492249b4f04e44a992832515302609c8953250602b40db907692571a440af41cd925607346d38c0888bf146c22f51198a9e4462526c0cf1499069e06c81a69d97195c7655329894a4ca21c8c51f072120ce0158832803b1a5c00e4009865600224cbc483132d4cf60c884a902310c9634a831585460c94150412580aa049213ec671062902ae04380aa846f19e411b41d985a209f2003c2b5000d069e0d381d8979b19bc5e6492b9256075c4aa530b86b6075c47f41798bf6) (q (ReplayFast.packedGroup 6 0x22ac86b83990d32143486b80bd0e720f3c2e188e69953135426b848b02f527c63b390288e5f3f1439789f098b7412483682571d5130362e183ce970717a45aa4825904a34ba5aacde91fea4d62526c4ed226d25e6188812b0d1a33cc91992831d3e3fbc0a48f5c924f12841ea47ff970637e460647b980324a8a3cdc79b0f7238f41f68e3e8f730fbc1f88ff28f373fb471d83f91fdd1cbe1fc83f1212d1bc682290468dbb1c74038892688b314042b542b788ca164a156c1e1018908a69958228854f00b415682b7054e000c04f84dd183a17a456642a7803600ac01682a6856f1a5423a824905961912156c16900361a44015802d056e483c15642b78dba006c015802d056e1bc404f42b78dba09b48a382b700ae1a4401683770e5e000c01a838709ba0e6422c80a3183a10848e081fd0bda45240d08277106d1cbe00d802b005a1bc677582af04e20fa434682e28dbb006c015802d13a60ab600182a79dd6228a11bc52b046d07a62788cfe835311fc27c8679260a44fa096c3410fa903ae4bc8ec2813b4d8481083f907da393a008c5e71d1607b46e9920909fa3f2432a868f0a461724242847f090207a45aa93190d3a2d5c3ab83430622004462d8039027e1ffc7d840398e5e3d72008c6f100223aa471181411c19004628a80c71c5a01ac5ac90691c4a383c74f80eb0352061401c844f054e04b41ed80110f72495c15682ab1d6232a47e240118072061403591ff0022027452681f526c246cc75342a78352145436e91d123fe0a9c03d809d138e09dc3cd936096b30fb45ac8e0a8de31bc46f28df69c5b38bc1f68e2c9d87304c4e682d914b535662768d589d1714ac2428481219139b697991e71b220312113d2970b1d08961138225230908f615482530479397e3328e478b7633b270eca8f03ae38664b6927915b2085c52d4d618cea4be46b088aa9c27013402383149bfb14ac402913f1c8e121497349b393660d444c44c918bba0cd2613ce7f1d0a140c71544d3984e324463944d189a2134c87649bf8e1a26fa6dac0af015a0e126b0c1c31b6932de8c98a10990342f48764c279922320225dd06f1f863e5c25d8f92904b38644128c2704a6397c25f8e16984f393c25f8e14904b209412c82571ac12fee0dc81bb11552d466808b51196e18ba221c14d0886051c77d4bf7817e2fea410d1e91d862fdc410814b1c252fde7618c271bf9294e5fb82df05b2294a5fbca7905aa2fda4f3c4e709d6279a70ccf73097e3dec7c08e1897f702b417e49afa10634ba4cfc99f135d295609b9075002e00ac25949f19d160fb474649c79e8239b409f8f8e92e729544b989c705b627c252acef114aa2fea62dc14d07f2051c78344678186119a4e1c9c318b605340a08e1ca69f06749a7819aa6934c1c05f9208a673081c690829a9407005c501520981c20bf28e9c5fd2181402e15f86e89ceb0fb473a4f739cbe402a778c2df269137960a08de49ad310b494086e89a1f3c9471e813f1ee50606687818107de35a2548ce2b1fa20fbc7e74a6b9de237c41f78ef280a7014c02c8e7c9027204c7424a6994d211a42358a9094d329a45354fc78d020dec8c688109e2f19548e94a93927e2504306890292f325e416a8a9292f325e416d8a089e271d0468b920898f33c4c6e6418183023f1c0c08c791e2d4b568be91c50dd1242e96a83a0916f04bc45b890b049516962ff85a5044a171a6e0d3391b814496349851f21b133fe892881c966f2cdc67f534f836a4c1a892d127224922de34388b6a49f0f1c927532da65a19929a6c6911dad193e33d864e99af072c8de48b58a6e13d466b45818b0222d462a51f1a3e209aa9a1c24b217a333298dc3c30796464297bceeb08894af610e92bca5d3022407152098ad60b92094c7c10252161261dc2df05aa28ba4bfd209187625fa904c219043e2662748d2e91d2208645124f3f8bb249526fcc6f11bf20a0c79f433389960cca77ac029060e3bd245bc3092411205e45b8816a2232f8c8888134997f32fc20b456da50e15b440852cf89fa44c295ac37925ed474e32f866323a531de8fa931b18ed47e61de8ae2a0ef13cc40746a38c1247e435143d987760f646e54dc38906465c1e48113096d12ce38d83d30965139623c84e51b853f7e3c2829e979b41dc7ef8bcc98ef147463b527388e249ca84cc20f213131de2408c7692db16b44b64d339a66017a8c7c08b269d3dae04881ea97d70ef41dd8bea8c6302fc060863099ff0e2c9674bad80ea2eb25cec3d526be43da563c52d011a2e72520ca41158d10fe304889d087e1f82643ccff190e3daa67fc1a9035a3e92069c0db01a63a0243ec5630c4621f23c3c787014d2b360168cfe8fdb49943f6819684b7096c9a18388924b2494566404380860c5285dc95506be2c7a819ca2306c223ea7ffc4b11e324ad42574a27a396289a586c5251ffd195e1e39032841b083432b49658a3a25924cbc51d26990bde8c782f6830716a40c14483890642ea0b1c06b02c5220600f8b0c8207265c08142b988c222020d9c2b9036502ae29680aa85ef0afc17b42118cd6084296cc17d25b11b5628e86d510094a4e9849292a6ef14ac3a0829726e74dcc0cc537590360a5c8b15373833a03cc8f653718c820e8a6e2cdc5080d4dbe1af917686070c04181899c924b0d7c1a889248f6f) (ReplayFast.packedGroup 6 0x44845eb8bdb037307c445441b1976a0ef483b41ad92662f5a0b0cac317a626ec2f3821d17aa01940b0879906ba16c42d98a49021a0edc0d68bb482c32f4c56189bb043a1c4413082d117a606c45618341239617e4966887702c20de406e8f6a835b041408386f5219624820c1c9bb158606e40c18bdb17a62e9c1dd821d245e1f0418c81ad17b106e60c18bdb17a62e9c1dd8ac3137608742db879f0f32178c3e0831917b2179c5ea81b922620d0427085b500ca2ed41fe847307c62efa18cd35117ad060e561888b030604b40dc418391522f4c5d383bb15862d144dd821d0b6e289c3d086ab1b1604140868bb5046e37543468182809f013c5a2823b0ce217248bd8bbf02560c6439a927d08262ed2027cb4506ba292411d867122f601940278bb5021a13cc38a8213091e12342cf8bd6891f0d7452485ff076e0ee477c8ba7221222a2246c80f0c1e22842898ac908f62f1a027c67909f211fc027441397aa2d145df818307c613b44bc41b1937606b60d885e717a9060e0c181ac872308744dd4385821a32d44074375919a2b0a0f9cac303730d5c5cb41b1968a08ec561917b043a353c23b80650e2a0974082810d020e1c445da892125f648ba0d6c1ad168a2efc09591a51f423e741f78e1a835b22ac5df8b45025623345ed8bbf0a5606b45e3853d1b4e3e920d6cc77113e1ef47cc8fa506ca1a7c6798463073e0e8416081ac830745ec5a28bbf02560d8c93f8cbb0e6a1e645df8f9d07c62f542f287b717a5013e8948ba7168a26ec2f285e917aa2f6411d846b059e497c7304031a1c618e2017c03125e619f44349105242a1bf408c8693006219f474a92f3220a21a431281b1018a06e490a87850dfa3b2c0f9913b0bca0e44017860125da2cec151402f83e600c4434867d25e6485437e854f2276179428d81b1261a3b2c74a86250f0a4bac34982330456060c5be92c1009e00ba0f9c031082619f48ce41b981c248520d8cbfb264900c690a88690a3606e4340865d229e153c8f381f30f2618ac0f1846306ea062c09d803080fb04344b340318a361a4c34d854f229e1a0432e862b08c60dbc33191e70e7e43f43c9916d026a112c3468c59019a494c5f3829b0062180c2df84de8063146c2a7836f0cc605f488284e10d3a15dc3498501084e15e4220871f102629ac018807d0d961ab43c0854703623e7c5168f9c83e743f4434851b0e7e44148a786810a9e1a4c2f487b317fa3b2c89d80dd03e61a3438f8a0318b2006496a41b98372153c45541b98372104c98b82cd0709117e9a388f48827104c90a81e502d9104e2a7851b0d264b0c246912f091e2e341b7845f0182118c0b99215082600a400b86d107361374676829a88bf44bc22f8b8d8a36448222fc51b0a9e1234247836f083e00ac22f8172891f19542479189075112362a7851b250a0dd46e2848d218a3b3a5c5d0531fcd2e2648a8c8a9707435c1cc88aa96ab34c43f7485b90b6017a559cd7d1b952a5654d805e94bf3f1c77a91c4941b210c02f4a09a46649fc1d14a078cca464492f49fb863e04da4f4c3e312f1277600692c2938317c42e58e589353419480d82591d0d26662c48b8292e34cfc73c45cb84aa172a2a4cdf50a922aca10fca3d130625a410f89a892bf37645058a95042e2cb2241c48325610cc61988ccc83e314b430081f083bf079c0ef837d25e603124aec4691ded1d963b2880a9293280c099492d8212041c5544919956a08ec4cc48dd86ce2b2a43ac5f90c8921ce11d8e5890bb3ccc79e82551c21142623d8508906f2e345c48607171517c62f88e8680c30bc42fd837b250e20443408cfb0f4e06ec0308fde900f01748d2907507291d4e4c6821914451c9e88589708dfb1ea432ec54f21ea0b341d445f7849e19f467a45ed9efa39240a18fd88b4b0e9481e83a08ae71d4c37e44578c1a18245064411a2021042224c5730ad50f0e2808be0875735542cb4251831221d207bc119022a03dc25740f181e24002120c50119f908e633a8dcd0e4e103a0f8c091047106b60f0891882c346541cf415d9f46169205ccbfb03e1027e04582a280b72364083898a80ab25241f1895e807727f42fb8f52801b1a5c2ff8055001a170c1478448801b01549298201003e0084349865d0cb2194432d84270bfe09dc5aa83c3252a09ac1368057001a0a8c128809f007635dc02d82cf228e06b4439400da4a609b402b80750d26109c13b8d3901120a2c0018035059e0ddc22680db04a60aa405c91470e3a0abc17283ab08ae06b400640b98c0a18d442e864513f605844e040558cb224b43498691040217fc13b8807054225740bb8d3923f6000c04f80a3006a09ac0b581a1017205740fc8241228e09a42f682b300aa20da0d0c1a10841201e2e188a28fcf11c477442018402170c218420d9ae64512100c2010a5a024492785ff0d36196c32886590cba0c948bf8b550052466c0cd420180ee333a0f4c1cf03d101869298cfb041a4a1c408875b00c20cfc0e282010f4e1e14482441b91ba28244ff89ef0fce1e2c85f841b140d1f9e50489ff13de14e43f389dd09d6201a3f3c9ff13de4d3450585390fce27a49a686011e251f9e9a68a0b0a72297c50387e7083637d450485e7140933ce84a920b1f4d2d562e386950cc9239e4738b8316aa179431348e7a632163c29285950a4e)))) (q (q (ReplayFast.packedGroup 6 0x412411d8aa7155a0b1c554402d805a017a018c469209100b62e4800507c2189c13e802d072e0d34105402d84fa17243138005226200b41d182d1069a413c48c823b156e17cc01881b90f821efc8b990bf1b92315420185310a6e46d4556434d8be613d40dc402d87c209f42e48627000a44c41ce81db03ca00b4105427d8b92181c431420ba09e41c412b8eb0805b06e42cf85c909e200b40bd80fd035644fc55e88c916062aa41b5827c805b06e427885c90c4e319c4648aa904763e2c0a385c90c4e2324554823b1ccd001633c913125ea35a4126842d049e348400c8025005200b410580bf01860e8c8ef800502f6281c243857109ad03568988aab047617241a68b0f124235a45888b9f01a924861a69131155608ec2e48b0f0bd609b476e8ae508d624842df8e5692431d048b186f520910d368988aab047617242f48b0900ca345451185fb069a398c13684f522c606e2487c12b07c613b47d892831eb924361ae896891ff0d7c48948cd877241f220dc41b14150fde76b896a87d30fa485083f11d310fa61f483f71d45230e18081828e633664398887691830d7c4a348a986be262a1a9ca2306a62afa392c72516c52286828805e854f0a9c8ee4899a0660d74749488b842e2a022e2c4b7096217148e348698b1a4b0a3b1c76321c1215e2ad8c5f244519163d780c5081e0afc32247eb8fd6354c73b47eb9dfe2432221c82708861fac0a0909c905f3e5409f8e76904f3cb49b2825904ae3ca23f5c4431aa51f2e05b882f1f111ef612c901485830b0480547b784762d823d9c47f26091e9613b86028f273f6c718814d1e351e066b789bf0fad1dc621d921a8473190437482bf04711cd62fd82eb0c42191225ac4eb0ee1103664d8c92880b11c4206840481ef0f1c25a8d81009203da163c47b20120ee42778531092a0b1c203441f9ed2107a07bc0f7096d1cce1a081688e6316344cc471f813a26fc28646fd812210c45018f8d21911bd627a84f31769016e02d8109021a2342356c8850d470eec1de892f020e2b8a34fcea91f6a04fc6bd467d849207fc964467180964b7408a8c8b0cbb16e48c9422789fa148c32d86510d26229c3ac8f190d1e089c69a90fb00060b4c17184d905924602329c987132a0d041f18979130510fe21f8cda841b1a4c10641e9821207a2312c3af124d186e60193388c1714ac6e145b18ca62c8a2bcc4f52385153e07d89fa8453007c34a869722fe08a41498cef037e1a4c921822f13ba47320d1c1a323ad151e27a91b08a1301347de448f89fa165a246c693054e481221fc4fb0e61102e1a08472860b06e4131c351009d06e61318a2715ae032c5928305226206e41a6cc0305ce243a0dcc0cb164a289c56b826313220194182913116422abc11d834d077e06e45938e5b06d6013a1dfc399085a38cc731814b028a38049328e16869b4b342168e58860b032c5928ad7144e17a458f931f0d1a264403285fb02d21a6c99e8e05060a2ba41dd8e7b0633129c1e7430581962c945138d0b1dae4b6c5da42638196179c59241b981962c945138ad70bf6215c2f38b21132204b455785e9163e0bc402f91db04c5032e02f885715ae032c1a087d5164e18241828b1f0b3a06e49388ae88373215c56b8a2701960d043ea8b27060a06e458f43058bca289c2ff80cb0c662b5c42b8b210c0e0d0489887d509c22c9c31386691b5e46bc3b388a904021d046868af881970d3458f83bf144e0c140ae8ae9176a2abc31985e506322c84126846b13221e9430380cb0476412c1dc87670816189c8209103162643fc2dc914b160d0c161df8bb5069a2c7c5578a27224a2c4c4c8847b0bca2c842cf86070ce20c1402743bf944e0d3458f85ff077e2ba40068700877f289c1a68b1f0bfe345c589840b077d0c661a68b1f155e179418c43bf869a2c7c55785e51642032c4c8434d955e16b42468b070ce60d341df8ae9087e2c9c33a91a7025611ac1dd84ed1f6a3eac3468ec125a510fe33983bf15d216743049270877f289c300852922422c9c027836b087d0d3658383bf15d22c1c5da8a27224a2c4c273834d0ee6209c593934d11310d365da8a270ece0d3467488fe877f2ed42ce84e7077d0c6618c8990891b16742d68aaf091a2ba423583bb0fd62a6c3cf8b270c16123c1e78b54891f2ba427c88ef21722c4a246ca27224a2c4c246852922423b84593804f076e0dac33686a2891b2ed46988e5c869b1d9c1a6850888270d3c0274391a5fe39221aac355009d0dd677383a3037649d218cd0d316410c3630d8a1683e70b6416d89d4830708742db8cc3061d013e0b085e9118605842f2902f172e2b0c5ea8bd9137607cc0c18bb502c2222c032810d009e19ec1a087d517b6183418682d1073e1ccc7248e050b7632da186c183176a2b0c086806503e605841308e050c3204643e5820119c62e9a0f9c1f302c22f6418685e517a90c3656183751376060c5da8161042e29242ff8201174e0ee41ab8b971a1a2f1c18c8bdb19c60c344f887c08633222c096804e83e717a40b0418382c240bc5cb81f32262060c56141f3a05e2e5c56189bb00ca13e45df81f317aa104c1f183411cf907ce2f28160835b1a347384183937617940278bd482c3060c5618bd303e605845ec81ad118106c60329116835b2b0c1c88ac3035a1e7c30781b10a52) (q (ReplayFast.packedGroup 6 0x5045ac8e2281ef398c0a581411c6648cc70b40d59556041c489403180ca00b400283e1226200c406a87b9049a03dc11d88ff155503de3dc81191cae398c136868b1ae213d43388e43037236043d640d580ca383c13384f50d162dc411d8e01049e4a34046ce51104100c601683e1226200c4555823b00ca0efc0468e011c0e35a45cf8b10811b0f840329131005a2aac11d83bf000a4a0c0468a231a2a2c242f48b0f05b2097c387853521a6017a046c3e10232148c898808d01aa36642f540d58cb6000c18b826d095e19241ce8f5e811b4b0c07b848c80630194016800522620d7c489823b06021c54109821d042e251447585ff006204646c08227253100c6707826709e64a6449a402d96162304002c0050062179c0168b0b04fa0d34032835d1506057c6168b0b1896043427983b91c1e48d474b402d806217a413e802c80630f84898803101aa13dc0468399072e046c9a687871f95046e1f086790bca14b41cc83970fda356c898822b23e21a6c3e2915b0f62135a046d13107c219e46a084f70bca125c3fc811b03b6023401480170c161b8a046c6790bca08ac6a0852d0266319c37180190ea6023477191eb090e456a046c08d24a21104341848717c11d4e06184d708ca09246bc46e387aa143208dc6790bca13dc24b83e1045644c43fc852d07464c9c78886e302661d4c00c87cf10e2046c37d82bb12c634243c947cf8cf235042f28b9d08fe456a3e2c52d212632b421e88708f27341441047539e2219e46a093270a5a1b8c3059185212643dc341848707111b8e01480170056122c68391dd0d063d5c0cb805d1ae91ac62f293588ca334bc0a5882689ef179401644d982f6110e07d8d2c8357110c6974171843a16d206ac005006205c489880d50bd606a40d58c57188213cc1dc82e320ee1dac1ae854309b2151c8158c94835700140189131035203542f984f70ca2309423480650355194627890608aaf11c475444f7987a11ac23bc0650dea3aa206ac5eb01aa196c76e4171a26213dc59885eb00ca06a457e84f305c63b74576846b077210043a686b10ece429491f8495093a100c58b8477020a4c04290837302e204cc34f44f78bca155c595806509ee08dc1e78b010f8a13cc74b44f79656194427984f509ee2c02328c2e31dae08ac4bf8e548aaf17942ab80650ca217cc75484710371194627984f515f613de27b81b88aaf19442ab85f30aa7179411b8d3108d6154a2abc5e50ca208dc1e7855700ca13cc1de8e968ca317cc2f281b90ca234c41718ed7045601942388e55215a4af2328d1310cf211fc9828d6e8ae301948334557846e2b8a2a9c5e5084e0eec11b83cf21450b5e1a88bc0806300c42f982d70c0217f41158065144e13d472a848989121d4c5844489843a222a16bc52d1a1a1a6c34882e30ad60b9474184f504c500c62f98005006217941a684890e8231241e7806505ae308c74b4489a2621a646d3806505ae31c40dc8c6d18560eec2358ea91c4605044618b7085af13d4754809f88e211a4617403198ea30b4637806508d606aa002c5c9006217ac0328005013e00c42e49131040217fc1a6874122c631240ae824d1d52398c11d895d16e100162f984890cb600c42e485eb1dba027c002806506ba0b5a244c09f22620f84002848906ba44fc2e48a3914da08ec279810d05c63cec345925e8913027c898800500620194082835d14720c0411d8715043a2a042448edd22520b8c2798a6c891317cc16bca8514ca11ac53f81ab89ea3aa204fc031000a172489886790bd6027c2b8821705ae035498281aa81ab3b74296869301a906ae33c9131035620cc8ad41aba262172433c855724be122426d83e1226201740ca81ab074645c43c188270f26052c69741aba64e037c0d5448987c244c42e486790aae497c1ce81db03c2213409980170f06025c4138d2f24ce0ece0a68dea85af00c404f8571226217241f086790bd606a432d865f0916121c76e83b30aa612241cc839d03ca47ac32882d7049a300c00c8fa30f9d0b5e4e187eb05ae019437a8e2f1cc63aa475386e31c49194633c8cb70236421400c827320f112262e484890cf217ac32d8edd090e122c331865f226206a43288cb725c642142e38389195919464108553891644c40998489a64e292a04fc09f05d20f841cb91310cf217242f581a904020574126855324b63c5403286f51d523ac4731823b12ba20dc6a38b7e813f17242f58201226206a40ae8cc50ca217fc244848b044a027c8c246518b9219e42f58201226206a48ad90ff0a19155e32d869701a9154e898884924f6154c815855705de068a2b8d1310b9206a403284d9146e08ec2b88a71087e49ec53d85310a9229da2b8d1310bd606a453c82e31dba298c2358ea889b301942f584f305c63b742f98a691d510ece1d99366892f44c476b90cb224a4d9c001403184fa00c424b41ab80ba06ac099930f0329125e1f0913104fa0d3424b8cd31b3214341e78dfd0d162e2224bc52b0a1a17a41e7434d87c244c434b848d05c6369c1cc84d884fb4394105c2e3055e0fb416740d587c244c4328936700060e643f684da800b00142f981b901aa439427a82e281ab035400280318bd200b611b9358800b172406a8005226200b42f5849703721a4433c8edd035223bc698820b123200c4578420b88e2) (ReplayFast.packedGroup 6 0xc41fb936d021a124c27a86792262109c2348d4122ca48ac7b14031800a00c401e898901ee06e40a085e9046e262c1e79164828344c433c8031131203dc0dc8983153e11bc0a089950296266c6f0898f058e06a44c5414b8baa0dac4c24141953e26242f28553132503de2f98030807b001401885f3006206e427a803985c60fda018c679226200f446891310062262c02d84f30072383a018c6791ade32cc4c481b908d2073c27a869f1fe6089c0bd402d9eb20fd47b14005800a00b40d580f70cee17942f3913102ee00c421f8cb300ca07d44a0893f0282197c2eb915b00be280c30483e91d6105060bb80311966050498881c703920b8a0a0c177006232cc0fa867700ca052c8988d410bca196c112822b1bf6071c86286ad1d2e050470f422580ca22342798109077a395435c8e97218a0f3a0fac06502ee00c46598e0f039313cc44641c7a2621364221872b0b2900c60bb91310cee17940e3865f0cc2456c0188a030a19071e0dc8177226219dc2f3806509ea383c171827d22b611fc2ab893e82ef44c433b803c829744c433b803d0bca01940bb814b1c1d05de27a84f3037232cc57d40f7835600b400280f70cee05dc6a2814b0bca04640328e0f09e624e20bbc14b0bca0f8489881770232099c35881c70a4a4364115866704ce0e7426c85d9104d071e89883e10cee052c0bb811904ce17940e3839d02f639442458ced19ea209a0e3c119038e1cac5018816838f046485d879b10f615ec2bf8f6482ef052c33b85e522620f846a085e71e46148c28e81770392499450a83a305a20d7c85d895b12b222d44a6417787c23c8c28e85230a5211fc898805d0fae12cc3c0870d12ae011c0bd872b18863d8463e885d12b6255429b894c829719dc2f29131020a071c44240f7a26200b433b81ab0bca00140fa80f702960ef408383511235052e002802d035603dc11286770bca44c46a0806503ea05dc6fd8e97029638e2112c6770bca44c41f08d4100ca07d408781771bf633b410e839902f608949178e891c3e1c44189825c844b19dc2f2913103ea0ef4449417787c208741ae88e91caa08941ce8177079e0f5402392e0844b08740a58e3081ef001401681ab00ca44c433b85e503ea04646a0821d1bfe37ec07b41f58f66071e23f8d6f0fae255c8ad41ab800a24720bbce4d07e6394a06ac821073a06aa049c1371412005c95f402d800a44c401680d5020a05dc04981f5038e170c026822b0d7617aa0fac093020a01140fa85c3159a32220fac177020a44c40e3c7d71206043c11d8e56821f24b4488810d11e1024e0bb81050cf20f8489881c703ea024c168839701be0bc4174828b044a240c49f893d1e2a496c30389411cde19a431c87c30f7e1b4c85f90d3113a0d1408742259cd63c0c3eb4093838e041433c9131044a024c73587d71e0602b4099822781f600c2049c22502ee071c69781f52262240c04984f3125a2442049cd2f226208ec136822701ba05ec86d80170126025414890c0844b05dc08281aa83eb071c0bb8105226207d469781ab044a089e0a5885e844b37cc00b817a83eb037c01f850c838f05b40e389050bd617fc0fa921307c219e4174839702ee44c4014872b18863c546bf894115261bc404e8c9704aa47f20fac3e1020a0e7441041c7838e49bc48285ea838f05dc08281ab226205dc0e38105044a00a413941c782ee19e41f09131038e07d412f81050cf234bc01883b311d100c6245802b002e00c43eb422582f6194442f41f58cc603ec8ad41c78cf235144748ee502823afa0bbc10522620b9c1268c03049e348400c8029015e02fc04981330c3632343ff88e881ab001489880d505ce0934601824f1a42006405780930c3605b208dca1914360dac5184093812605dc04a40d5805a19e4002913101aa00f413381c70236456c26d80fb044d046e8988679007a099c331847f023644c433c803d102d071e0e3913107c219e401e8827073a07d48ad865f1042209c1339131026602fc11282f102d9089606f85eb05f64b0c2ff8f030b8d07d606f91310cf200f41338017257e024c3008d3f0a19071e89883e10cf200f41338d41038e0e740fa8225058a00a42d5827c844b44c41f08679007a099c0e381f5073a08942ff82e90542090c162d15b058a121c23f838d18fa358c6ab438d904207142ca82c30dea21ea112c5e922620f8433c803d04ce071c1ce9327058a09f42dc850c83eb44c41f087f9073a19e401e8d4103ea17a42dd827d044a4c9c162c133104109f62458eb483eb08ac17885ea838f44c433c803d04ce209c0fa834d077e071c26b84d50cc609f20e3c679069a44c401e8497038e1e0c1ee41c78cf216ec8988d41198a0a7c1d18225058a071c33f838c892f44c467683dd8e5620821dfc679226215bc654434d8b822254115427d8cf244c41f0803d04ce089c245825f82f645c41d142279cbe456a0fac03d104e099c05681f50266122c07d8e5e83eb209c13384db0cc611fc40b811b8b862cea07bce0f1c120fcc70640d5805a001433c9131007a380479d83f11e7100f63d9811880634b442dc84b2805b00b4002913100ca00c406a823b020a0f8489883bf01ee0b9c1268c03049e348401481f5017e05cc09b89c30a2a046c74f8e25105e271c72a8e2f07ba039c0368279007a1afc373411b820a))) (q (ReplayFast.packedGroup 6 0x448486c817b800a12e41f0858f0b2e3d142ba839908c2000a0bbc16d0be6003208fd233234a164206bc005097244c41158783026e024e8e9803985c609a425f82ae806f3cc480e8940801b003401b80490072004c00284b91892024c06b811f02ee3cc448183e3204505de10b88e91e8e0964707411f8bce17949128f31201e23a416c893e81af0124006800509720f84898839d01ae179c99381391041035e024800d000a12e401c8c49006e024c00991311a420274378821704aa23a470740938a121432006c00d26ae003401c8acd1bf61432031ce0f1c4a04ac087400d8c02003434b912504ee00dc02480390026001425c83e12262024c8d2856b21ce39cc2b780d7023e0e5c87c8c49033e1cbc28a809d0a1a1bc410d843b086a095415a8b731d4e018c754411f8026209400240d7a27a3d82049c00509720f8489880930bca1a2c62480d7023e059e1038d210539047e00980050972413491d88ec81af004c00284b907c244c48d388ab1ad20e5c41240d1897211f496c90cc8127004c00283e1226203444558dcd072e4bd4049882681a3004c00284b92262024c068821d09a631247b340d1800a3cc427384eb1769024e25c8885021e24f410e867306021674499835f0f2e4334288400da24a00dc02480390026001425c9131224243642b5800d0126099c135821d1109024e25c8ced026e01ee17282e3097a09a201bc04900720f84296807b006e24a48928091073a43246769054806f0f84009803900f644c400280490a5a12e46d38037012608ac0868bb509d60b8c7bf91e321ca04ac1ce8a371e3e2db2049c217043a29ca01bc22b097200dc6248f30809300e408c807b009214b400284b922624a0c0098c491f1a0b8c86c80951caa407c1fa902480f7001425c8c4901ed012608c8a110f0608046764039807201ec3dc80930cae01246c04093807201ec3dc8005097244c4941852900261b84049831721b202867b780959a7a28f2049c013000a0f84898839d1ca20924412407b8a5212c425b83c70cb643641158005097244c483a80131a7a13b451e8f311efe04fc72a4039807244c429480050972369c69e80128073001489884ed012a28ca01bc21d0aa100b60958d511c49004e00284ed006e00b400284b9226200e4049801325064b7404a807b082e0d7c4c188a11ea102561719334802700e401b802d000a12e4898809520ea1c6c0094095806e20140498039005a00140c9812b10423c2468e8107266a263c04a81851d8a1ce4509409582563db476981b503720d243ac4093805a233a03dc02d25ba047c01b4039805a45dc4684037805a0f8400284b92262046402d803713ce00e446988d111b6236409584e31eee3c2429888e1225622aa01cc037000a279c016805b023244c41af84b9130606e409581cf1e1248cc7934037805a016c08c8005097244c401c80370126260c468812b0e163c242988137027248cc03d4093805a4dba009c005097244c409b92330126004a03dc0130b22005c0568525012900e6016800509ce00de45488d8805b00142768005097244c401685e5006e14ac6d382e30e82334c54f8039025626ac4d68bcd134e079424740399c4a3ec41f585bf1f5900de01685e50072001489880a1006e260c4ca898b025612e41dc83e3213e3ec487f8136806f26d400280a1226200b42f2838f00f60c0c01b407b8cde19cc4d54037821a202c3b786ab061e183c1a884790b5a05f428981fb006e04ac4ce403786ba0434405876f0d560c3c30b876b0a8a1d940a8815301a200dc11187030d5e145c36781a700f646a2050c02d0bca00e400284b9226226244d080a113bd00b601c802d136502864eb810d121d00b6016803901ae0f3c0d4913107c2001425c8039014234742f38193071e057c1158dfd1efe041425c890f0ca620f450240d7805a06a48988005097200e40508d1d1f5a301c68188970caa198c65f8428814304dc92381c6805b05dc01c83e1000a12e48988a9f01ae41d48958953250604dc09c8da7234a282489f8195005645b405f80c10a4e22ac05082bb083a18b47d9802d1d52419c4f0402d829200b206bc1a902ee05f41f09131071e3dd40e483971f2a035c0fa81ab1efe087c712817b0522059c7c741ab871e44c41f081a9072e3e5413b817d22a63e1c712817b05520a640d5421f9d8a3e5410986ef22c20a6a0fac1a903ea2a7a0e4c1a9153e07240fac22b1efe17cc7da846f151d07260d481771a3a0e8c0fa8f7f039209dc7ba8fa902fa3894068817b052e0a347628f8f00f60ac40fc86cf0d961abc38c822082f705dc41081a91a3a00e43a08d89263a05ea0facced052a20843a08a108393389401b80331efe0a4c76241c7802e30220d4c0050256064e89881a882ef0f8401c8005097244c41c78399073a48cc0f08177032604ac0d4d2071305064e13b817d1a3a3ea47ca82ab03263dfc71281a9035739a476241a985321be20c9c2ab1a3a05f419e8ec5031e062c37c82911c4a3db41a589c682ef12e4919817d045605dc7bf8fa91f2a0aac19e8ec50326063c60d84b702f7301c7d64177825624344c1414b8f5e1ba20a0c22b1e123cc4095821e81ef0b8c76e4005800a00c401ec98d06a226da018c00500624dbc01e80310be6098a01ec031000a44c401e81a9136900f600284f505c6) (q (ReplayFast.packedGroup 6 0x11fc34c86970a5214ac256886f0dee030c3f28e130965030e2d5874500324262021c4f9014211fc77088711ef21f5c34c869710de1ee498a804281431a1c23f84f915fe11ca04ad36b15cd02368c286ed022901ee0dc930b039e23d2031c12f0d0e3b646ad40558abe367492c40498b9617c201cd1ed24c605ca01bc6911dba207a009c4cf0fb10036100881e800b00b400285e5007100160168037001a004c00283e122620124345807b00aa2ed408680631b1248ac2864055a2620f840028013001a00dc01680490d1601ec25c8c4905c60254046835f1a7a25e44a9854f2466166402a92110e7502568988005002600dc01680490972312404a9061170d0256006802d000a44c40468b6d16ce25741fd408d800a12e401b802d18924184009407b8972312417181b900f602540468aa7156a11c41fd4095a0c22cc2046c4b913d101ee5548afd15c62c04095823b08de3ed49469048809317a40168039801a4d62016c50d009244c400284b90a56369c01685bf00721d02016d131005a00340468207012a012466f870d049a274c7b085e7091a1d04301829b0116063c8ec913e805b0f8404a80492262001425c852b1b4e004c016839d104900b602480a1001a179466f929f12ae1c341f0868b012a44c400284b90a56369c01b801306164b2c01687410d4a15ac03d402d92ae1c3418586951ede4b8c6ea802c814302540249131000a12e42958da7002600e441287410c864bf2016ca3d151e13ac0164095809214ac04a9157012a012432d85c10e8102562868acd001a40e2024c049001a143402685c30e250126286913107c20034024808d000a12e406180a10d160252061d131001a0f840248397091a4b742568d671915028600980d507c1023669084750bca1c32024c3e1009200dc00680052262030c050807b0d1603442f286710e1a023412440d1a262001403d803724be093c994808c8187001425c9131141102861f080130d16001425c9131104a025683a92830a9e29542dc92d081272a3c0e786b8809300dc00284b92262012434b851d0ad63c0404a80930bee128c2864095806e012428e8005097239cc1f086990d2e15bc00284b92262469421188208127012404984ad0a19024e1f08005097244c48d280d50025012600284b907c244c48d280370026012432d84810ad639cc04983970d361ba436b8729052a143499480d48127001425c803700921204780856b2262024c0ff8249012a1ee425b40938092121432d800d01424a8404984b7258626fa050c005097244c48d288250025025600284b9226246940068013104a35a42f2837d0e1a0922049c22b25421712024c049001a12bc4b284b1095e001425c8037001a439c2b586910ce101263ab8f191b4612c201bc0490a46163c2f983e10092148c00284b922623b240068013012a0e641ce848d0d3600dc2f282b901260d3441240939ad2093c061933701dd00de0248523226200341f080950732123434d839d012617cc00284b91d92004c7ff86550cbe12040508037045615d441280c3049e179c30140a187321fe424681e7073a36642f581df172615d42f080c3040e19f204ad2df0091024e02485231e8901262f98005097244c40249233234a1652024c00d000a44c402485e5079e024c08786ad09da1bca049c11900260014031c06509da383a024c119001a44c42868fa3049a0f840068013181a035201bc00d0c7e180c879400da262001425c800d0a4a047c0499131000a12e40068525023e004c06880d7012a3562006c00509720f848988037234a00340dc84eb01a2004c171804910420e641ce89c300c61a6c02f85fd0456050406a882f040e271c05080f72316046c232846104f21d0c72240f78ff248846b440a19ca20ffc12785dd0dd1018e34c852d0a3e39cc2b74037800a0f8400681b909d6034400984b92262018c349851f100e00dc07b90e500be08ac05081770cea22ac203839725ea20920bbc0d1001a00148988177143628643f18a3082ef03441158005001a13ac009913102ee3dbc51e895f043204ac1228ac482ef03441f0801322620e744728d2f040e41e2050c3e101a208ac0068013000a44c4410814101aa0e641ce8b83105e081c4e189c70236099416c8aca806f0f84031851f2262001425c88070d2600340dc84eb01a2004c36a811910421a6c39183991ca243c45c185fd0c5a08ac0a0803711d20864442406381a2001400681b909d6018c07b822b0a5a44c425c8da70026028400283e1037213ac00984b9073a2e0c741935c80c700141f0800d037213ac0688013097244c4031928302321ee436c8d8102ee0e7472882491a5d05de2758f6f0d7228f40e7905c80c700141f0800d037213ac0688013097244c40bb806310423b6c1ce8b83078e3a0c25d822b1d5e09648134177a25604dc09c88ab00521e0c05f8e8304924132068c3e1001a001425c9131224a05dc0dc84eb02f614b42948119030a018c8959233248e22ac43d80d108e224fa031c119000a06e427584b9226220845c18e831f72018a0c2c17b0a5a14a408c869702ee44943008005097244c48d28e730ade2082068c119037213ac25c8e831ece043c06884b482f700140068177037213ac89284b922424364741856b1bb905de89286010a4a43041f2817a801b00342928177224a) (ReplayFast.packedGroup 6 0x6fc0e088aa82eb16b4663416f8d3a01b401685ad02de17ec034934d03de3da443286910446110434e806d005a4d3434885ad1a16280c95c81750302250c49b84e512a1088e69f82218a1a06ae34684de82df01a49a6816f02f217ec33a80af0c8905e63dd92e9018905be3dd85fb0d2243543c28d0b05462b346fd92ec80d319d49638b0d223201a46658bfb247a0312016c69d00da00b40d5817902dd06b68f3834282f316b4348868d02f24d620d5c02d0d3a01b434880d1841e1cc2016c1ab01a200b434e806d02de179c11185ad04420874346871e835700b434e806d17f606b41108227044608740d5879f0c2a0d445ca804f0af22e92113c69d00da0896107887684472c1456b8b1707b22b9a110c9eb13e627641ec89f6819f250c4a7894b07b224c2016c69d00da1a440168d990e6a14bc34e806d0b5a331c0168865044202b47108cb1019d088634e806d0bf616b466386750c8a1eec39080852219061692290bd04e905be34e806d0b5a05bc05681850472083433a85fb0d2224ac26f876d122a40e415141858d3a01b42f38e21070606120b7c69d00da16b40b7820d8b5a4d520b7c5e70cea435c34884f909fa24ac88881ed09be19c469d40d18d3a01b42fd86750d220014178921d194e1cd45a380b1041e2a8c0b780d10a5e127c92241ab917a06ac1dd8c3483572d2445e8c82819f033c5fa8af6819f01b406785e71801033e0a3806d041a2b5c56a80cf03562b9a106c3bd028e19d40fd84e1194a203a0fdc005152d05de0368147000a10fc2708177162a2c142f2898f162e0f8c0bd8aad1ad225e443941c9847608320bbc00509fa051c21f806d03923134086806d18c6051c00284e113ea07ec0328b77025605da0e4c147000a17940e4817b134a2de45b7806507c63632106c68d1cb107260a384e10cea0c448d38d6903921a3403741c98ce604ac0e4810d08f249f4372877302a6131c03283e313ed07264f28c4f04760f8c7c24177a4fa3172036c06d16360d5c106406d82ee01b41068357041a072410683bd216e216c0a384f30f3e1e6430787c123564b5c9a68ae6841b05dc10682211b2e01b41128e91077a16dc3d08619044606c45124225939227944c78223800a138474885b484432a34106c177041a2c6c6288c05000a13840b88a9e841b08344e4817713ca051c1108819025908864d281470cea34441de81770b5a27cc0a380050cea1a4421f91a721860f3c8a0812b13d508360bb85ad028e19d4348820d10aa2bdc56a812d077a34440028aad037210fc8d390c3160a0f3c795420d9b4208746ed4207843a001427085b483b313f40024177834e05dc0ec8147000a13f40dc847109f22c1442a8675025a469c3e88aac83b305dc6c941c985be263a0bbc1770392051c0ec84730b5a07ec0ec847302ee069c4f581471d9a27cc0a3847321ae392c103812b1349081e2388fa083b3083c1a18177068207261ab89c882ef051c2d6821d00ca0d5c0bb84fd111e00145fc84ed1caa07240ec8bec82ef069c0a3806506ae19d40bb8207234e08341a18bf9115e2d4a106c065041a087e740820f8d1a0012106c14708e22ae42949121150d081e23984f9000a0d0a0bbc1a7028e0d5c10e85ad040e102c0168bff05f208ac0bb84f51d8d081e0a385ad1b3607ee33a834110220dec6a185eb0bba46320fac06508024da43a641d9937e0eec74b41c984561a4499a41c79a5647bc45541ad88da18720d5c69106ae0d6c87288fc8353064c75d41a796360d445e7419f9b36364a0c9c35d148d061633a83a91dea4b548c6417b86f6350c1a08a5e82ef40fc7fc8a56828f2f4458e4141835a39da08fc4cb20e903ce67381d904fe401a044c64105f101be6328b6f10e627aa036cda115ed01ae048875e80d317ec0448762806b10f4656819d01e6400200fc01f0f6a21141a78840804300bc7b8401f80d6007c037806d023e1a4c01080a3006a367c106401f80d600142708141003e01a414387f30d36042428d87cd10a501a600284e100d1007e00f802080d301a47e9810d0f9a0d7c400414180d6001427e87fb1095047e034916280d70c1408f8141028e01ac034835f06a200140bb888309f221fa0bbc00500de12e45c584ff10da1fdc399874080d70014270806b00de212c27c885108fa14cc925877d0d9a29343d185e70fce219a0a3c069000a1384035806f00da1e243e6877f0b9a051c08487f302ee211c296869b00be1a443ca886b10b217d42f287a282ef0014270806f00d60ee43bc414780de01ac3c4877d0ed23eea0a0c85306a2221a08fcdb300d2343208dcf431f2204fc73840cf8af21acc6e5407f819e10ac208807e822b457c30486470bdd03de336874881df347c687409d813a1bc412982551a5e39d4906402d803a13e401640d7992a08ec5c0402d805a429a06acfa11d02051c84640d18bf60bc46e08876818749a415140a1851213747fd827480c73744117404382d24cd200ec0a108fe13e4021801d078e018c32c869308e63b448164063803a17fc02184f9014221bc2de9353220d00760618e6b09f211fc78c80430d0e018c068869308e603541e0809124d6480c00e40d58d0e18a2068c0c31cd6010c27c847f1e320284031802d0d0e1bdc6cc929b1652465c10791151915018e03181148187010c27c80a10d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf2059c1e521be02cc41f4171a3be4c9c7888575102902d60f28edd0402068c48b83971e220a9a04ac00504f202d40c9809502e2058476e4171800a1384146823916362a7c0b88c5084730a3400284e10472263c57b81b900ca11c48564239800a13846d081710521064e05a820703263082103c00504f206a60b090e4832717a46198ae7000a13840b889d8816b02d413c852b000a06a486c81618d1a05a205ac00509f209e40368b5f15ce2e946188c290fc6051c00586a5186617fc3ee406d84f2067c39981611dba0d0495a80b5032601b49b540b59dba475c40d902b04b501b60c9826302c2064c2d6806d016a08e43e48ce3040d02d60b0806d0b92067c05a81468473185413c819f0e66058476e85e9186e001427091bd033e0d040e583a106c605840c985ad00da1754103c35104a9064e13c819f0e66058476e85e900da0014270834110aa2c6c573812d08d6051c2ea8ce306c61f2441883a10c2a335c0dc416180da172413c819f0e660d042f590e502c22c54573898f0776372c3cf85e30c1e064c57b9103160a336c2a381b88327058458a806d04f2067c39985c90bd643945738341259e11cc18283d91609058613c819f0e6601b42e485eb06a22f240b08bb302be064a0b0c19f040e26e2036c06d0bce0582036c1a700da17940b0cb1706a22f2a036c28d04f2067c0368239068205840f28ab91d0209941a8827e84cb01944dc416184f2067c03682390c661ccc1a092b5000a13841d083a505a24ddc9ba816106a2099211cc52d0e664362036c63300da067c1a08279256a08ac74882b5047216940c981e5037249cc02f42b5833e0d0413c92b5056a475c40d825b81be096a15ac19f06822ae480c42b1837213bc24a4299878a0f348c841618b5a2ecc2028160852b28ec0958a7c85230d444dc428d97920d4458a428996ee17a45bd4255979217a45e7417b86823f1c12a817a850f17a44fa427f80ca263a13ecc630bd231a210cc21923e509e613c83511b0909e648f835f158109d65da810d037109961e7802d03661fba12fc351019d061e8ba8186816b17a433a812d06f602d492d425d8d1a404a129cec1125109260678351036702640dc406783660d5c78740258cc62f144568ff68047083c0128005004609242f4858b17f619d4129825d048a019a12ed2871a861f5405a862a80cf19d46b480671fe21172129c69113c6137c98185b925a6093e2668be28493008c00281ab0cea0014348870d079e255c27c84a102f6485a012c8ab0732137c4558399000a008c91e8811049e2d746e686750d2200942df85c30d36117425382531f46384c4b540258bd60f3c253911280472fec33a80050d220df40118dcd102222ac3118b5d07321e1412f85e503c2177426f870d079e44b448a895720721d6c27c84a1026a141c0e3402386fa19d401182550492009420785e5073207fe38684de804b0df401182550492009433a8ff103fe494c5fd86230d520dd43c2829b02d909562ee8d4280470014011834106f60cd48cc926c8047001433a825d0dd2008c7f883750d1a2fec01192750cea001434885e509be0f3c48a84f904a9008e33a80050d22009400a80230ffa1fe4185873b09bd0976002858b06fa2fec33a8b5d04ba099412f80b710fa3e242f285e717f619d4002869103d613fc13a86030e8109d632f869103d613fc262918f23aa3c7212fc25f018909961be91e50ad2097e66291ee84bb0e642f280050d5207846d485a704aa13e49aa42558b1639cc27f89970fbe255c93040f399ce03cc5508eec838f11740e34253894e1a4499842458b86137a11cc1e1221e021c44886fa846f3c141d4422791ee04245714223a0024d120e8c1d1130d084617992b2841b13a410841f389fe00120f3c2d7161507469a08aa4838f1ffc99d400d801a0d620d9cfdd1575007e00f81b2824b007c0924187803e48da0c0c01f239d05e600f86c082eb007c8b3416788ca1aa475c414ba0fa170c80c40cf9dbe013a052c30d03e6298416f898081430af419a409988e245a201dc559007501be6018166805b0eec8fc400b805a0d6434e806d00162fec1bf93710dd1002e34e806d014a00b4748869102f202846b481c702962194107806f03021e7c30788390016342c41589e510e62daa005c69d00da00b40bc81c702960744348820f0c861a6c43280a50cea3a440ba85ad0456001400587410419002e00580990a5e033c254818683a3083c0ba83a4838f001434681750d3a01b405880a9227106064998c831516348c4fc417982ea19d434e806d005a4b1c0a580a9041e44e20a5d1ef1d6e052a0bac005005a1a74036817503ce162c0e341758d3a19d403680a5005a16b411580a11ad2083c0338ff108ba05be8a68974814b1a742f3806c814321e42b6402d8d3a01b42fd802d269a01a405282f1194e21d430f862102de05e45a3878512c2241406180a082df2fec1bf87a6814b00b49a680a5005a060434e806d0ee21a74036802d02de1a44685416f8d3a01b40168069269a05d40b78bfb11760d541de84ef0446074495742239fc61a347f541818d3a01b4016934d02ea05bc0f78bfb01821a440c08d0b014a088c69b83bd1175088e34885fb269a342c08e92ec83031a74036802d269a05d40b781ef17f61a442d68d0b14064ae40c080a483df) (ReplayFast.packedGroup 6 0x13f41e785870b7e43ca007c04d0112162c2ac84fd001e1c5c01780af058200ec06e803f010e43842fe85f921d6031491692fc818b0e041a180ca810f03743488b7c8077037402680890b0e162c01a83e4805f013427e87170112161c2c585590ab600bc062803b010e036c01a841881b7021c22086fb1b1243a201dc03b009a1a3427e800f019708ac08c839126b608fa01dc0dd009a022427e858b0b7200ec0b74089809a022433a84fd01ba032c1e785250b26337406e804d09fa032c1e785250b261c5c6e68def03be17aa065c04d09f6022472584fd0d22032c40a91d3004605ba065c04d09fa19d404484fb01ba392c34883430b72032c66e8d3a81130224346804c8113022491e8dcd009a13ec27e802f0cea1a4407080db0b72037206dc0890cc2013427d84fd255a280c06e4089809a13ec33a83a91b9a0dec8f3923d09fa003c01786910076032c06e868d06221424044851510260e44070833b1cb2274464392d30236114406d82a9030e08f2070c5dd268503760d5804c8197464c8cd81aa80d316e4332404d800a003c1ac402190120d74406400f80420374002802f0cea1a44286804d0b86327c566822f21da081410180e1019626fc59d858900d2003c38280110bd5038633385970a460f5a06ec0210d220374382852509fa008460681aa81bb0084348802f09f619d427e8c8101ba06ac1e7804d1406149430092f681bb00842e181aa807713ec33a86911c96479c5f14021a2ba0374010803b09f613f407080ad0d2206ac1e790ff205605c206ec0210076038405680a9058222948a885550b2e148c333850d21fe045c09a882080770084160802f0cea00ec00290d705fa06b42f492c700d21eec66f850c8077008401784fd09f600ec2938699058219d434880dd030a0a8206ecf03035500ee06e80b70ab200ea06ec4fd01ba0054013912107a206aa06ec2c10cea03143929222807748f46e68675075200ec0628b85244500ee6e6867507520bdc15b4021805e19d434880dd05363c8439f80210076163c91e84fd030900ee017855b0075008601080af175a4544077402181ba4b84017800b0cea038c2c581e3075222e4010868d0287204c5488503211639fc1f7908081c7038c06ec15d21ae00140a18699053a2eb40d680dd02ee156406540dd82ba001486b8143035a1a6414e80af01ba16542aa8193048604d20c9c1430a4e148c0ae80dd023220820bbc0c513fa43720aec1430b0e48f433a84fb0d320a74291802f0d2206120a1c69121b2050a0a3c3cf0355050e5d68143028e13f439f867510ae05740d590ff02e304d40b7c68d1b0505760118b2e828f13f4348864b205602149a683cf0cea215c2f592f31cda03141be834309bd050e5d6800521ae163c2ad8559028602bc0a38e6d0685051e07786912056192c2f5401b8032005c00d808f0616124433241438f0a165a077c005103d032e4738dcc816b1bdc64540b3966a246c08688f2812b0d44741408f8032006c2d540798a3e002a037d16303ca00d2035c52703ca18040358ed701223f2c047917f045e0c52005c00b033d01b603283431c35002e04a8427000a138400584f9016611a403685ad077602d2036c06d02de025403783b9019601e40a18b1b0bca03ba0a1c09500de0ee4059800509c2203c3b585430a8d01be0368005001613e4537406d800a002c27c809500da050c1dc8b6b189a17fc2f289e500de0724627414380f202cc002800b09f219e404a842709c201b4065815d0bca09340a189e5153e263c4fb880f0ed61d9c362877519c6051a0a1c06d000a179403c80ef16f6072464240ef80ca02540598469000a002c33c84e10802150c2f187910f9242d439681470c1a4d4464140cb812a109c0598469000a002c27c84e1016b0f3c3f74079812a02cc2348005001613e4270806d0c6617a405a8c4d05122c541dc8385101e0d74109876b151224142a28078816b02541dd8005001613e421385e9079e45bc059c0b30609002e05980b5001605dc0d380ef019605c463d40ef812a11a40c980b5084e02cc011827900da001427f852b1b4e03bc2558d8f0286068e3468f82832702cc13c806d000a13fc2958da70ef505de005827900da001405984ff0a56369c31985e9050e4874144827d162a0194544822b0256085c70a40b580da02cc0a380b5155a06e458287e3158102d605980b504c505c60598c6100da2dd40958279000a13fc2958da7012a17a463f846b1a364b0c54340b5812a11a405a8171012a051c29c8469041a0d8c213806d091a0d441ae81770c6609520bbc279000a02cc27f852b0ad601b46d38fb71d560a54032906b083505c613c8005016613fc2958c6306ba0b3c9618a7c816b0254234800509c20eec0fa89eb012a11a400284e1077607d40a380b30ad601b429c89a5012a11a413c806d000a02cc27f852b1b4e04ac7db40b384f2149c036800509f6369c27e80b516d627940598c46816b02d41a889b9012a0ee405a810d000a1384407876f06a2185c036806502a605c40958b4282e3001427d8bbc816b09e4293806d000a13ec6d38aad131e2c14059c06502561a3470d4095800a1384036809509f613f40598b5f15ce3084614810d025649f43728ed502a502ce103827900da05dc34e80b5000a13ec0c980b302e1064e00284fd0a4e)) (q (ReplayFast.packedGroup 6 0x1a3410541c187e23fb20d8cd4d1c7a0fb471d41a195de31620cccc2707de421c7e785032101065e0cb8e7b07de41ea0cbc3e707ea39f2018cc8b095d007627c8031003a0d0c239401d803a13e4018835883271a048c88664830b01dc0d5417981c202140d588a703423bf207bc1db055903b60c6869a81cb05e4005819303320392068c1f52115025e70283eb1e99020e06d808303b2001404b858d01a203b449f85e926b608ac39180f681db020c0ec80db00b6025c06888e905b2003c4a080050396138408280ed23a624f430490370f861ad435b81b1042e089c032815508d6050409092d3017a3ab2076c1d90106003c4a0805b01b6025c06888e9110a09ec49e40d183b2020c002858d001e25046cc90c310d224fc442893d0d462a6c235822706a202ca04bc0db012e0344076416f87de405207bc885079e1a8c12e40ed812e17a4115808303b24d6c002805b0d1a448a04bc08303b224fc007894101b6025c08780ed218602cc1b5893d01ee0d44235822681db020c0ec809701da001427d9327027205ba04bc341012e0e820b6ca93219e037a04bc1d901060d0407682d1000a13ec00787f506f2025c177816d030a25041b1893f127a1a9c29e891c82db020c0ec805b127e003c4a082b7127a182406fc0651d0d025e0b68083820a020c0f2875f0a4e025c0b480de812f1a342f94083820a1d7c0f2881503f20e948ef8849012e020c38e911e812f04143af806b03ca149c0cb881503f20e948ef81c11162025c00d834122a907060e085e9228a3364668822d183907e60f28527032e070442482ed08c2379c0f28527032e070442482ed03420bd4035875f1162025c00b81ac81bf0e9434d80df052e16920fad08f0a063f420f1c1870115077e07081870961074e0bc80e9001507262808574838b140424841bf8a02105a0d6c5010711002e1ca800a83570dcc00541a7868e002a0d0c54d0015067e2b1800a8333157400541938ac2002a0c6c5210015061e28e800a830b146c0054179890e002a0bbc693001505c60e2824e80ff113403f40198032384a01cc1bf007105ae00d925a82c717a43864087810e10b205cc00f017104b600d8c78806312e401840cb8a52120a043c2c906610186184932c80ab369489392768037006c030838f06b2006c1c7805512562b42030c5e900360e3c02a85e700c217ec686800b08f6021c7aa8a41077a32947144087801e104c00dc5e900c2331c043812d0035021e02a806112561a4476b808717d617ec686800b15a211ec2f3800f01962b6c5678ab30561032e83b876b0a7e0d445cd92e5171d021e2f48f5480c3006c88e835880ab05b400d8061103d00967f2868d1fdd006e33a8055004a1a442f385e90196006c1108691010d023e0478ea508aa3a72047c44f089a3a6a02ac0550cea07ec6b0808f09921bfc5fd85e90d1a057609e84de811f19d40fd81ab019619d42f485e70d22245450183d500320c2c0478db08197015433a80cb09f22a5a065c055004a19d400780cb1e6e2fec91c86fe819701542f386750bd21a4406590d71ac234ec99090010355051e348811681970d0c02ac055000a13e472580ca827b3b0469d40cb800a1a342f4869109be129c7608d3b0e46008a043c91507a9015634886751d6e0154002868d010e17e42f4800f09fe088465880cb122a37ec108405580aa0014346816280ab001475b800f05ea32c427f40258cea07ec33a80250d86051c0ae86e9104601541768a0e80ab01542f3868d004a057437481470cea3acc09e85e9001e1a44240851d06e6220441981631b6a02e426f8b891836375a0b1c0230749057634880550a3a444a02ac6751d6604f402a800f09fd051e75985e90aca051a09ec6750d2229d420f40259d66009208bd0ed00c5009608b86750bd2179c49584810a3a159444083b5072a009496541178bd20f3c11040eda4320012074c55f0015038e2fd840881c3120400540dd81ba2a6416f8a5c81bb0b5416c8c16818b0b545ad40c38052005c01588b6812314b4048819b0c021a6c8bf83248147343400540958cb63c5a045c36f0015021644f800a80df0c4459e8bf280b3001434c869500de06aa02bc5fd0c021542028c7d30eee3464894868d0b410106028869500820a7492982a30116415413b838f06ee05a4136805705522a7402c81a10746470446f80ed02e90166349838f07321b4400182dd082a40ec8dc8b4d089605d2020c0510082074c042404185e20ba4028806b01220a2c05181d3018a09ac2108041031a3324133813d04d1010621082e503f21a4c005869105ba150420a8d391abe105c157844b059e05ac1389147074e01642be80410566058c02740858d2e1a5418a917f033101460b480dd00a2000c04286491145021604280030d2e1a4c34a80c3053e367c3b090c8810b1a5c1ce829304520662028c6970d261a540358277071e0e649b98397235a1fb40d0808501220a3c1bb826d01d2468c05188df23821b7417280510c6632e46ae817880a307f407486930d22196c953920f08961f6c04a805081bb17a4100806b04920b3a035c52700d64b0c06dc16100090316349903b1bcd01ae002806b03b2051a044c1ab0009021e296921a809b00a492e403b8122180406182a3158e33b4945402f8bb2177c332400f809a06ac007804d0112) (q (ReplayFast.packedGroup 6 0x6cc2f485fb079e2bac4c4822b143e00b40329042807f001427d81b9003211a400484e1007e17a402a898915c62bac03283bd00d205dc07688f7044e026a034c03f0bd2001427d81b9003211a402a8aeb00122b8c1de898900362bcc270923f0ed61d9c29f878d19ca207404b8a1e80ab00fc00281a9007e01a402a803f0036001427d81b900121384044806501322c0c4848941077a026e0e78dce8133001427d81b90012138404c88f925de1e2c1b090bf14420bc43ce868d0bce0e7c30292b715f9026600284fb037213841de81e9247e1dac3b3853f0f1a339440e88e3012f072c1124089807e006c00284fb037200244c5899b03d22342034c009007e17a400d800509f606e457d8b2d120207a402ac17700f21c8a01fc00509f606e400c84710012026454f8b0100ca01a45958055007e0f9c044893f197a05dc0fc4089855e3b7202ac00509f606e400c847101321dbc30b80551dba01049994055800a13ec0dc801908e21384004805480d3001427d81b9003211c40048b01077a00fc3b5853f1419015649f8907039e055a01fc00509c2002424e923f014624fa019ce0507de3d3200cc0050032133427d81b9006600fc3488177133614dc3468dac807f001427d81b900660064266803f1022266c03489950012138404485e9153e160429b83411316026c08c88d100b6025c02a409b8bd203b497e8d12811300cc01f8069000a13ec0dc8009131613844c985eb077a0154468805f19aa11ec4b58087831a3662034c005006600642668811133600244c585e50bce264c54f83bd152900fe0198069132600fc2f28994807f017c00284fb037200cc03489930bd22a7c00c805d0012262c26684cb09c2181c2cf86370bde1f042018767034e32f491f803f00b501a600c805d00be0024019898b077a001400c84cd0996138466a884308f61e7c005860f031a49dc4684019803200ce032821e8033001400c8032807f00244c583bd0772264c76e89888067152c346928e803300fc082880d003205f400284fb037219e40e581e10312063c0c882cf0d1a3bcc740803300d20e6c831808703a615cc35491c908c60342043c0091316001427d81b909c20e3c4cd8cff01ca0a1415286ea80d3001434681cb09c20e7c168816102b22a7a01fc20f25a50066002868d001204649694009800a1a340028089094e021c0ec801d003201a404d803f087202b4004907f0e96050c085400981120064043806901360f1c00480af803617aa034c019000a0224253808702d21a6c99a82971401006603480050112129c0b4869b03fa02242f485fb05e200640714069800a02240b4800900d218cc25380cc80d30014044800902d2129c03480af019b4bf434d40af8112001400e85e700a617a4115801b02d2129c25584a1010e07641c78689015e497c91983ff1cb24b4c0b080cd08ba040c69280f702362a3c4af845b0a7637c4154828302e90586321869a80d3002433d8005011205a425081610bd62a7c03485b9078a0f342e180650cca46446358dec82c3002400e8089000a05ec33d8169094e12ac250808703b217a40578e51199a05843308c590d3617e44ab4161803a0ffc115867b02d2199443093130176058404240698cf617ac41d829900d105860818d2512be14dc5474087800a1a3426f852b000a021c0b0869a816311c48fb40878d2a001425584a10a56076400e868d001216fc0fe8d990e46190c0b1834d04e63ebc1cf83a5016247d404380f325a611744bb846912dd07f600492fc806b067401a82fe83f301e434d41f5a326466a0f5c0790355031616c80c483c740140c58475038f3c3426f419b80ca39f20c5ce792022096482d4185831207b20b7d0a921620fc475540ef8a5603ba0b3c0730309056e0328e70821703840f14107817e44ca031c07901c901360fb823708b10026002868d09be002402680050d1a076425584a70942018c0f590f102b606d40db800b03ea4b4a081ce491efa04fc7974063803a001425384ab0bca076434681db001212843a080b1033647d42f3806321b208ac04fd2d300fe05bc724407f951e11c49498a9e80c7007400284a7095617940ec868d03b6002425087410162066c8fa870d0046018c96991f50bce17940d980f71c0a386c73e8e491be2042c04f84c107b63a1422c850f1cfe1e9403f409f813e1eb207bc3ef26c63d32058c43d0c92062c01181ab08b2050a057c22b027a47d455886b9072100260028089094212ac02685e503b61a3400e85e70cee0e8404985a5266a255c0048c59044500260048d3a809b0014346804d015312ac26f404d800a1a340ec804d016202b405780a9121603dc1d0404d815a17940ed80050d1a138400e84df094e040c6bd804d026a4b4a049d2a9005d013674080a903b20e3c00b804d19da43640b990190466024c35c90591fd24b4c083874705c2418a081c67703b60764002868d0bca137c25084a7015a02a40b380170056013467690d9046605cc0fc8103027a03fc6a58ceb005e071a0fcc0b1003a001425084a7015a1a340ec91f5027205ec83f800b0dbe06620b9c0b1015e02a407b921e82cf02c400e84df015a02bc0548135020605cc07b813c820702c400e84a1094e02a40fc80850356059c95586610b52040c21741f9816202b40fb81f583320eb41e141db82d2) (ReplayFast.packedGroup 6 0x1406e406f800a01ba145c0051c3901b6002806c8513001481a4067800a019a006c0050019074600281d0850f00148a14285800a2cfa141c0050e7909fe002897284fb0014651427b800a4802046c005011900de002803680f7001403d4279800a2902052c0050149004600280108173001405c40eb800a03aa13bc0051ddd09ce002934884e30014444426d800a119a135c005241109a60028b5084cf00145294265800a267a12fc00517ed09760028b3684b700149834259800a25b212ac0051051093e00291788487001441a423d800a0d9211cc005168108de0028b3c846700147aa422d800a226a114c00506b1073600281cc844f00149914225800a461a111c0051ba5087e00286c8842f001451f4211800a28d2107c0050db502060028080841b001446b4207800a3862102c0052511080e002911a83fb00148c141f9800a34020f9c0051b7d07b6002913483d3001460841e5800a30520f0c005139907660028ad283a700145f741cf800a2b3a0e5c00517e106a600288f4833b00141c54191800a304a0c2c00503d905f60028ada82f7001456f4179800a261a0bac00515b105ce0028ae082cb00146074163800a2d6a0b0c00505f1056600289ca82af00144e74153800a28720a8c00514b5053e0028c0a829b00144d8414b800a2e62094c00522d503f6639853718d903b66bd8f5b07e23832072c5c32575038e002870881b700140c240d5829e053479240d1800a0e1a018c0ef01c200c40ef40cf800a0c24014867b04960cec8dd9198814710f437c409ba0023b04344865c80fb028c7f4807d25a6035499e8dab0d36137c2df8ec080fb033c00e8cdb00fa1bd4846407d800a033c66d801d013636ac689807d079e3b5c1ac407d800a033c68980f11e9e0edc74080a31fd206dc66d92011a021e14779930720c6007403285e90296170c54f828324de01f44e240cf800a028c7f481b71d0247d46aa813524663d3c07e814d211a033c27e81ed0a563c2a067c67b1b560c243328d130b72280a051ce81029e0524947908d1e9e03c426f409b800a3a040f681191fd205247a7409988e2311204bc005033a4d3c9008506811300145d0406b830e01ac0bb8d990222044c96187411dae061c07084af02ce05dc00e92fd1916399433b884f122a042c224868f063a1f2a035c177030e13f476b81790312165a034c0052341015e27681e680ab001491881bb03910106002881e806b00141a14023800a2b4200cc21d077a0e12002c20f000900262dc88be800b00641af8009000a046404480b326962352002c06b03ca0014011934d144e00140358023269a00d4948806b000a008c9a686911dba025c02a8550800b00d400c800900820c441a8835d000a2ee4527810d00d20262002c06b03ca00641a8804f03960014270800900ae026c5dd8ba31d7a18245db409b80ae00641a880410622043404cc06b03ca013c00481cb006a05f400284e109fe033c25c85851af61e3c0c486b51fa205940a8405780d6079400c8351009e00240e5800509c201a44018fbf021a33fc0bb80ed00aa015a020c0990c0a026c06d800900d607940e5803500320014270835106ba013c0518b4b1772293c5d7866d0082160c07685ff079e092446640a38146034206dc09900d6078401a8069241e3382068c06b00320d440f2804f06ba00240e5800509c2290c5d18041021a33fc07685ff00aa2ea2051c06b00320d440f2804f039600142708ebc81370264302806b03ca072c01a8019000a13841a88be91006013c0348ebd1761026604d8099001201ac0f2803500320d445f4804f00aa2eea04dc099001201ac0f2803500320014270835110062eec5ee820100824b0c0868249032235ea04cc06b02d2026c0f280190146019474080990a5a01a434d822b1c922a3c10e821708e21092051c06b03ca00d454f80a3016211c40348a26814700d454f801921221824913409b80d6079401a80190bca05a476e809900ca2a7c05890910c1a24ea04cc06b03ca00d400c825f1d01025e0048fbe81130d4400c406b81120e840048005012e01ac02084ff09be0f3c87f85b9260634ec0e183330265025e01a83a1074a02242198009000a137c87f93031bad0226002806907420e9415f803505f605a40b98edd01073b0426f4035806a00fe0b490e4806b17a40049354803300143468009006a046400c800509fe020c0448f4b269600fc00490028113002401a81190032001427f8083007e0f3c70285e500ca26544c6805987c63d3201ac0190012001427f803f03ca149c10791d702d21a6c26f9303006900fe00c8009000a00fc27f868d02d20164860406980823b5a01fc069007e1794416406980d2025c2928088812f006400481f280d3233c00c889900ca28ac00c8009000a13fc041811907c6382a01fc03f0032002400284ff01b622c202ac471000a13841de87e90f1a04a201fc0190012001427f8525011200fc02a83bd00d1022606d90d880d300246e340558032002400284ff0106003c270805f10861e5c3cf90bf0d8e178c307849d13162bd458180650cd618240a983fd09821a8201fc0190012001427f8083161e2c0423c83bd14ce017a00cc00509f606e400c8471007e01542fc85fd0c0228bc54f800500ca4c24115868d1c91015601f800509f606e400c84690012)))) (q (q (ReplayFast.packedGroup 6 0x1433d806308b2041c0bb80e1199a07b48c6406387c213fc02e80050cf6138403180a913de31b407e806503ae05dc0708085030e353408b81b51c92061413d81f90bd61c8424440a987c614e40cd89fe80c73a14032908707c627ba02ec3e103ce323c0b28c9d03ae14e450280651c6e038c7424005800a0f840b4807d00ba4be408f80630bce17a40cb80f10d124a3472c80a9004a02b40538649156202c42c9820d0586019485940b1886a0c62005c085001601e41e740ad80fa065c7fe8195001619240a140a9a46606dc00e894880c700141f080a9003a19e427d84cd09960174058816900fa137c07880e514063c341e78133017e02b40db8d2904be33d4031802508ba050c1068cf1032902c600283e1015219e40b484df0bca03c42e185b9251a133c07d8133017e03040e181b71a5218bc07f80b0819b280c26f40b184ca39e47a481491fc102a60028137005604e406083e1023e4be44a986df014f050c0d340998bd616e40cb406f88e211a40e5406d90060804492404386a60d6c6cc818d11f500ee8db809900f900660b0822b151e0a3c803400580da006411380050bca01b400285e701520f8401d816104e6010c12984308087179c13983e11a764c0c26f403b80fa01b400c81b9000a179c05480430076019473880cd08d6415a021c22b151e448a00cc005015201b400c81290086007407685e70162179403780a701a102c6058807c808704a400285e7008601f4032846908e230bc4578b6680870f840368005025213fc2f385e501da010c068c22b2526448a058c3570365029e0488ccf08620eb49af406f9c4e08aa00cc0050032179c076816280330064011801d03b201bc095812280df00142f3816e807f3b5c1144019807e00142f383e109c203b454f85e50032064201fc0050bce03b40bd4005815201b4002803f00de25ac2f4816907c2057c6cc83cf180e39ec053933d1ad9029e7cd8e7b027e3d2a037c06d000a00fc2f4806f159a40e426f406f80da02a4002803f0bd201bc0b483e108ba137c7fe8d9903fa096c09e406f83fe093201fc07d016239646b4842d1a424a046018145153e062c037823c800b01b4054803f014e089c00280af269a35a403e81611cb2035c147845d1ce2170c71a403f807e02a2053c1c102de0016054852d02d2034400282e71a42300c053818b0422137c6b580f2800b05a476b8e5901a20f84270816112e2117410b82110bd6170c11d80051faa05020e0c0a9015e35a49a6816102de091422e41b187de01f20b7c0ed153d051603e8471047a2c62058c14502de02c423887b7187905be54f8c4104762d9a0a2c46908d6035c54f40ff81a203fa054c14502de02a41f0416f80da061469d4101820246da0a2c06d021f06146c1406d821e0f8427e806d0232003c6c18c5322aa0a0a087c00f07c213f4036810f0277046411f410f9282043c1b48109851a0424011406d801e034409d83e109fa336c03e814509be03940b785e503c60f3c11c809100da040c0958a3c82df003c0688cdb00ca39f41448e78828b05a40cb809b07c104ee03e813b07c205a400782651cf2314c1fa809b20e504ee00780d081bb03744bd815705b62a7a080c40d0c1a326207fce59200a012410b40f5a58a0782076c47100f9033661f89db05be074a065c7bd20bd02c6058807c818f089419a406f88d201ba062c10101fe1992006c50d001a3e8a037c06f046e2da2012c1b107f20fbc012408f82de02060408ea107da3aba040c3f91ac90086299853d236d001e094807d01da090c06682230bce03142f2868b0a1a1294167801d023a00d43f2829504a2176c07a831f0096175c94e8eeb0042020407784650892337c18d85c90196097c09d80c700ca3aa474e8e611c463a3404784bf000d032e62d920d07e23cd2010c01d0196333c13e82970041020603e80ed019a1a2c0628243003a094401a82230a1a129416785db063622ac14d81c100961f9407a8eeb02160c7c14a811d0bce02243aa8081135e0a4c29e8144853701f4345824301da0b3c0628223019a143402582510bae4a74252811d0bce09ec0c790d10a0e08a214ac31d005d094612180cd00fa03b4167868b044600d42f2850d04a24cd41144251816a198418e8da8848701f434680ed0536088e06682230a19070671e81c11fe5088e03e868b019a03b416781f5022a0a842f5411581de359a066c68d00f9031603e868d01da03342f385e5018a04547c68023052a13cc851411580fa003c07680cd0bce031401a80690bca1a2c167801d01de4c641d585971e8a143425287e5023a0a74017833f016a094417b8707022a090c4b54115894a14c4077801d0bce2a7c1118055266a09bc0d59079080604544be40cd80fa0b3c14f80cd054303bc6cc8228852f316c412920d09120a5a14fc68b0a1a07d67c685b903e9033607780cd0a190316007807d059e19dc2f2829b003a03bc98c83ab0b2e3d1401a850d26521f9408e829d005e0cfc05a82f7104a4cd4062429d809619dc33080f5063a3e24775874f22b10a6e2f28f8d0a1904762e1929a80130474004935e852f0fc472942958232008c60384f3077a10c40b080eb20d905361ab814c852727b40eb81d8828b42c40a28fb6852313c401140c584fe12248064005800a0312147c00514b10a36002845e81bb) (q (ReplayFast.packedGroup 6 0x4e000800507c2137c250867b094e051c00786910956006c00b804724da01f40098103012e01fa005c4df07c2128400586df0285002626f83e100e600540138077001218941ea87fd014d0026019807100ea01cc26f8001001e006c34880050cf632bc22385fd0b8609f42968cc1001203cc10f8ab10fe100ce05b8027002a137c00083e119be0f442f287fd025900be197802988ba04a200fc005010616c2000c4df0002007c1f085e91d8208fa000c0050002336c00f81690bd2193c082803300b6192c26f8a03005207f409a802f1a7500a600f80010bd2001432784df079e280c66d81690cf600a462c88750cc200f4002800119b6007c2f381690bd219ec31890ef22220cd2019c03b0066000466d8005003e17a4327804903fa033409a4049803e001400085e702d217a4327864b05d6240c02481c70495012600f807d0c82065c0028e590002007c2f4864f25760122019c105000a000400f85e702d217a432780330c96240c01d864105d6137c78692bb0496270201dc001000a193c00f85e9007601b422e403b800a0004327801f0052137a019c001000a007c2f4864f045634ec26f802f00521172017c0050e6e028410140298bd23c341e781d510e9007e0148033005e0014000864f02d200ec2f5805d0106014c136803d0bba01ec4d4806100fa007c7388e490c6a24fc76b929281073cfc002405d99b647d405d813504be0414002864f1f8224fc0328e711c6e38ac16f817f0519014e01d8033020a000402980bf04be020c02e82251a75017601d80050002193c0368001005e00ec019810500c2062c048805c81070414002864f045634ec08181dd26b50186002864f26a9014e0008005007617ac0b48033020a19ec12e866500a6091c194807b00c209ac69d407b800a193c036d2bb09bd0186017818b00c201d40388bad01e60952030c033020a000402e87a91a75017601980050002193c4a080b306ce0422029c0051b520cd4166819c807b001433d800119b603041438be3066900ee00085e5000a05a4019802f0c9e137c2e1803b20562a4c01e826d02d900f60178627135100ee002800109be170c01785e50066193c0b086271352232408680651a6602947384029800205a401d85e50052026403e40298052001433d886122fa018201dc0050c9e0332019c3e10066020c11f4033807a00bc00083e100ba00cc2f281690076014a02ec1610b5a08ac0328e49040e087461d8e7080b33b5c1e7402f800a0004327802f0bd605a402c805b20564bc4086872680b300041f08069153e00bc0b485eb007a014c04d862708ae049a029c16119b63d0c06e805904fd00f600281690002193c815813a805f179401780f480670f840b080eb1b2a3d0c04d8fd6805f00143278023005e11e401983e1077a138466a805e80670f841de84e1021a12643b5853f1086489a017ccdb0079007e1f780ca800300040204013830a0f8469d86e1169e17b40d181cd00f60874106400180ba0004036801f000a19ec009813100660f8427f800502d20cb426f84a1005d004e002816900a60cb42ec80050cf60f840098be280a7001433d80339bc6178200fc0010bce0f8402e806d012a01f4139800502d21724188805309be026c019811b18a603dc06982ab1d0e386c229863501ce06bc00f81811d0a12e40714095800a19ec19c830907c234ec80084de81172a7c238801880db017400080050cf60f84036808b066a0cdc60c919924da0c1c2f284df014e3ff47718eea81171774000406d8002001402e806d037a3242036c001000a05a402e867b07c217942eb85dd10c20cd460c84df035a2f8c2668ffd003a022c34d843726a90176002805d04ee01b404a832f1a75025600283e1012a132c28c406d80fa017413b83e100da007469d84cd006602a4012406d80020174002867b02d2024c13b85e503da02b48fa828524aa36a202ec0010bca020c1f0400182d20f84000803b8136137a000c0a30bd6000470280a30002017400e80b100da00ea058c6271d0e34cc08688c88147137c02e8005018617a4319800107c2007480083cf25763c340b48e05084e3924058828b26b638dc13d80a3044a080c125826f1be239c422e8e7915ba1d42058c3e11c0a00742f483cf257609d404881851b061334859400180ca06c402e83e10162133400083e100fa137c04d80f6816301740028d270162031c84484df0bd20f841348fe5200205247a640c7816217a402e80051a4e0f8400e84df20023d34549824f018e278c03e40c7800a0f848008f4d00024c6c1e585a3099e4d8a058c05d00020f8400e84df018e0f3c0588b64818f001469383e1003a01f426f8ec1079e03dc2658131014e1d740d6852d011502a60a490b304e9017600283e109fe19ec0b4805d015200a41838c5909be1284666405d82d2001402e85ad0cf602fc13d911107c216b40ae40a980fa092c06380a9032d031e002824b018e0f8427f80cf23ea2d5c04284df1dd6050a063c3e109fe05a403e80050cf6005c62c866109be0f2405491f5026a05c4042819901820902054c3e100ba16b47608005018e34ea031c5ad0bd5017603180ed00c60f8427f805d0bd202a403e846903960d3c76f40a9878e137a031c05d0bd2189c080841301be056202ec08900ba018c0f081d900ca2312031c3e109fe) (ReplayFast.packedGroup 6 0x1bc0e9846b029d00060148001000600d48db800b0372013c00280e1030e05dc33d801d0026077c2578105023a001c01280d9003207b4997872f06ce0db40ec815900ca13b47b78e251d3e085410d83db07be049200cc18701c2004c257817702160eb46b3869b086e00c2001c0050026000c0ef4005800a0064005801f004e14ac008801d0026000c2588021090a06ec09a81c9050e1194230872f034a30e401b8039007a0d9c01d89bc807b055c01dc06509da419a01ccbdf06ce079201bc3e3005e42bc84d90aa800b006401b800b003e009c2958011000200748db806909fa3fd47a280031b0e0724459828708ca11840d28235187200e40028ca0807313f400e803900ae15c201cc47d0cde0f8c2cf85d30f56184c27684c2803300dc005801f004e14ac008801d03ce006427e8ff51e8a000c6c381c911660a1c39781a5046a49340ec83670a922f0a01bc0010a624c64182401f806a00661828001802613d401b800b0032000407780e103be041400380250afa023c23081ab0a1601ac114400185c600dc077867b0aee0074070816703be12bc78c8105000e00942be80811d72041c224932f075a464419f8001003d00de00e857708b2023c29b8088803315dc00e81f92316004c00c808f004214dc92640038006088201ac523091d00ce565834f02f500be0098611245200bc0198035003a2f0c002c06509da001201ac5e900be49240f48023077a13cc6dd85b2806718343088be4805f184435e402b877a008a014c0090015000614a8000803f0c9c00040038096004400f80030bd20f1c1e288cb00521a440bb81bf0c4e0b4c8fd8c1e8053012c00f81150005007e0c48da28007000c25280ef003e05dc0d584370e01007e001801f086e082c380401f800603bc00f801b0bf2009c0c7844480434c64010808e804f00740c280552631000e25280ef19160ec473288cb0e1a004400182d3004e1a6c32185ea80070004345820922fa000c332402780021c3400e8d710d1612940778c8b076239944658d5505a60274332801f003607ec6cc831b24ce1cbc83c820e803f17ac008c0010cee1a342f2801f004e076c1108cdf137e004433880b5098a00d418e8da9017a027409440118002179400f82210e1a337c346802701de12c40089240804f000400f85e50d1a4d6200fc1db007e010200cc1df01b6021200bc0651c1e380c27982668023011c008400d89e6008a004c0410012004c007801704f607e45fd8785237e005c00d800f04e60064009801f037204a40068291001e06e400d8c5b004e08b2006c041002e04a405c801b001e09cc00c80130d223b5c0148d2f04561e0c2e0800d015500a600f800f1a61007e0198015002e006c007827300120064009801f0046003c2788262803f383c7a382571e75005e014802f00820024007824f0032004c410801f002e0654015865100670d440a6402b80020c8c455831f0d2200aa017c0010012003c020824f0032004c34881b90052075c0bc882106460c7c00f88ab002e0654328802b808a00ac09784d1206208ba015c001064622ac33d8d290d222d5c7238be28053002400980251fe6035471e401f800207bc19191f501f233dc455400980121a4433d81f504410026004932904410026014801f002619ec34880ef095e0474020811102260074007801b0bd600243f283c1011900260008013020a0064007801b0d2219ec00389e3016a0c6c04e825f001100a600980ef095e1a4408a401f802603bc0208111003a041400c800f0036059c00f8db7060e182c1248006803f000400980ef02ce007c34880410222044c00d831b0d0a17aa013c46f00cd007e00980e10cf61a4407784af023a059c02885b905324b8a00cc0010cf60c8437482cb0bba05aa00bc00f003609cc160827103290056086802280271a340004009801e0022005c0350001002602688aa800b0f8c74f40018002003c002801b049201f2002c001006e002426f80010036001433d83e10026005400b80f1015e3644005872504e20654020400b89be002c7868017003e0064014401f800200140ea832f0dd1006600080050cf6005c694801309be002c5018f0d079e0024007869107c2268c8d98663065607ac45584cd0099005e000800b09be4aec1e7800f00361a441f08ec1021e3b5c04f401589be002c50180010d22001433d90c7002a159c232819f015e005c00f92ab075e071200bc4df0016000400d826d2576001401790c6802b000400d8fcd1b99004e00080131156137c0058a03001e0f8400a803909fd005626f800b079e00043488a03002a01e45b240138002137c0058a03002600560f781ac80270f84000800b001e03a427f400b8012137c000800f00361a44002867b07c2007425084a70956051c0578d910fca002c0f791f5003e19940628bc5035a005400b80131c8201f469d81030366278c1398785043a056c04b80ea802f042c9528efc802b00040f781ad000a19ec7b4819f23c1002e0008691000a137c1f084a1003a02bc33d84a7028e003c00d800b04da431c31180930342117403e8957266a022a005c001001e0f8426f801d0956129c250800b00560eb40d580a703ee49b45fd8d3a8017137c1f080010d2200142508009015e19ec2538147001e006c005801303260f4c99a85d902c2117454f80ed0031))) (q (ReplayFast.packedGroup 5 0x8c200dc011000e0d740a8401980023efa008c0010046001c0868007025208746dc879f0f42183c355830f0c9a0ef424d40078252001c00d800f8bca09e2003c013003a06e40078007004a00440178b2d0bd20082008c019003a06e400785c9001a00440328eb10a0a007c74740118002004401282d5003a06e400680070bd228a403282e30c96221408c8e0e804b00740dc800f001a001c01285e9165a00bc03281410c823ac2012c019003a06e400785c9001a2ce401780650062050200cc63300220b7c2e4800d0bd6006401386330026004416f801d0372003c2e4800d02c208146ef902b0c721efc1ad90bf1212248c479401d803a0094013c60700bd009600d85e90065007600d85e9004a0034008800b0012007459c4025803617a40068011005e0d3c565801d85be11c431d87c68037001c5c88010801b000400640078452001c116801b00be00740f88040803b0004016801b0022017c304884301920a0200dc001005600a40008b03002616b403284f3124a0b8c02c8e96800f000400d85e7000e2c0c59983bd0b360094279919f0002006c581923f24ee0072012c0010036001c58183bd002228c40328ce519f20862003c5e704f2009401786690016019433d80110726001c1de84f3118e009c3f4879f0dca1f8430781550d4248fc24a81210a6205dc1b88042804b0004017859b17561f843cc802b0b5d0076012890880230004008803502ea17a40bd8161004613cc00e4035800200d40bc8023077a00440a982590b6e1e643e087a10c3216b411585e702f6058416c8ec704c20fe431e403582fa00d40148172806b00042cd817900460ef400882590b6e1e8430c87970a6a16b41158669005e174411a806504c20b44009809c804f166c01783e30b9d0046014800102e6009c2f481790bca05f401780130022008c03284f3003200c61028eb0804f00040ba801102e6008c02f83bd10861e643e080271a9205ea013c00102ea017c0bc8023077a210c3cf860f0062179c0f980350c82009a018c0010046138491f802524ee06a2012c177010d0046018802502fa179c0188173004a05f4008817b0026017c000802302ea0ef454d847108d606e433381ce804b05d4168802502f600d600085fb02ea05e40118013077a019427982e31d2e1a6c95d83cf08763c82018c1790bd205ec2f2803102f9009631980248063000400985c9004600c400780091ad206e40e884ef08e24122018c0010c66004c2e4802302e600bc313802780ca13cc75840258b92018a010cb3905be05ca00fcb3911ba05ea00ec15302f20b6400cc0650281001e0008022800b00040868a448007) (q (ReplayFast.packedGroup 2 0x1c008800900060d440a54003800217a40948013000a01041008009001a0b8c815800308ed00261ab8006800b001c002800b00122942002c96b000e0d5c00d8019005e001c00280010bd2004c0b085c9003a084c2798065002e3ac469790172389007600085e9002605842798065002e395480b87831956) (ReplayFast.packedGroup 1 0xc00780010466008c1de8007025208742db879f0c1e00146de8182800b000400a80068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38563 : (runProg 6 (evenMask 217) (s38563,get4 s38563 0) p38563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h36 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s38563 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4091,Z7503,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5174 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5627,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2818 126),(R Z6735 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z271,(R Z4384 u93 93),(R (R Z7748 u28 28) u99 99),Z271⟩,⟨(R u30 Z1087 30),Z5279,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2115 121),Z5827,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4946 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5379 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6160,Z2295,Z2295⟩,⟨Z3491,(R Z7043 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z654,(R Z5072 u84 84),Z654,Z654⟩,⟨Z1597,Z5491,Z1597,Z1597⟩,⟨(R (R Z2475 u46 46) u64 64),Z6448,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3750,Z7216,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4191 u90 90),(R (R Z7547 u99 99) u104 104),(R u65 Z27 65)⟩,⟨Z885,(R Z5198 u90 90),Z885,Z885⟩,⟨(R Z1921 u117 117),Z5709,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2860,(R (R Z6757 u68 68) u99 99),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z311 7),Z4442,(R Z7802 u99 99),(R u7 Z311 7)⟩,⟨(R Z1127 u94 94),Z5311,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R Z5865 u117 117),Z2164,Z2164⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6866 u68 68) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4972 u93 93),Z493,Z493⟩,⟨Z1372,(R Z5398 u90 90),Z1372,Z1372⟩,⟨(R u126 Z2384 126),Z6232,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,Z7074,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R Z5091 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5520 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6524,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3783,(R (R Z7252 u28 28) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4259 u90 90) u93 93),(R Z7607 u104 104),(R u1 Z45 1)⟩,⟨Z942,(R Z5222 u93 93),Z942,Z942⟩,⟨(R Z1972 u104 104),Z5744,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u116 Z2911 116),(R Z6790 u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4646,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5332 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R (R Z6012 u68 68) u104 104),Z2207,Z2207⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z550 12),Z5020,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u124 Z1427 124),(R Z5422 u93 93),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2417,Z6300,Z2417,Z2417⟩,⟨Z3611,Z7114,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5112 u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5554 u93 93),Z1743,Z1743⟩,⟨(R u116 Z2599 116),Z6616,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3827,(R Z7297 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z4298 u90 90) u117 117),(R Z7691 u28 28),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z996 u28 28) u52 52),Z5246,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5789,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4920 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1203,(R Z5351 u90 90),Z1203,Z1203⟩,⟨Z2242,Z6080,Z2242,Z2242⟩,⟨Z3427,Z6942,Z3427,Z3427⟩⟩,⟨⟨Z615,Z5050,Z615,Z615⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5457,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2440,Z6368,Z2440,Z2440⟩,⟨Z3677,Z7159,Z3677,Z3677⟩⟩,⟨⟨Z798,(R (R Z5144 u84 84) u117 117),Z798,Z798⟩,⟨(R u36 Z1771 36),(R Z5578 u93 93),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2665 u99 99),Z6708,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3882,(R Z7444 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4124 u84 84),Z7513,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5180 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1877,Z5632,Z1877,Z1877⟩,⟨Z2827,(R Z6740 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z289,(R Z4392 u93 93),(R (R Z7753 u28 28) u99 99),Z289⟩,⟨Z1103,Z5286,Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z5832 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z6848 u68 68),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4951 u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1277 121),(R Z5384 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6180,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z7049,Z3501,Z3501⟩⟩,⟨⟨Z679,(R (R Z5077 u84 84) u90 90),Z679,Z679⟩,⟨(R Z1602 u93 93),Z5502,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2484,Z6464,Z2484,Z2484⟩,⟨Z3757,Z7224,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4200 u93 93),Z7563,(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5202 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z5717,Z1925,Z1925⟩,⟨(R Z2873 u117 117),(R Z6764 u68 68),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4531,(R (R Z7824 u99 99) u104 104),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5317 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,(R Z5964 u68 68),Z2175,Z2175⟩,⟨Z3257,(R (R Z6874 u68 68) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u12 Z500 12),Z4983,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1378,(R (R Z5404 u90 90) u117 117),Z1378,Z1378⟩,⟨(R u126 Z2391 126),Z6248,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,Z7082,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),(R Z5096 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5536 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z6548 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3789,Z7261,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4272 u90 90),(R Z7623 u104 104),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z5228 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1976 u104 104),Z5754,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2945 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4683,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2216,Z6032,Z2216,Z2216⟩,⟨Z3339,Z6919,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z557 12),Z5026,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u30 Z1455 30),(R (R Z5427 u93 93) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2427,Z6316,Z2427,Z2427⟩,⟨Z3649,(R Z7128 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z754,(R Z5119 u84 84),Z754,Z754⟩,⟨Z1756,(R Z5560 u93 93),Z1756,Z1756⟩,⟨Z2613,(R (R Z6636 u99 99) u104 104),Z2613,Z2613⟩,⟨Z3831,Z7303,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4304 u90 90),(R Z7714 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5261,Z1046,Z1046⟩,⟨(R u36 Z2041 36),Z5793,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3029 57),(R Z6818 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5366 u90 90),Z1210,Z1210⟩,⟨(R u36 Z2247 36),Z6104,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3437,Z6976,Z3437,Z3437⟩⟩,⟨⟨Z623,(R Z5058 u84 84),Z623,Z623⟩,⟨Z1560,Z5463,Z1560,Z1560⟩,⟨Z2446,(R Z6384 u104 104),Z2446,Z2446⟩,⟨Z3710,Z7169,Z3710,Z3710⟩⟩,⟨⟨(R Z805 u76 76),(R Z5151 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1820 36),(R Z5585 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6716 u68 68),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,⟨Z3886,(R (R Z7448 u28 28) u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4136 u84 84) u93 93),(R Z7522 u28 28),(R u1 Z18 1)⟩,⟨Z859,(R Z5186 u84 84),Z859,Z859⟩,⟨Z1893,(R Z5639 u117 117),Z1893,Z1893⟩,⟨Z2836,(R Z6745 u68 68),Z2836,Z2836⟩⟩,⟨⟨Z293,(R Z4403 u93 93),(R (R Z7762 u28 28) u104 104),Z293⟩,⟨Z1112,Z5295,Z1112,Z1112⟩,⟨Z2131,Z5842,Z2131,Z2131⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6853 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨Z1341,(R Z5389 u90 90),Z1341,Z1341⟩,⟨Z2342,(R Z6196 u28 28),Z2342,Z2342⟩,⟨Z3509,(R Z7058 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z691,(R (R Z5081 u84 84) u90 90),Z691,Z691⟩,⟨(R u30 Z1608 30),(R Z5511 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2503 u128 128),Z6484,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3761,(R Z7238 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z35,Z4221,(R Z7581 u99 99),Z35⟩,⟨(R Z915 u90 90),(R Z5207 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5725,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2877 u117 117),(R Z6779 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4590,(R Z7843 u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5321 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u122 122),(R Z5980 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3261 u128 128),(R Z6880 u68 68),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z538,Z5004,Z538,Z538⟩,⟨Z1385,(R Z5409 u90 90),Z1385,Z1385⟩,⟨Z2401,Z6264,Z2401,Z2401⟩,⟨Z3570,Z7091,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5102 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5541 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6572,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3805,(R Z7274 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z88,(R Z4279 u90 90),(R Z7633 u28 28),Z88⟩,⟨Z969,(R Z5234 u93 93),Z969,Z969⟩,⟨(R u7 Z1986 7),Z5765,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),(R Z6800 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4905 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5342 u90 90),Z1182,Z1182⟩,⟨Z2228,Z6048,Z2228,Z2228⟩,⟨Z3378,(R Z6927 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5032 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5434,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2431,(R Z6332 u104 104),Z2431,Z2431⟩,⟨Z3656,(R Z7134 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z774,(R (R Z5123 u84 84) u117 117),Z774,Z774⟩,⟨(R Z1760 u100 100),(R Z5565 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2635 u52 52),(R Z6656 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3840,(R (R Z7357 u28 28) u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4319,Z7729,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5270,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u36 Z2047 36),Z5799,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3033 57),(R (R Z6829 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4937 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z5370 u90 90),Z1223,Z1223⟩,⟨(R u12 Z2255 12),Z6120,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3445,(R (R Z6994 u28 28) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z632,(R Z5063 u84 84),Z632,Z632⟩,⟨Z1574,Z5474,Z1574,Z1574⟩,⟨Z2451,Z6408,Z2451,Z2451⟩,⟨Z3716,(R Z7192 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z809 u76 76),(R Z5162 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1827 36),Z5605,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6721 u28 28) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4056,Z7475,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4160 u84 84),(R (R Z7526 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z877,(R Z5193 u90 90),Z877,Z877⟩,⟨Z1898,Z5646,Z1898,Z1898⟩,⟨Z2842,(R Z6753 u68 68),Z2842,Z2842⟩⟩,⟨⟨Z297,(R (R Z4407 u93 93) u117 117),(R Z7778 u99 99),Z297⟩,⟨Z1121,Z5304,Z1121,Z1121⟩,⟨(R Z2160 u58 58),(R Z5847 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3207 126),(R Z6862 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4966 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1365 u28 28),(R (R Z5393 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2347,Z6212,Z2347,Z2347⟩,⟨Z3517,Z7064,Z3517,Z3517⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5085 u84 84) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1638,(R Z5515 u93 93),Z1638,Z1638⟩,⟨Z2507,Z6504,Z2507,Z2507⟩,⟨Z3776,(R Z7248 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4243,(R (R Z7590 u28 28) u99 99),(R u1 Z40 1)⟩,⟨Z922,Z5213,Z922,Z922⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6785 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4603,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R Z5996 u68 68),Z2189,Z2189⟩,⟨Z3321,(R Z6894 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z544 u76 76),Z5015,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1390,(R Z5416 u90 90),Z1390,Z1390⟩,⟨Z2407,Z6280,Z2407,Z2407⟩,⟨Z3579,(R Z7100 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5107 u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1723 36),(R Z5548 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 Z2589 116),Z6592,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3820,Z7287,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4291 u90 90),(R (R Z7647 u28 28) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5240,Z982,Z982⟩,⟨(R u7 Z1993 7),Z5782,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4911 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,(R Z5346 u90 90),Z1195,Z1195⟩,⟨Z2238,(R Z6064 u28 28),Z2238,Z2238⟩,⟨Z3386,(R Z6936 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z599,Z5044,Z599,Z599⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5439 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2435,Z6352,Z2435,Z2435⟩,⟨Z3666,Z7148,Z3666,Z3666⟩⟩,⟨⟨Z782,(R Z5140 u84 84),Z782,Z782⟩,⟨(R Z1764 u100 100),(R Z5569 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2643 116),(R Z6680 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3868,(R Z7401 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z247,Z4358,(R Z7740 u28 28),Z247⟩,⟨Z1077,Z5274,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5815,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R (R Z6839 u28 28) u68 68),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4942 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u84 84),(R Z5375 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u124 Z2271 124),Z6136,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3469,Z7038,Z3469,Z3469⟩⟩,⟨⟨(R Z650 u93 93),(R Z5067 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1585,Z5483,Z1585,Z1585⟩,⟨Z2459,(R Z6424 u99 99),Z2459,Z2459⟩,⟨Z3733,Z7203,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5168 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1836 36),Z5617,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2812 126),(R Z6731 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4068 u93 93),Z7492,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4105 u117 117),Z7508,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5175 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5628 u117 117),Z1871,Z1871⟩,⟨(R Z2821 u117 117),(R Z6737 u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z284,(R Z4387 u93 93),(R (R (R Z7749 u28 28) u99 99) u104 104),Z284⟩,⟨Z1088,Z5280,Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z5828 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R (R Z6844 u28 28) u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,(R Z4947 u90 90),Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5381 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z6168,Z2310,Z2310⟩,⟨Z3493,Z7044,Z3493,Z3493⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5073 u84 84) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1598,Z5493,Z1598,Z1598⟩,⟨(R (R Z2477 u46 46) u64 64),Z6452,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3752,(R Z7217 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4192 u90 90),(R Z7548 u99 99),(R u65 Z28 65)⟩,⟨Z887,(R Z5199 u90 90),Z887,Z887⟩,⟨(R Z1922 u117 117),Z5710,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2868,(R (R Z6759 u68 68) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z314 7),Z4450,(R Z7808 u104 104),(R u7 Z314 7)⟩,⟨(R Z1128 u94 94),(R (R Z5313 u90 90) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2167,Z5867,Z2167,Z2167⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6868 u68 68) u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4975 u93 93) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1373,(R (R Z5399 u90 90) u117 117),Z1373,Z1373⟩,⟨(R u126 Z2386 126),Z6236,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,(R Z7075 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R Z5093 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5532 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6532,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3784,(R Z7253 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4260 u90 90) u93 93),Z7608,(R u65 Z66 65)⟩,⟨Z943,(R Z5224 u93 93),Z943,Z943⟩,⟨(R Z1973 u104 104),Z5746,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z2917 116),(R Z6793 u68 68),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4648,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5333 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R Z6016 u68 68),Z2210,Z2210⟩,⟨Z3333,Z6906,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z551 12),Z5021,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5423 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2418,Z6304,Z2418,Z2418⟩,⟨Z3613,(R Z7118 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5114 u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R (R Z5555 u93 93) u117 117),Z1744,Z1744⟩,⟨(R u116 Z2602 116),Z6620,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3828,Z7299,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4299 u90 90) u117 117),(R (R Z7692 u28 28) u104 104),(R u36 Z160 36)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5790,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z6814 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4921 u90 90),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1205,(R Z5363 u90 90),Z1205,Z1205⟩,⟨Z2243,(R Z6084 u104 104),Z2243,Z2243⟩,⟨Z3428,(R Z6949 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z618,(R Z5053 u117 117),Z618,Z618⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨Z2441,Z6372,Z2441,Z2441⟩,⟨Z3689,(R Z7163 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z799,(R Z5145 u84 84),Z799,Z799⟩,⟨(R u36 Z1773 36),(R Z5580 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 Z2693 116),(R Z6713 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3883,(R Z7445 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4127 u84 84) u90 90),(R Z7515 u99 99),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5182 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5635,Z1879,Z1879⟩,⟨Z2828,(R (R Z6741 u68 68) u99 99),Z2828,Z2828⟩⟩,⟨⟨Z290,(R Z4396 u93 93),(R (R Z7754 u28 28) u104 104),Z290⟩,⟨Z1105,(R Z5288 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R Z5834 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R (R Z6849 u68 68) u99 99),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4952 u93 93),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5385 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2325,Z6184,Z2325,Z2325⟩,⟨Z3503,Z7052,Z3503,Z3503⟩⟩,⟨⟨Z680,(R (R Z5078 u84 84) u90 90),Z680,Z680⟩,⟨(R Z1603 u93 93),(R Z5505 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2487,(R Z6468 u99 99),Z2487,Z2487⟩,⟨Z3758,Z7226,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4204,(R Z7568 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5203 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,Z5718,Z1928,Z1928⟩,⟨(R Z2874 u117 117),(R (R Z6769 u28 28) u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4539 u117 117),(R (R Z7826 u99 99) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5318 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z5968 u68 68),Z2177,Z2177⟩,⟨(R Z3258 u128 128),(R (R Z6875 u68 68) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z503 12),Z4985,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1379,(R Z5405 u90 90),Z1379,Z1379⟩,⟨(R u126 Z2393 126),Z6252,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3551,Z7083,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z719 7),(R Z5097 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5537 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u117 117),(R (R Z6552 u28 28) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3791,(R Z7267 u104 104),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4275 u90 90),(R Z7626 u104 104),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z5229 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5756,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6797 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4698,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5337 u90 90) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,Z6036,Z2219,Z2219⟩,⟨Z3372,(R Z6922 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z559 12),Z5029,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1461,(R Z5428 u93 93),Z1461,Z1461⟩,⟨Z2428,Z6320,Z2428,Z2428⟩,⟨Z3651,(R Z7129 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z758,(R Z5120 u84 84),Z758,Z758⟩,⟨Z1757,(R Z5561 u93 93),Z1757,Z1757⟩,⟨Z2632,(R Z6640 u99 99),Z2632,Z2632⟩,⟨Z3832,Z7308,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4311 u90 90),(R Z7715 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,Z5265,Z1047,Z1047⟩,⟨(R u36 Z2042 36),Z5795,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3030 57),(R (R Z6824 u68 68) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4928,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R Z5367 u90 90),Z1212,Z1212⟩,⟨(R u12 Z2249 12),Z6108,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3439,Z6978,Z3439,Z3439⟩⟩,⟨⟨Z625,(R (R Z5059 u84 84) u93 93),Z625,Z625⟩,⟨Z1566,Z5465,Z1566,Z1566⟩,⟨Z2448,Z6392,Z2448,Z2448⟩,⟨Z3712,(R Z7178 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z806 u76 76),(R Z5157 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1822 36),Z5598,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6717 u68 68),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨(R Z3918 u93 93),Z7464,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4138 u84 84),(R Z7523 u28 28),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5187 u84 84) u117 117),Z864,Z864⟩,⟨Z1894,Z5640,Z1894,Z1894⟩,⟨Z2837,(R Z6749 u68 68),Z2837,Z2837⟩⟩,⟨⟨Z294,(R Z4404 u93 93),(R Z7763 u28 28),Z294⟩,⟨Z1114,Z5300,Z1114,Z1114⟩,⟨Z2136,(R Z5843 u117 117),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6856 u68 68) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,Z4957,Z484,Z484⟩,⟨Z1358,(R Z5390 u90 90),Z1358,Z1358⟩,⟨Z2344,Z6200,Z2344,Z2344⟩,⟨Z3510,Z7060,Z3510,Z3510⟩⟩,⟨⟨Z693,(R (R Z5082 u84 84) u90 90),Z693,Z693⟩,⟨(R u30 Z1609 30),(R Z5512 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6492,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3762,(R Z7241 u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,Z7584,(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5208 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5726,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2878,(R Z6780 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),Z4594,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u122 122),(R Z5984 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),Z5011,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1386,(R Z5411 u90 90),Z1386,Z1386⟩,⟨Z2402,(R Z6268 u99 99),Z2402,Z2402⟩,⟨Z3572,Z7092,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5104 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5543 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6576 u99 99),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3806,Z7279,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4283 u90 90),Z7637,(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,Z5237,Z971,Z971⟩,⟨(R u7 Z1987 7),Z5768,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R (R Z6801 u68 68) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4906 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,(R Z5343 u90 90),Z1187,Z1187⟩,⟨Z2234,Z6052,Z2234,Z2234⟩,⟨Z3382,Z6928,Z3382,Z3382⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5035,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5435,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2432,Z6336,Z2432,Z2432⟩,⟨Z3658,Z7141,Z3658,Z3658⟩⟩,⟨⟨(R u12 Z775 12),(R Z5124 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1761 u100 100),(R Z5566 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2637 u52 52),Z6664,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3854,(R Z7359 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4334,(R Z7733 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5271,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u36 Z2048 36),Z5806,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3034 57),(R (R Z6832 u68 68) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4938 u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z5372 u90 90),Z1224,Z1224⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6124,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3446,(R (R Z6996 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z646 u93 93),(R Z5064 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1577,Z5480,Z1577,Z1577⟩,⟨Z2452,(R Z6412 u28 28),Z2452,Z2452⟩,⟨Z3718,(R Z7197 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R Z810 u76 76),(R Z5165 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1829 36),Z5607,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6724 u68 68) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4059 u90 90),(R Z7479 u104 104),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4162 u84 84),(R Z7530 u28 28),(R u65 Z23 65)⟩,⟨Z878,(R (R Z5194 u90 90) u93 93),Z878,Z878⟩,⟨Z1902,(R Z5647 u117 117),Z1902,Z1902⟩,⟨Z2850,(R (R Z6754 u28 28) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z298,(R (R Z4408 u93 93) u117 117),(R Z7787 u104 104),Z298⟩,⟨(R Z1123 u94 94),Z5306,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5851,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z6863 u68 68) u99 99),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4969 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1368,(R Z5394 u90 90),Z1368,Z1368⟩,⟨(R u126 Z2377 126),(R Z6216 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,Z7068,Z3519,Z3519⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5087 u84 84) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1640,(R Z5516 u93 93),Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z6508 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,(R Z7249 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4244,(R Z7591 u28 28),(R u1 Z41 1)⟩,⟨Z926,Z5214,Z926,Z926⟩,⟨Z1968,Z5732,Z1968,Z1968⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z6786 u68 68) u99 99),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4610,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5329 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z6000 u68 68),Z2194,Z2194⟩,⟨Z3322,(R Z6896 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z545,Z5016,Z545,Z545⟩,⟨Z1391,(R Z5418 u93 93),Z1391,Z1391⟩,⟨Z2411,Z6284,Z2411,Z2411⟩,⟨Z3591,Z7103,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5108 u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1724 36),(R Z5550 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2590 116),Z6600,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3823,Z7289,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4292 u90 90),(R Z7688 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z5241,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5783 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z6809 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4914 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R Z5347 u90 90),Z1197,Z1197⟩,⟨(R Z2239 u99 99),Z6068,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3388,Z6938,Z3388,Z3388⟩⟩,⟨⟨Z605,Z5046,Z605,Z605⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5440,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2437,Z6356,Z2437,Z2437⟩,⟨Z3668,(R (R Z7153 u99 99) u104 104),Z3668,Z3668⟩⟩,⟨⟨Z787,(R Z5141 u84 84),Z787,Z787⟩,⟨(R u36 Z1767 36),(R Z5571 u93 93),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u116 Z2644 116),(R Z6688 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3875,Z7407,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z268,(R Z4371 u93 93),(R (R Z7741 u28 28) u99 99),Z268⟩,⟨(R u30 Z1078 30),Z5276,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z3048 121) 124),(R (R Z6840 u28 28) u68 68),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4943 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1231 u84 84),(R Z5376 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u124 Z2274 124),(R Z6144 u99 99),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3472,Z7040,Z3472,Z3472⟩⟩,⟨⟨(R Z651 u93 93),(R Z5068 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1586,Z5485,Z1586,Z1586⟩,⟨Z2461,Z6428,Z2461,Z2461⟩,⟨Z3735,Z7204,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z821 1),(R Z5169 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5622,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u126 Z2813 126),(R Z6732 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4083,(R Z7494 u99 99),Z4083,Z4083⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4121 u84 84),Z7511,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z5178 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,Z5629,Z1874,Z1874⟩,⟨Z2825,(R (R Z6738 u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨Z287,(R Z4388 u93 93),(R (R Z7750 u28 28) u99 99),Z287⟩,⟨(R u30 Z1090 30),Z5282,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2119 121),Z5829,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R (R Z6845 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R (R Z4948 u90 90) u117 117),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5382 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6172,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩,⟨⟨Z657,(R (R (R Z5074 u84 84) u90 90) u93 93),Z657,Z657⟩,⟨(R Z1600 u93 93),(R Z5499 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6456 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3754,(R Z7220 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4194,(R Z7557 u104 104),(R u65 Z29 65)⟩,⟨Z897,(R Z5200 u90 90),Z897,Z897⟩,⟨(R Z1923 u117 117),Z5712,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2869,(R Z6760 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z316 7),Z4458,(R Z7819 u99 99),(R u7 Z316 7)⟩,⟨Z1129,(R Z5314 u90 90),Z1129,Z1129⟩,⟨Z2171,(R Z5956 u68 68),Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6869 u68 68) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4978 u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1375,(R Z5400 u90 90),Z1375,Z1375⟩,⟨(R u126 Z2388 126),Z6240,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,(R Z7077 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),(R Z5094 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5534 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6536 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3786,(R Z7254 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u90 90),(R (R Z7613 u99 99) u104 104),(R u65 Z67 65)⟩,⟨Z958,(R Z5225 u93 93),Z958,Z958⟩,⟨(R Z1974 u104 104),Z5751,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6794 u68 68),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4654,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5334 u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R Z6020 u68 68),Z2212,Z2212⟩,⟨Z3335,Z6913,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z553 12),Z5023,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u30 Z1449 30),(R Z5424 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2423,Z6308,Z2423,Z2423⟩,⟨Z3620,(R Z7123 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),(R Z5117 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R Z5558 u93 93),Z1746,Z1746⟩,⟨Z2605,Z6628,Z2605,Z2605⟩,⟨Z3829,(R Z7300 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z4300 u90 90) u117 117),(R Z7696 u28 28),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1032,Z5259,Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z5791,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6815 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z387,(R Z4923 u93 93),Z387,Z387⟩,⟨Z1206,(R Z5364 u90 90),Z1206,Z1206⟩,⟨(R u36 Z2244 36),Z6092,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3433,Z6955,Z3433,Z3433⟩⟩,⟨⟨Z620,Z5055,Z620,Z620⟩,⟨Z1554,(R Z5460 u117 117),Z1554,Z1554⟩,⟨Z2443,(R Z6376 u99 99),Z2443,Z2443⟩,⟨Z3707,(R Z7164 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z800,(R Z5149 u84 84),Z800,Z800⟩,⟨Z1791,(R (R Z5581 u93 93) u117 117),Z1791,Z1791⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z6714 u68 68),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,⟨Z3884,(R (R Z7446 u28 28) u99 99),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4128 u84 84) u90 90),(R Z7517 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z5183 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5637,Z1885,Z1885⟩,⟨Z2830,(R (R Z6743 u68 68) u104 104),Z2830,Z2830⟩⟩,⟨⟨Z291,(R Z4399 u93 93),(R (R Z7759 u28 28) u104 104),Z291⟩,⟨Z1106,Z5289,Z1106,Z1106⟩,⟨(R u121 Z2126 121),Z5836,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z6851 u68 68) u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u12 Z456 12),Z4953,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u30 Z1305 30),(R (R Z5386 u90 90) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2334,Z6188,Z2334,Z2334⟩,⟨Z3505,Z7054,Z3505,Z3505⟩⟩,⟨⟨Z683,(R (R Z5079 u84 84) u90 90),Z683,Z683⟩,⟨(R Z1605 u93 93),Z5507,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2493,Z6472,Z2493,Z2493⟩,⟨Z3759,Z7227,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4211,Z7577,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R Z5204 u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5720,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2875 u117 117),(R (R Z6772 u68 68) u99 99),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4554,(R Z7827 u99 99),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5319 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R Z5972 u68 68),Z2180,Z2180⟩,⟨(R Z3259 u128 128),(R (R Z6877 u68 68) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z519,(R Z4987 u117 117),Z519,Z519⟩,⟨Z1381,(R Z5407 u90 90),Z1381,Z1381⟩,⟨(R u126 Z2394 126),(R Z6256 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z7084,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5098 u84 84) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6560 u28 28),Z2560,Z2560⟩,⟨Z3792,Z7268,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4276 u90 90),Z7627,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R Z5231 u93 93) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),Z5762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6798 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4711 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5339 u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2222,Z6040,Z2222,Z2222⟩,⟨Z3373,Z6924,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z561 12),Z5030,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1473 u61 61),(R Z5430 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2429,(R Z6324 u99 99),Z2429,Z2429⟩,⟨Z3653,(R (R Z7130 u28 28) u99 99),Z3653,Z3653⟩⟩,⟨⟨(R u12 Z770 12),(R Z5121 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1758,(R (R Z5562 u93 93) u117 117),Z1758,Z1758⟩,⟨Z2633,(R Z6644 u99 99),Z2633,Z2633⟩,⟨Z3833,Z7309,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4315 u93 93),(R Z7723 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z5268,Z1049,Z1049⟩,⟨(R u36 Z2043 36),Z5796,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u57 Z3031 57),(R Z6825 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4929,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1217,(R Z5368 u90 90),Z1217,Z1217⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6112,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3441,(R Z6982 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z626,(R Z5060 u84 84),Z626,Z626⟩,⟨Z1568,Z5470,Z1568,Z1568⟩,⟨Z2449,Z6400,Z2449,Z2449⟩,⟨Z3713,Z7184,Z3713,Z3713⟩⟩,⟨⟨(R Z807 u76 76),(R Z5158 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z1823 36),Z5600,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2735,(R Z6719 u68 68),Z2735,Z2735⟩,⟨Z3931,(R (R Z7469 u99 99) u104 104),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4147 u84 84),(R (R Z7524 u28 28) u99 99),(R u65 Z20 65)⟩,⟨Z866,(R (R Z5189 u84 84) u117 117),Z866,Z866⟩,⟨Z1895,(R Z5643 u117 117),Z1895,Z1895⟩,⟨Z2839,(R Z6750 u68 68),Z2839,Z2839⟩⟩,⟨⟨Z295,(R (R Z4405 u93 93) u117 117),(R Z7767 u28 28),Z295⟩,⟨Z1115,Z5302,Z1115,Z1115⟩,⟨(R (R Z2157 u46 46) u58 58),Z5844,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R (R Z6858 u68 68) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4959,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),(R Z5391 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2345,Z6204,Z2345,Z2345⟩,⟨Z3512,(R Z7061 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5083 u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,(R Z5513 u93 93),Z1614,Z1614⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6496 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3763,Z7244,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4239 u117 117),(R Z7588 u28 28),(R u1 Z37 1)⟩,⟨Z917,Z5209,Z917,Z917⟩,⟨Z1955,Z5727,Z1955,Z1955⟩,⟨Z2888,(R Z6782 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z325 71),Z4595,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5324 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2187 u122 122),(R Z5988 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨(R Z541 u76 76),Z5012,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1388,(R (R Z5412 u90 90) u117 117),Z1388,Z1388⟩,⟨Z2403,Z6272,Z2403,Z2403⟩,⟨Z3574,Z7096,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5105 u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5544 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6580,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3808,(R Z7283 u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4284 u90 90),(R Z7638 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z5238,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z5779 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z6802 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4907 u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R Z5344 u90 90),Z1193,Z1193⟩,⟨(R Z2236 u99 99),Z6056,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3384,Z6932,Z3384,Z3384⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5036,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5436,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2433,Z6340,Z2433,Z2433⟩,⟨Z3661,(R Z7145 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z776 12),(R Z5126 u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1762 u100 100),(R Z5567 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2638 u52 52),Z6672,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3861,Z7398,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4342,(R Z7735 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5272,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2054,Z5808,Z2054,Z2054⟩,⟨(R u124 (R u121 Z3045 121) 124),(R (R Z6834 u68 68) u104 104),(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4939 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,(R Z5373 u90 90),Z1228,Z1228⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6128,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3447,(R Z7018 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z647,(R Z5065 u84 84),Z647,Z647⟩,⟨Z1578,Z5481,Z1578,Z1578⟩,⟨Z2453,Z6416,Z2453,Z2453⟩,⟨Z3719,Z7198,Z3719,Z3719⟩⟩,⟨⟨Z811,(R Z5166 u84 84),Z811,Z811⟩,⟨(R u36 Z1831 36),Z5609,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2745 u61 61),(R (R Z6726 u68 68) u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4060 u90 90),Z7489,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4171 u84 84),Z7535,(R u65 Z25 65)⟩,⟨Z879,(R Z5195 u90 90),Z879,Z879⟩,⟨Z1919,(R Z5649 u117 117),Z1919,Z1919⟩,⟨Z2856,(R Z6755 u68 68),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z304 7),(R Z4420 u93 93),(R (R Z7798 u99 99) u104 104),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R Z5307 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5856,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3211,(R (R (R Z6864 u68 68) u99 99) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z491 u90 90),(R Z4970 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1369,(R Z5396 u90 90),Z1369,Z1369⟩,⟨(R u126 Z2380 126),Z6220,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,Z7069,Z3521,Z3521⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5088 u84 84) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1649,(R (R Z5517 u93 93) u117 117),Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z6512,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,(R (R Z7250 u28 28) u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4252,(R (R Z7592 u28 28) u104 104),(R u1 Z43 1)⟩,⟨Z938,Z5216,Z938,Z938⟩,⟨Z1969,Z5733,Z1969,Z1969⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6788 u68 68) u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4630,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z5330 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R (R Z6004 u68 68) u99 99),Z2196,Z2196⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z547 12),(R Z5017 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1392,(R Z5420 u93 93),Z1392,Z1392⟩,⟨Z2413,Z6292,Z2413,Z2413⟩,⟨Z3609,Z7104,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5110 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1726 36),(R Z5551 u93 93),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2596,(R Z6604 u99 99),Z2596,Z2596⟩,⟨Z3824,Z7293,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4295 u90 90),(R Z7689 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z5242,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z5785 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z6810 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4915 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1199,(R (R Z5348 u90 90) u117 117),Z1199,Z1199⟩,⟨(R Z2240 u99 99),Z6072,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3424,(R Z6939 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z606,(R Z5047 u117 117),Z606,Z606⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5442,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2438,Z6360,Z2438,Z2438⟩,⟨Z3672,(R Z7154 u99 99),Z3672,Z3672⟩⟩,⟨⟨Z788,(R Z5142 u84 84),Z788,Z788⟩,⟨(R u36 Z1768 36),(R Z5576 u93 93),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u116 Z2646 116),Z6692,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3880,Z7412,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z269,(R Z4380 u93 93),(R (R Z7743 u28 28) u104 104),Z269⟩,⟨Z1079,Z5277,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4944 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1233 u84 84),(R Z5377 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u124 Z2280 124),Z6148,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3488,Z7041,Z3488,Z3488⟩⟩,⟨⟨Z652,(R (R Z5069 u84 84) u117 117),Z652,Z652⟩,⟨Z1588,Z5487,Z1588,Z1588⟩,⟨Z2463,(R Z6432 u104 104),Z2463,Z2463⟩,⟨Z3737,(R Z7205 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z823 1),(R Z5171 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5624,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u126 Z2815 126),(R Z6733 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4084,Z7497,Z4084,Z4084⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4123 u84 84),(R Z7512 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z5179 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z5631,Z1876,Z1876⟩,⟨Z2826,(R Z6739 u68 68),Z2826,Z2826⟩⟩,⟨⟨Z288,(R Z4391 u93 93),(R (R Z7751 u28 28) u99 99),Z288⟩,⟨(R Z1099 u54 54),Z5285,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2121 121),Z5831,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R (R Z6847 u28 28) u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4949 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1276 121),(R Z5383 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6176,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,(R Z7048 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z663,(R (R Z5075 u84 84) u90 90),Z663,Z663⟩,⟨(R Z1601 u93 93),Z5500,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2481,Z6460,Z2481,Z2481⟩,⟨Z3756,Z7223,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4199 u93 93),Z7561,(R u65 Z30 65)⟩,⟨Z909,(R Z5201 u90 90),Z909,Z909⟩,⟨Z1924,Z5714,Z1924,Z1924⟩,⟨(R Z2872 u117 117),(R Z6761 u68 68),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4467,(R (R Z7823 u99 99) u104 104),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5316 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z5960 u68 68),Z2173,Z2173⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6870 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4981,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1376,(R Z5402 u90 90),Z1376,Z1376⟩,⟨(R u126 Z2390 126),Z6244,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z7078,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R Z5095 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5535 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3787,(R Z7256 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4271 u90 90),(R Z7614 u99 99),(R u65 Z68 65)⟩,⟨Z961,(R Z5227 u93 93),Z961,Z961⟩,⟨Z1975,Z5753,Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z6795 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4662,Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5335 u90 90) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,(R Z6028 u68 68),Z2213,Z2213⟩,⟨Z3337,Z6918,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z555 12),Z5024,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u30 Z1450 30),(R Z5426 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2425,(R Z6312 u28 28),Z2425,Z2425⟩,⟨Z3645,Z7124,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),(R Z5118 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R Z5559 u93 93),Z1755,Z1755⟩,⟨(R Z2611 u122 122),(R Z6632 u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3830,(R Z7302 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,(R Z4303 u90 90),(R (R Z7713 u99 99) u104 104),Z194⟩,⟨Z1044,Z5260,Z1044,Z1044⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5792 u117 117),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3018,(R Z6817 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z4924,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1207,(R Z5365 u90 90),Z1207,Z1207⟩,⟨(R u12 Z2246 12),Z6100,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3434,(R Z6972 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z621,(R (R Z5057 u84 84) u90 90),Z621,Z621⟩,⟨Z1557,Z5461,Z1557,Z1557⟩,⟨Z2444,Z6380,Z2444,Z2444⟩,⟨Z3708,Z7167,Z3708,Z3708⟩⟩,⟨⟨Z804,(R Z5150 u84 84),Z804,Z804⟩,⟨(R u36 Z1819 36),(R (R Z5583 u93 93) u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z6715 u68 68),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,⟨Z3885,(R Z7447 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4130 u84 84),Z7518,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5184 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5638,Z1888,Z1888⟩,⟨Z2833,(R Z6744 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z292,(R Z4400 u93 93),(R (R Z7760 u28 28) u104 104),Z292⟩,⟨Z1108,Z5292,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z5838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z6852 u68 68),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨Z459,Z4955,Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5387 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z6192,Z2336,Z2336⟩,⟨Z3508,Z7055,Z3508,Z3508⟩⟩,⟨⟨Z689,(R (R Z5080 u84 84) u90 90),Z689,Z689⟩,⟨Z1606,(R Z5510 u93 93),Z1606,Z1606⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6476 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3760,Z7234,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4218,(R Z7578 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5205 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5722,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2876,(R Z6775 u68 68),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z321 71),Z4562,(R Z7829 u99 99),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5320 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u122 122),(R Z5976 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3260 u128 128),(R Z6878 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z535,Z5002,Z535,Z535⟩,⟨Z1384,(R (R Z5408 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2396,Z6260,Z2396,Z2396⟩,⟨Z3568,(R Z7085 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),(R Z5101 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5539 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6568 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R (R Z7273 u99 99) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4278 u90 90),Z7629,(R Z87 u68 68)⟩,⟨(R Z968 u84 84),(R Z5232 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z5763,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6799 u68 68) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4904 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,(R Z5341 u90 90),Z1177,Z1177⟩,⟨Z2225,Z6044,Z2225,Z2225⟩,⟨Z3375,(R Z6925 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z564 12),Z5031,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5432,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2430,Z6328,Z2430,Z2430⟩,⟨Z3654,(R (R Z7132 u28 28) u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u12 Z771 12),(R Z5122 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1759 u100 100),(R Z5563 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2634 u52 52),(R Z6652 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3835,(R (R Z7355 u28 28) u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4316 u93 93),Z7727,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),Z5269,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,⟨(R u57 Z3032 57),(R Z6828 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4931,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1222,(R (R Z5369 u90 90) u117 117),Z1222,Z1222⟩,⟨(R u36 Z2253 36),Z6116,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3443,Z6988,Z3443,Z3443⟩⟩,⟨⟨Z629,(R Z5062 u84 84),Z629,Z629⟩,⟨Z1569,Z5473,Z1569,Z1569⟩,⟨Z2450,Z6404,Z2450,Z2450⟩,⟨Z3715,Z7188,Z3715,Z3715⟩⟩,⟨⟨Z808,(R Z5159 u84 84),Z808,Z808⟩,⟨(R u36 Z1825 36),Z5601,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6720 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3939,(R Z7470 u99 99),Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4154 u84 84),(R Z7525 u28 28),(R u65 Z21 65)⟩,⟨Z875,(R Z5191 u84 84),Z875,Z875⟩,⟨Z1897,Z5644,Z1897,Z1897⟩,⟨Z2840,(R Z6751 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z296,(R (R Z4406 u93 93) u117 117),(R (R Z7777 u99 99) u104 104),Z296⟩,⟨Z1118,(R Z5303 u117 117),Z1118,Z1118⟩,⟨(R (R Z2159 u46 46) u58 58),Z5846,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6859 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4965,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1364 u28 28),(R Z5392 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2346,(R Z6208 u99 99),Z2346,Z2346⟩,⟨Z3515,(R Z7063 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1637,(R Z5514 u93 93),Z1637,Z1637⟩,⟨(R (R Z2506 u104 104) u128 128),Z6500,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3775,Z7245,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),(R Z7589 u28 28),(R u1 Z38 1)⟩,⟨Z919,Z5212,Z919,Z919⟩,⟨Z1956,Z5729,Z1956,Z1956⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6783 u28 28) u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4602,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5326 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u122 122),(R (R Z5992 u28 28) u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3320,(R Z6891 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z543 u76 76),Z5013,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1389,(R (R Z5414 u90 90) u117 117),Z1389,Z1389⟩,⟨Z2404,(R Z6276 u104 104),Z2404,Z2404⟩,⟨Z3575,(R Z7097 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5106 u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R (R Z5547 u93 93) u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6584 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3809,(R Z7284 u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4288 u90 90),Z7639,(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z5239,Z976,Z976⟩,⟨(R u7 Z1992 7),Z5780,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6805 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4908 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1194,(R Z5345 u90 90),Z1194,Z1194⟩,⟨(R Z2237 u99 99),Z6060,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3385,Z6933,Z3385,Z3385⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5037,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5438,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2434,Z6348,Z2434,Z2434⟩,⟨Z3663,(R Z7147 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z777 12),(R Z5138 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1763,(R (R Z5568 u93 93) u117 117),Z1763,Z1763⟩,⟨(R u116 Z2640 116),(R Z6676 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3866,Z7400,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4350,(R (R Z7736 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z5273 u117 117),Z1076,Z1076⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z6835 u68 68),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4941 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R Z5374 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2269,(R Z6132 u28 28),Z2269,Z2269⟩,⟨Z3449,(R Z7027 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z649 u93 93),(R Z5066 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1579,Z5482,Z1579,Z1579⟩,⟨Z2454,Z6420,Z2454,Z2454⟩,⟨Z3722,Z7202,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z814 1),(R Z5167 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1833 36),Z5614,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2809 126),(R Z6727 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4067 u93 93),(R Z7491 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4178 u84 84),Z7542,(R u65 Z26 65)⟩,⟨Z882,(R Z5197 u90 90),Z882,Z882⟩,⟨(R Z1920 u117 117),Z5651,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2859,(R Z6756 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z308 7),Z4434,(R Z7799 u99 99),(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),(R Z5309 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2163,(R Z5863 u117 117),Z2163,Z2163⟩,⟨Z3231,(R (R Z6865 u68 68) u99 99),Z3231,Z3231⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4971 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1370,(R Z5397 u90 90),Z1370,Z1370⟩,⟨(R u126 Z2382 126),Z6224,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,(R Z7072 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z705,(R Z5089 u84 84),Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5518 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6516 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3782,(R Z7251 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4256 u90 90),(R Z7594 u28 28),(R u1 Z44 1)⟩,⟨Z940,Z5221,Z940,Z940⟩,⟨(R Z1971 u104 104),Z5735,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 Z2905 116),(R Z6789 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4645,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5331 u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R Z6008 u68 68),Z2198,Z2198⟩,⟨Z3325,Z6903,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z548 12),Z5018,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1393,(R Z5421 u93 93),Z1393,Z1393⟩,⟨Z2415,Z6296,Z2415,Z2415⟩,⟨Z3610,Z7107,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5552 u93 93),Z1729,Z1729⟩,⟨(R u116 Z2598 116),(R Z6612 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3826,Z7294,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4296 u90 90),(R (R Z7690 u28 28) u99 99),(R u12 Z158 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5243 u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z5787,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R (R Z6811 u68 68) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4917 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1200,(R Z5349 u90 90),Z1200,Z1200⟩,⟨(R Z2241 u99 99),(R Z6076 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3425,(R Z6941 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z609,Z5048,Z609,Z609⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5456,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2439,(R Z6364 u28 28),Z2439,Z2439⟩,⟨Z3675,(R Z7158 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z794,(R Z5143 u84 84),Z794,Z794⟩,⟨(R u36 Z1770 36),(R (R Z5577 u93 93) u117 117),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 Z2648 116),Z6700,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3881,Z7419,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z270,(R Z4383 u93 93),(R Z7747 u28 28),Z270⟩,⟨Z1082,Z5278,Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z5820,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3056 121),(R (R Z6842 u28 28) u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4945 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1234 u84 84),(R (R Z5378 u90 90) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6152 u104 104),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3489,Z7042,Z3489,Z3489⟩⟩,⟨⟨Z653,(R Z5070 u84 84),Z653,Z653⟩,⟨Z1589,(R Z5490 u117 117),Z1589,Z1589⟩,⟨Z2472,Z6440,Z2472,Z2472⟩,⟨Z3738,Z7211,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),(R Z5172 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5625,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u126 Z2816 126),(R Z6734 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4086,(R Z7502 u28 28),Z4086,Z4086⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38563 ok38563)
