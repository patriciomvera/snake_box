import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31387 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123151744958475) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 7822284264148849655836) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 105560633163840) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792527921232) (lf 909828289194442764) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 106507) (lf 94565516541963) (lf 106507) (lf 106507)) (node (lf 105015777091751) (lf 12214517814) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239497) (lf 9150593979034708475980) (lf 15101239497) (lf 15101239497)) (node (lf 210014640521278) (lf 1071984264730181654) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 1026940568519524363) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 126459138850916) (lf 14161584323) (lf 14161584323)) (node (lf 123160269373598) (lf 8486529217773582450784) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309873) (lf 828755801064947750) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 981896874993221656) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 9150611975841031946284) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608413863) (lf 8191147077034557440008) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 130855441203274) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335431) (lf 1026906483658555403) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 8043735265026314502172) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 1116998268758081600) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 1071978766500872204) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 918839886160166976) (lf 112711552868493) (lf 112711552868493)) (node (lf 136352328261814) (lf 12885770304) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287405265141786) (lf 116555749441620) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 101166881308704) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 981870486713761816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97926681115941660810297348) (lf 7379562415175108132908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 1117019159479058534) (lf 15101321425) (lf 15101321425)) (node (lf 3195205) (lf 8560172046994641551398) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 7516897304) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 8265096208204882935862) (lf 14027399305) (lf 14027399305)) (node (lf 57731273498697) (lf 8191237149027105013768) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408241) (lf 1071984267414536254) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122437) (lf 13690830859) (lf 1122437) (lf 1122437)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1117002666804428872) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 8560027923010472411158) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 1433739) (lf 1433739)) (node (lf 11732417495893667069982) (lf 123158993305676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321741) (lf 1117009263874359380) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 130855037599776) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 868376) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182341) (lf 918828887755554860) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 7231799291609604079624) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 891813893100847152) (lf 3391821) (lf 3391821))) (node (node (lf 11611185315) (lf 7517061144) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 9150566945342316298294) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 5682272791614206427148) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3187075) (lf 8560289163674697580624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 868363) (lf 1368199) (lf 1368199)) (node (lf 91882494649641645491191824) (lf 105564659515436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531287650685304900) (lf 8412670172889455689804) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17249018089) (lf 8560145016600784257046) (lf 17249018089) (lf 17249018089))) (node (node (lf 5435957257) (lf 1026937269984591883) (lf 5435957257) (lf 5435957257)) (node (lf 1441187619047604256) (lf 15301640278) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265136760400524181660) (lf 126451354222678) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211553) (lf 8560081973902582349860) (lf 3211553) (lf 3211553))) (node (node (lf 10478164998020038606860) (lf 1026926274868150296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127007486189767) (lf 1026915279752052780) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062977070778040484) (lf 7674584199774221926408) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359067) (lf 999903583229689918) (lf 3359067) (lf 3359067))) (node (node (lf 127005875364007) (lf 6715389547731715719196) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 9150485886046581620800) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 1044912086343483404) (lf 7315693645) (lf 7315693645)) (lf 9059893259)))) (node (node (node (node (lf 286731) (lf 9060614168) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 8486367050803601473564) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 981890278997311552) (lf 13893198023) (lf 13893198023)) (node (lf 13577312604388730732592) (lf 130854232883212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1155211) (lf 918834384642424843) (lf 1155211) (lf 1155211)) (node (lf 135802102669479) (lf 126456051843126) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034122440) (lf 9150611993433217990732) (lf 15034122440) (lf 15034122440)) (node (lf 17249018049) (lf 7231889373497756303386) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295474323) (lf 123154362876000) (lf 14295474323) (lf 14295474323)) (node (lf 15235342531) (lf 15435907174) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 1035951066711900256) (lf 1843297) (lf 1843297)) (node (lf 3309885) (lf 855785095410728998) (lf 3309885) (lf 3309885))) (node (node (lf 53328528793629) (lf 112157702848536) (lf 53328528793629) (lf 53328528793629)) (node (lf 128106595147973) (lf 1116987273641803820) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805726941383) (lf 891813890416492552) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408231) (lf 1044957171689521246) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597579) (lf 11543085063) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 9150539909450900865052) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298454544) (lf 8412634141893413404744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 991349) (lf 7010456384819777716246) (lf 991349) (lf 991349))) (node (node (lf 112711552966797) (lf 105562176667712) (lf 112711552966797) (lf 112711552966797)) (node (lf 12752076954) (lf 116561655005256) (lf 12752076954) (lf 12752076954)) (node (lf 120410684874907) (lf 981901274113589332) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 130853695258656) (lf 3293449) (lf 3293449))) (node (node (lf 100065692762246) (lf 1116978477548142616) (lf 100065692762246) (lf 100065692762246)) (node (lf 125907571876035) (lf 8043645201829859950636) (lf 125907571876035) (lf 125907571876035)) (node (lf 17248821457) (lf 101166210785318) (lf 17248821457) (lf 17248821457)) (node (lf 3162439) (lf 1071971071664193574) (lf 3162439) (lf 3162439))) (node (node (lf 6644097059) (lf 1035947767908483096) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 9150539923744552026166) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 7674737322161552801800) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539313) (lf 7674755369545411149892) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074117765) (lf 704523) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 1008892085954936860) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1026930673317609544) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 6494019608349008805910) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 109958276907019) (lf 1695879) (lf 1695879)) (node (lf 106115691372719) (lf 13691125836) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241755165) (lf 1035947767908483158) (lf 6241755165) (lf 6241755165)) (node (lf 3293463) (lf 130855171833888) (lf 3293463) (lf 3293463))) (node (node (lf 10671579283) (lf 918828887084204056) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 918828889097732140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 8559964864919107715080) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211601) (lf 7305766433879904206896) (lf 3211601) (lf 3211601))) (node (node (lf 15369347237) (lf 105563585773596) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 9150593966940080570422) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630362445917470762) (lf 6493929530858903093260) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 1138800) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105564995961004) (lf 11543429164) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916741) (lf 1026932871938097228) (lf 14295916741) (lf 14295916741)) (node (lf 1153058410315186360) (lf 8191237156723686408214) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9731940489) (lf 1117009264881107028) (lf 9731940489) (lf 9731940489)) (node (lf 141300197695665) (lf 16643981398) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690001999) (lf 8412724223781565628506) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 7231979450987862016036) (lf 3211559) (lf 3211559))) (node (node (lf 120956816408716) (lf 1116998268757737496) (lf 120956816408716) (lf 120956816408716)) (node (lf 1035941177416278150) (lf 8265123224305089069100) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 909834889216999492) (lf 3490139) (lf 3490139))) (node (node (lf 1035927981531652230) (lf 7822194192156302082076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8117504253868195217548) (lf 9150503900445091135552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909)) (lf 1138712)))) (node (node (node (node (lf 548899) (lf 819740897712504843) (lf 548899) (lf 548899)) (node (lf 90673421238057828838834188) (lf 7822320292945868685340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714439) (lf 8486511185782886891584) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 7453367388276404027404) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311014) (lf 109964048269376) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 136354475966664) (lf 112157703094348) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260675) (lf 828759098794573850) (lf 3260675) (lf 3260675))) (node (node (lf 1745053) (lf 125351842578443) (lf 1745053) (lf 1745053)) (node (lf 1613893) (lf 16643981418) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 1117015860944175200) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375425) (lf 936849888703545382) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293661) (lf 116555346771992) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614601) (lf 900819988146356278) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266394278) (lf 130854232850440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359083) (lf 7674728344649111994430) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 12214255627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 1035913683047989276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573321) (lf 954873077937373256) (lf 123709085573321) (lf 123709085573321)) (node (lf 991351) (lf 855766396733489174) (lf 991351) (lf 991351))) (node (node (lf 7527046286980775231620) (lf 1008911876090232843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362575901) (lf 125357748158536) (lf 4362575901) (lf 4362575901)) (node (lf 990912328639266970) (lf 1008922871877861460) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 114361557975072) (lf 3244301) (lf 3244301))) (node (node (lf 153933775577110) (lf 13422362648) (lf 153933775577110) (lf 153933775577110)) (node (lf 117111747322053) (lf 864785693971841068) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 130856782831710) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 8560081977201117233194) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 1026943867054456856) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1035927976699150390) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196222757368004680) (lf 7674755336560062316552) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3252619) (lf 8560289157077627813956) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 15033171979) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 1026906484464451612) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1035937872975020104) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 1071953478404145174) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842271574581133446) (lf 1008918473160097803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864796144030826654) (lf 123159530176596) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 1026943867054456918) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 1044957166320730144) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 1026915279751708696) (lf 1286173) (lf 1286173)) (node (lf 56630151028807) (lf 8043735273822407524396) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474425509) (lf 101164196823048) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391829) (lf 8560172052492199690288) (lf 3391829) (lf 3391829))) (node (node (lf 1368103) (lf 10469687324) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 100063075188790) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 7453160222693544607756) (lf 1941613) (lf 1941613)) (lf 3539325))) (node (node (node (lf 9740205143287027277830) (lf 918828891043889196) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105564995944592) (lf 126455380754476) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641470535) (lf 8412697194487219961932) (lf 52232641470535) (lf 52232641470535)) (node (lf 1711431637323710524) (lf 8191246163922941165590) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14026940553) (lf 125353386082390) (lf 14026940553) (lf 14026940553)) (node (lf 140750441922736) (lf 14630600794) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510338079) (lf 9150593986731289870426) (lf 6510338079) (lf 6510338079)) (node (lf 3244331) (lf 7305793448880598712356) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 1008916274136809496) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 981879284283686956) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 8560036922513145774088) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375457) (lf 130855038550084) (lf 3375457) (lf 3375457))) (node (node (lf 90068884478223274941366282) (lf 8486276978811053899804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 8412670166292385923136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902830) (lf 7453250294686092181516) (lf 16040902830) (lf 16040902830)) (lf 105557411430411)))) (node (node (node (node (lf 1204357) (lf 85770967367708) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 8412634117704157593628) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 1026926275271098432) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 8191264172823892541452) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 100064618741814) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955625001034) (lf 1008922871206690900) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3482023) (lf 1044925280483049504) (lf 3482023) (lf 3482023))) (node (node (lf 47830433718291) (lf 774704900767711256) (lf 47830433718291) (lf 47830433718291)) (node (lf 55531042054213) (lf 8043600165833586163756) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 125351842627684) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506497) (lf 7231979452087373643814) (lf 3506497) (lf 3506497))) (node (node (lf 87045020344130017658339344) (lf 123151745466392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455598217) (lf 8412634131997808754742) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870067985174806694) (lf 8560145008904202862600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506539) (lf 8560181067388035842110) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483134469) (lf 12886040640) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 8412697168098940895260) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 981894675970048072) (lf 123709085524113) (lf 123709085524113)) (node (lf 974951) (lf 1044917583901622294) (lf 974951) (lf 974951))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 1302673) (lf 1302673)) (node (lf 4362592311) (lf 136352864600136) (lf 4362592311) (lf 4362592311)) (node (lf 6241869909) (lf 1026937270790029396) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 891820483057057824) (lf 3211535) (lf 3211535))) (node (node (lf 10404098780955983101962) (lf 14630469656) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125907571875973) (lf 8043681230626878980140) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 7453115184498247565320) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 7674728333653995716650) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 1117015860944044056) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 8265123229802647207990) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835899593) (lf 1071971069650927624) (lf 136904835899593) (lf 136904835899593)) (node (lf 3449251) (lf 8560289158177139441734) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 15301959780) (lf 319495) (lf 319495)) (node (lf 62126769446957) (lf 85769424027676) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 1117002666804641864) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 141303956299961) (lf 936849887629803542) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288473613) (lf 112157702848523) (lf 3288473613) (lf 3288473613)) (node (lf 35738356162593) (lf 14227996756) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304989) (lf 1117015860944044118) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 6494019616045590200356) (lf 3473693) (lf 3473693))) (node (node (lf 51129505521677) (lf 981884780365135896) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217785703672605851654) (lf 954857686519414828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 999873890375434248) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539285) (lf 1071984266475012144) (lf 3539285) (lf 3539285))) (node (node (lf 10847144912193109417990) (lf 126454307012636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 900825484362317888) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 6272586616372495335436) (lf 7315742765) (lf 7315742765)) (lf 3441023))) (node (node (node (lf 109960357789828) (lf 1008900880973791243) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 9150566957436944203852) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17181802716) (lf 8191291199919214952470) (lf 17181802716) (lf 17181802716))) (node (node (lf 1812127763) (lf 7516897291) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 1035947768177016922) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 1071965573971755044) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 109958679560216) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 1008900882047959084) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777095) (lf 7305676339897124077576) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 1044943977549987910) (lf 3514795) (lf 3514795))) (node (node (lf 783720904639398026) (lf 819740901605031964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 981890277923536960) (lf 6376005711) (lf 6376005711)) (node (lf 62129722695761) (lf 1071953477733056524) (lf 62129722695761) (lf 62129722695761)) (lf 116557292929048))))) (node (node (node (node (node (lf 286725) (lf 125353386082328) (lf 286725) (lf 286725)) (node (lf 33538124898341) (lf 864776896133988380) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448519) (lf 1116998268757917760) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792527921200) (lf 936849886958714892) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 221195) (lf 94567329038380) (lf 221195) (lf 221195)) (node (lf 105015777091735) (lf 119858981978166) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950549) (lf 8486529206778466173004) (lf 16711950549) (lf 16711950549)) (node (lf 25636356158) (lf 747682203089240090) (lf 25636356158) (lf 25636356158))) (node (node (lf 14161207443) (lf 119853881704459) (lf 14161207443) (lf 14161207443)) (node (lf 15235326147) (lf 15301689444) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 1026943867457142880) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 828759099599880230) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 1008918473160097816) (lf 12819095703) (lf 12819095703)) (node (lf 12101532530700077023300) (lf 1035922479409578028) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143526599) (lf 8560081958509419560968) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 999913478834339920) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597575) (lf 85769020735499) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 8412670146501176623132) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 1116998268758130752) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023635) (lf 1071984264059093004) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 918839882200645643) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819194011) (lf 12885819456) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066955) (lf 1117009263874195540) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 891809487940616224) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279848181766) (lf 1008892084880637976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97926681115943860034904068) (lf 7527136367765052981292) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17248821471) (lf 136347495825514) (lf 17248821471) (lf 17248821471)) (node (lf 3227973) (lf 7674737338654227218470) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 136347495612440) (lf 2885984291) (lf 2885984291)) (node (lf 15638012041) (lf 8412670160794827784246) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642343) (lf 8560172030501967134728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441009) (lf 7674737355146901635140) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074084997) (lf 14228185172) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 981894677043822664) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986667575) (lf 828753600967917590) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695883) (lf 1026930675263766600) (lf 1695883) (lf 1695883)) (node (lf 12953575607) (lf 125358016593996) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 1117009263874408532) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 936857579513495584) (lf 3162391) (lf 3162391))) (node (node (lf 10537361555) (lf 917528) (lf 10537361555) (lf 10537361555)) (node (lf 8412670172896167502018) (lf 8043699245025388494892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139018789) (lf 7305586267904576503816) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457357) (lf 1044936280431722544) (lf 3457357) (lf 3457357))) (node (node (lf 125905692565667) (lf 136347495776280) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 8412724203990356328502) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093896) (lf 675616912067182604) (lf 136355080093896) (lf 136355080093896)) (node (lf 3219847) (lf 1071978771064275024) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 917511) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 109962706092076) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287651155091524) (lf 954875278302806092) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 141303956185273) (lf 7305793441184017317910) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288604689) (lf 1035944471588290644) (lf 3288604689) (lf 3288604689)) (node (lf 1441187618913386528) (lf 15435874390) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1826911) (lf 7517061206) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 855785095276511268) (lf 3244321) (lf 3244321))) (node (node (lf 10537361549) (lf 1035933474257109016) (lf 10537361549) (lf 10537361549)) (node (lf 927851487757353094) (lf 94565114232876) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1044961022799544484) (lf 8560027915313891016712) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391835) (lf 1044939579503476798) (lf 3391835) (lf 3391835))) (node (node (lf 819750800901554310) (lf 7084324429206577840156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 8043699256020504772672) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 130851279208460) (lf 7315693613) (lf 7315693613)) (lf 85763786211339)))) (node (node (node (node (lf 548875) (lf 136348502523928) (lf 548875) (lf 548875)) (node (lf 33538124849165) (lf 864776897476165660) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972619) (lf 981890279399964736) (lf 14966972619) (lf 14966972619)) (node (lf 974965) (lf 7305766414088694906892) (lf 974965) (lf 974965))) (node (node (lf 1269899) (lf 954863185621057590) (lf 1269899) (lf 1269899)) (node (lf 105015642742935) (lf 12214681654) (lf 105015642742935) (lf 105015642742935)) (node (lf 16644833492) (lf 1035940071595622476) (lf 16644833492) (lf 16644833492)) (node (lf 17248821441) (lf 7305676349792728727578) (lf 17248821441) (lf 17248821441))) (node (node (lf 1745043) (lf 123152416636939) (lf 1745043) (lf 1745043)) (node (lf 14161633475) (lf 15435956326) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051153) (lf 1035951067114553440) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244351) (lf 882806693175001126) (lf 3244351) (lf 3244351))) (node (node (lf 53328528793625) (lf 1117004865827602456) (lf 53328528793625) (lf 53328528793625)) (node (lf 110514274869385) (lf 1116987273641852972) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143297191) (lf 936849886690279432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 130856783380574) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907620) (lf 981870486714236956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461164236816) (lf 918844282260521032) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958565) (lf 747680004065984534) (lf 958565) (lf 958565))) (node (node (lf 6346382602072256233604) (lf 105558888153099) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1392794) (lf 13422477384) (lf 1392794) (lf 1392794)) (node (lf 999920078253867210) (lf 981901274516242516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 104465953177632) (lf 3326217) (lf 3326217))) (node (node (lf 100066162565254) (lf 11543085080) (lf 100066162565254) (lf 100066162565254)) (node (lf 117111747289283) (lf 8265006130714777223212) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 101166881873968) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211591) (lf 1071978768245702694) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 119853881704472) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 981884780365398070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 8191246156226359771144) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359091) (lf 8191291225207982391364) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 14630838362) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1026930673720262728) (lf 6107619411) (lf 6107619411)) (node (lf 136356019617974) (lf 828759098526138390) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1433759) (lf 109960223391816) (lf 1433759) (lf 1433759)) (node (lf 106115691372703) (lf 136353133035596) (lf 106115691372703) (lf 106115691372703)) (node (lf 105180088500219139439820828) (lf 119853881704534) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3490073) (lf 999913472794427424) (lf 3490073) (lf 3490073))) (node (node (lf 14698143899) (lf 94563771711512) (lf 14698143899) (lf 14698143899)) (node (lf 8412670172896167501956) (lf 918828889500385324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304034852) (lf 6493947543058389352456) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244369) (lf 7674701315354766327856) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565637) (lf 109961632350236) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827885064449117683724) (lf 1026920777712959542) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1630362445917274154) (lf 828744804203675660) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 16643981319) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318457409680) (lf 119858310889516) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832804037) (lf 112157300277324) (lf 14832804037) (lf 14832804037)) (node (lf 893021) (lf 8560172038198548529174) (lf 893021) (lf 893021))) (node (node (lf 11879456909) (lf 119855827861590) (lf 11879456909) (lf 11879456909)) (node (lf 106115624272048) (lf 123159932829786) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338135) (lf 8486511200076538052698) (lf 6510338135) (lf 6510338135)) (node (lf 3227943) (lf 7305766427282834440228) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 918844280247222296) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 8412697176895033917484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 7305658325498614562824) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 936856486981271620) (lf 3539291) (lf 3539291))) (node (node (lf 1400875) (lf 774704903586414620) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 954868679890862144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 7010510422517748121612) (lf 15906480301) (lf 15906480301)) (lf 94567060045848)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 900805694897848348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845519) (lf 1008911876761583680) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 7674728317161321299980) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 1008906378532012043) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974287310998) (lf 112163071557696) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1794139) (lf 1117004865827848268) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1044936278955327514) (lf 3318163) (lf 3318163))) (node (node (lf 1745029) (lf 7517061131) (lf 1745029) (lf 1745029)) (node (lf 55530236715075) (lf 16643981424) (lf 55530236715075) (lf 55530236715075)) (node (lf 1585320401457348688) (lf 1035953265735155812) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193))) (node (node (lf 35736342700049) (lf 116555749425176) (lf 35736342700049) (lf 35736342700049)) (node (lf 15638012103) (lf 7822338321638029361206) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 7231979435594699227144) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391851) (lf 8191237178713918963774) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 12885426183) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 85769021210652) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 8043735289215570313288) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 882787994900365334) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 1026926274868150283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4094009373) (lf 126457259802696) (lf 4094009373) (lf 4094009373)) (node (lf 999919527894007962) (lf 1008922872280514644) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 122058139484192) (lf 3260685) (lf 3260685))) (node (node (lf 153933305790472) (lf 13690830872) (lf 153933305790472) (lf 153933305790472)) (node (lf 125907840344261) (lf 9150449846254446313516) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 828739306377019400) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 891813892698193962) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 1035951066443415576) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 100062672371766) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835916005) (lf 8191264170624869285896) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375481) (lf 1071984267817189444) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 15301640199) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 9150611967044938924060) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 9150620998433449492552) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 855785094336987158) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187857) (lf 112157300195339) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 125358553464916) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 1035951066443415638) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 130857453813792) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 94565113888792) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 8265096202707324796972) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681061) (lf 882780298318970888) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424597) (lf 1071965574777061424) (lf 3424597) (lf 3424597))) (node (node (lf 56628540203047) (lf 119857237147676) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 1116992771199942710) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194667) (lf 7674521151578461880332) (lf 7584194667) (lf 7584194667)) (lf 3359103))) (node (node (node (lf 79174032212100) (lf 954857684640038923) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691405347) (lf 11543593004) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 8486484170782192386124) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105581) (lf 8560181045397803286550) (lf 2105581) (lf 2105581))) (node (node (lf 14027202705) (lf 126452897726550) (lf 14027202705) (lf 14027202705)) (node (lf 140750441873584) (lf 14630649946) (lf 140750441873584) (lf 140750441873584)) (node (lf 6376087639) (lf 8486529214475047567450) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 7674728330355460833316) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1026930672914726936) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 9150566939844758159404) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 1071947979906400264) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 909835988728627270) (lf 3408225) (lf 3408225))) (node (node (lf 11745468587) (lf 774704904928591900) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 954868681233039424) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 8560054939110678544396) (lf 131407076245678) (lf 131407076245678)) (lf 109960223064088)))) (node (node (node (node (lf 1335429) (lf 85767678558219) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 918820093004709916) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 1026926275673751616) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 1071967771384430604) (lf 811059) (lf 811059))) (node (node (lf 112709673787525) (lf 100063074762763) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622839) (lf 123158187999296) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 1026937269984608340) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3514795) (lf 101166210138144) (lf 3514795) (lf 3514795))) (node (node (lf 47830836387863) (lf 900805692213133336) (lf 47830836387863) (lf 47830836387863)) (node (lf 55531042086981) (lf 8264961094718503436332) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323032608) (lf 1117018059967381604) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522881) (lf 7305793449980110340134) (lf 3522881) (lf 3522881))) (node (node (lf 87046200935750735069642768) (lf 125351037157400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638012101) (lf 918834386655871030) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841)) (node (lf 3539307) (lf 8560226103384309628990) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630618117) (lf 13422878792) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8486484144393913319452) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322191048) (lf 1035937872303800392) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974935) (lf 6272631657866327261206) (lf 974935) (lf 974935))) (node (node (lf 1433745) (lf 918844280247222283) (lf 1433745) (lf 1433745)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 6241869901) (lf 9150611997831264501844) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 936856480001851424) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 15033171992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 8412616112101741101100) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 7674476113383164837896) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 1071967773397696554) (lf 3244363) (lf 3244363))) (node (node (lf 1315075282931302404) (lf 125351439925272) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 981896882577490058) (lf 8412697182392592056374) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117020816129425608) (lf 8560289124092278980616) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473785) (lf 1071978770393186374) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (node (lf 62125695672337) (lf 1116978477548781596) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 954875276960628812) (lf 1744981) (lf 1744981)) (node (lf 16712130793) (lf 999900282413105174) (lf 16712130793) (lf 16712130793))) (node (node (lf 5435957261) (lf 1117004866834595916) (lf 5435957261) (lf 5435957261)) (node (lf 1441187619047702576) (lf 136353669906516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 125351439925334) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 7010528450110397169700) (lf 3490077) (lf 3490077))) (node (node (lf 10478020867438799962124) (lf 900825483422728216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217821735768159698950) (lf 9150539918246993887276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474179749) (lf 1044909887320227848) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359063) (lf 882809992917844030) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120685952352403462) (lf 10469851164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 8043681241621995257920) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194661) (lf 828747003226963980) (lf 7584194661) (lf 7584194661)) (lf 3473791))) (node (node (node (lf 109960827576454) (lf 1026915279751708683) (lf 109960827576454) (lf 109960827576454)) (node (lf 34638307680279) (lf 109963377180726) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856248672278) (lf 8412724216084984234060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986733119) (lf 1071971070590451734) (lf 7986733119) (lf 7986733119))) (node (node (lf 1237139) (lf 136348502523990) (lf 1237139) (lf 1237139)) (node (lf 5033746499) (lf 15033253984) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 1035947768579670106) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 8191291207615796346916) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 1117002666804314136) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 9150593961442522431532) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 8191120055436793167880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539297) (lf 130855172767814) (lf 3539297) (lf 3539297))) (node (node (lf 1417261) (lf 9150404801462079504412) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1008911876090413120) (lf 5302214727) (lf 5302214727)) (node (lf 62129722695729) (lf 855785093665898508) (lf 62129722695729) (lf 62129722695729)) (lf 5771558919))))) (node (node (node (node (node (lf 548869) (lf 126452897726488) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 8043645193033766928412) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 8265123235300205346880) (lf 14966989007) (lf 14966989007)) (node (lf 13577312604388730732592) (lf 999900281742016524) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 352267) (lf 864791193073483830) (lf 352267) (lf 352267)) (node (lf 135802505339063) (lf 123157516910646) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711852233) (lf 1026932872340865100) (lf 16711852233) (lf 16711852233)) (node (lf 210014640521278) (lf 855768595756744730) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14161240211) (lf 119854284357643) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 15301738596) (lf 13624729795) (lf 13624729795)) (node (lf 123160269275294) (lf 1026943867859796064) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 7010555472807673069606) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 1026932871938015256) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614661) (lf 1035922479812231212) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526567) (lf 855785093397463048) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506533) (lf 1044949475108126800) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204363) (lf 85769423388683) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 954848890023739420) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 7822338331533634011208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 693636808134836246) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 954868683179196480) (lf 112710479093893) (lf 112710479093893)) (node (lf 1556650) (lf 136352327729216) (lf 1556650) (lf 1556650)) (node (lf 122610245066907) (lf 8265123246295321624660) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 999895880608120864) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 1026906483658555416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 112713432342723) (lf 7822284272944942678060) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490641) (lf 882787998188994582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293509) (lf 8560181054193896308774) (lf 3293509) (lf 3293509))) (node (node (lf 2886000675) (lf 1008926169741606936) (lf 2886000675) (lf 2886000675)) (node (lf 8560226109437932765320) (lf 954863183674900534) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129454243913) (lf 1071964472581062664) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457393) (lf 8191246189211708604484) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 14227767307) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 8486511165991677591580) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 981894677446475848) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7231871356900223533078) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 1026930672914726923) (lf 1302663) (lf 1302663)) (node (lf 12953575599) (lf 126457528238156) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 1008926169741606998) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 999907975236206624) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 16643981336) (lf 120407060603027) (lf 120407060603027)) (node (lf 7822338331541218279556) (lf 8265060173910305767468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280644) (lf 7674521149379438624776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490125) (lf 130854233178160) (lf 3490125) (lf 3490125))) (node (node (lf 15369281699) (lf 94568469331996) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1008906379203444790) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080077512) (lf 6051207673089068548108) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375485) (lf 1071984268622495824) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 1106032) (lf 1122313) (lf 1122313)) (node (lf 106114751766673) (lf 112161729380396) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804051) (lf 954875278705459276) (lf 14832804051) (lf 14832804051)) (node (lf 17249018041) (lf 7453367393773962166294) (lf 17249018041) (lf 17249018041))) (node (node (lf 5436088337) (lf 116555346771979) (lf 5436088337) (lf 5436088337)) (node (lf 106115691389105) (lf 868438) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034775) (lf 136347495776342) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 891813892295540772) (lf 3277089) (lf 3277089))) (node (node (lf 14832345243) (lf 105560230330392) (lf 14832345243) (lf 14832345243)) (node (lf 8486430125394151096454) (lf 94565516886060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062975421309026468) (lf 1071946880394756104) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440987) (lf 130854635896894) (lf 3440987) (lf 3440987))) (node (node (lf 1035923583015338118) (lf 7379472334386467536924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 918839884214009920) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 7010501415318493364236) (lf 7315497005) (lf 7315497005)) (lf 1105944)))) (node (node (node (node (lf 286739) (lf 10470088732) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 9150449837458353291292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 958563) (lf 7674701295563557027852) (lf 958563) (lf 958563))) (node (node (lf 1400971) (lf 100064618528822) (lf 1400971) (lf 1400971)) (node (lf 135801968320663) (lf 12214730806) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644735176) (lf 1035940071998275660) (lf 16644735176) (lf 16644735176)) (node (lf 141303889002688) (lf 7453250302382673575962) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1286277) (lf 123152819290123) (lf 1286277) (lf 1286277)) (node (lf 15235375299) (lf 136354877866086) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051105) (lf 123152819372128) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309887) (lf 891813892429758502) (lf 3309887) (lf 3309887))) (node (node (lf 35736342732825) (lf 1008922871206674456) (lf 35736342732825) (lf 35736342732825)) (node (lf 14027399367) (lf 864791191529979958) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 999900281473581064) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 130857454469224) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 11543085067) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 1008892084881113116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858317001) (lf 918844282663174216) (lf 114912858317001) (lf 114912858317001)) (node (lf 958549) (lf 792716001010778134) (lf 958549) (lf 958549))) (node (node (lf 7526974222789667537028) (lf 981890277923356679) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12752076954) (lf 119860189937736) (lf 12752076954) (lf 12752076954)) (node (lf 999920078253867162) (lf 9150566961834990714964) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 107764488110112) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 12214255640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840311491) (lf 8486367059599694495788) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 122058139672670) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 1071984265803923494) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 119854284357656) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 1008906378532274230) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738633) (lf 8560181037701221892104) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391859) (lf 8560226106682844512324) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1351813) (lf 14630871130) (lf 1351813) (lf 1351813)) (node (lf 16040452267) (lf 8486529180390187106332) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 9150611991234194735176) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 7010555464011580047382) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 112159246434380) (lf 1695903) (lf 1695903)) (node (lf 12819292335) (lf 14227783764) (lf 12819292335) (lf 12819292335)) (node (lf 15101305051) (lf 119854284357718) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 1044949469739221024) (lf 3522841) (lf 3522841))) (node (node (lf 14698111123) (lf 981879282806915096) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 9150503889449974857772) (lf 1630279) (lf 1630279)) (node (lf 130307766132963) (lf 828747002958528520) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342673) (lf 8560145030894435418160) (lf 3342673) (lf 3342673))) (node (node (lf 15369281669) (lf 112160655638556) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947084) (lf 1026920778115612726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355929156955920744490) (lf 7010438364923710062604) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3473789))) (node (node (node (lf 9740205138888510980100) (lf 16644104312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 864788446912544912) (lf 123156845821996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810645) (lf 1117004865827684428) (lf 1810645) (lf 1810645)) (node (lf 892989) (lf 1071964473520586774) (lf 892989) (lf 892989))) (node (node (lf 14026940557) (lf 123154362794070) (lf 14026940557) (lf 14026940557)) (node (lf 1153027620231119024) (lf 125358956118106) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690001951) (lf 1008926170412744794) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 7674701308757696561188) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 954873077803057176) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 8486484153190006341676) (lf 1646665) (lf 1646665)) (node (lf 13208400238713586335814) (lf 7674593206973476683784) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3178845) (lf 999906881764573252) (lf 3178845) (lf 3178845))) (node (node (lf 58827026571307) (lf 8264916049926136627228) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898132620) (lf 8043735284817523802176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307430383788) (lf 828755799320117260) (lf 130307430383788) (lf 130307430383788)) (lf 94560952975371)))) (node (node (node (node (lf 1106053) (lf 900805696441352220) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 9150593972437638709312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 8560172032700990390284) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 1035927978913873974) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107986675685179542) (lf 116561118134336) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52233044189259) (lf 1117004865827897420) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326211) (lf 7674737332057157451802) (lf 3326211) (lf 3326211))) (node (node (lf 116558702723204) (lf 9329049706) (lf 116558702723204) (lf 116558702723204)) (node (lf 46734412161093) (lf 7822239236948668891180) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348640) (lf 1035953266137808996) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440961) (lf 1044936279760633894) (lf 3440961) (lf 3440961))) (node (node (lf 53328528744465) (lf 1117009263874179096) (lf 53328528744465) (lf 53328528744465)) (node (lf 13490512009) (lf 8043699250522946633782) (lf 13490512009) (lf 13490512009)) (node (lf 9076843046387410583718) (lf 7305766411889671651336) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441003) (lf 8560172060188781084734) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 1116978477548617756) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 8412670170690432434248) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147479) (lf 891795194289324054) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 105560230330379) (lf 1187979) (lf 1187979)) (node (lf 1423172670715166748) (lf 13422641224) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1810525) (lf 9150593983432754987092) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 127555697704992) (lf 3326221) (lf 3326221))) (node (node (lf 153933775577096) (lf 14227767320) (lf 153933775577096) (lf 153933775577096)) (node (lf 112713432342661) (lf 7822320301741961707564) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 7231754255613330292744) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 1044936280029069354) (lf 3457353) (lf 3457353))) (node (node (lf 15235113123) (lf 123152416636952) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 100063075024950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 8191291192222633558024) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408249) (lf 8560226107782356140102) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 1035913683316555804) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 109958679838792) (lf 14698569923) (lf 14698569923)) (node (lf 141303956300009) (lf 882806692101259286) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1140957193) (lf 112159515033676) (lf 1140957193) (lf 1140957193)) (node (lf 35738356260913) (lf 126458065109076) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 123152416637014) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 828753601907441700) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477275) (lf 94565516541976) (lf 33537319477275) (lf 33537319477275)) (node (lf 56630687883331) (lf 8412670155297269645356) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 891787497707929608) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473749) (lf 8560226095687728234544) (lf 3473749) (lf 3473749))) (node (node (lf 10846928735012479320070) (lf 123155772080156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323595) (lf 1116992771199991862) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742821) (lf 8191029985643268849676) (lf 7315742821) (lf 7315742821)) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 94567060389932) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515685) (lf 11543642156) (lf 1515685) (lf 1515685)) (node (lf 65427317907527) (lf 981896876067078220) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105565) (lf 7674755344256643710998) (lf 2105565) (lf 2105565))) (node (node (lf 936845489248239752) (lf 7114244107) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1597507) (lf 136354072559706) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 1026940568922259546) (lf 6376054863) (lf 6376054863)) (node (lf 3375405) (lf 7674737337554715590692) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 1035937872303685656) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 8412724198492798189612) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 828755799051681800) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440993) (lf 936857586492899398) (lf 3440993) (lf 3440993))) (node (node (lf 11611234467) (lf 9150359765465805717532) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 954868681635692608) (lf 5436465227) (lf 5436465227)) (node (lf 16040706222) (lf 7010555458514021908492) (lf 16040706222) (lf 16040706222)) (lf 109955994812427)))) (node (node (node (node (lf 1597573) (lf 981870486713761803) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 918820093407363100) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 1035933474928508992) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 8560226075896518934540) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 1116992772206690358) (lf 95118293082253) (lf 95118293082253)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287955624935450) (lf 1035944469373567060) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3547567) (lf 999890383049900064) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 954848888546885656) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926090784102505085681668) (lf 819749697698054188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 1117018059967430756) (lf 15101321437) (lf 15101321437)) (node (lf 3547567) (lf 7674728331454972461094) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 126450683002904) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490495625) (lf 9150503894947532996662) (lf 13490495625) (lf 13490495625)) (node (lf 62129454243941) (lf 7453367386077380771848) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 1071971073274806334) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 13422911560) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 981870487788011548) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 109958277021768) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974903) (lf 6493992586751244533782) (lf 974903) (lf 974903))) (node (node (lf 1695889) (lf 954873077803057163) (lf 1695889) (lf 1695889)) (node (lf 4228309039) (lf 13690912844) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 1035944469642133588) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 999906875724562464) (lf 3260687) (lf 3260687))) (node (node (lf 10404368998033136959498) (lf 15301640216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747289221) (lf 900814490588217388) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8190984947447971807240) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 8560226092389193351210) (lf 3342667) (lf 3342667))) (node (node (lf 1315106069256880132) (lf 125351842578456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981897982089117834) (lf 981884781439172662) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093924) (lf 1071978766232436744) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506553) (lf 1071984267951407174) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 15435874315) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681342992) (lf 1116978477548830748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308438262509879364) (lf 8043735291414593568844) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775456441) (lf 1044936278686892054) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731785) (lf 116557292945492) (lf 2214731785) (lf 2214731785)) (node (lf 1441187619047702560) (lf 14630469718) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832803997) (lf 125351842578518) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 8560054952304818077732) (lf 3522845) (lf 3522845))) (node (node (lf 10478164998020239958042) (lf 105558888153112) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 113812943986883) (lf 981879282807259180) (lf 113812943986883) (lf 113812943986883)) (node (lf 130307497435301) (lf 130851010773000) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 891817192172601406) (lf 3424599) (lf 3424599))) (node (node (lf 100617059360931) (lf 10469900316) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301381) (lf 900825485704495168) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 7453178237092054122508) (lf 7584194637) (lf 7584194637)) (lf 3506559))) (node (node (node (lf 109960827576452) (lf 94565113888779) (lf 109960827576452) (lf 109960827576452)) (node (lf 34638307581975) (lf 112162400469046) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 1008918473831350348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25636552798) (lf 8560289131788860375062) (lf 25636552798) (lf 25636552798))) (node (node (lf 1269907) (lf 1008926169741606923) (lf 1269907) (lf 1269907)) (node (lf 13356277955) (lf 15033303136) (lf 13356277955) (lf 13356277955)) (node (lf 123160269373646) (lf 119854284488794) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178801) (lf 1071971071529975844) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 954875276826345496) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 1026915280154820652) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288199) (lf 828759097586614280) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375461) (lf 936859785516154954) (lf 3375461) (lf 3375461))) (node (node (lf 26941055131685) (lf 7379562406379015110684) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1026926274868330560) (lf 6375989323) (lf 6375989323)) (node (lf 62129722499121) (lf 882806691430170636) (lf 62129722499121) (lf 62129722499121)) (lf 9060401176))))) (node (node (node (node (node (lf 155659) (lf 7113736203) (lf 155659) (lf 155659)) (node (lf 33538393350181) (lf 8412580074508629049372) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040730831) (lf 8412697187890150195264) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792527724592) (lf 1044936278015803404) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 614411) (lf 900819990092513334) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 125356540198966) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950537) (lf 1026932872743518284) (lf 16711950537) (lf 16711950537)) (node (lf 17249018081) (lf 828753601236353050) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286291) (lf 1035951068658057312) (lf 1286291) (lf 1286291)) (node (lf 14161600707) (lf 136354743648356) (lf 14161600707) (lf 14161600707)) (node (lf 122610177917086) (lf 9150612004428334268512) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522871) (lf 1071953479477887014) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 112157300195352) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 94565517049900) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 882806691161735176) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359079) (lf 130855843856464) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335435) (lf 1116978478555529244) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 954848890426392604) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901283135817486237712) (lf 8043699260418551283784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510632146) (lf 6125012669280108625942) (lf 16510632146) (lf 16510632146))) (node (node (lf 112711552835717) (lf 954868679756480523) (lf 112711552835717) (lf 112711552835717)) (node (lf 1556634) (lf 112163608428616) (lf 1556634) (lf 1556634)) (node (lf 122610245001371) (lf 8412697198885266473044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 1044931877552914464) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 1035913683047514136) (lf 86871553228934) (lf 86871553228934)) (node (lf 117111478853827) (lf 864785692227010604) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305041) (lf 96764875374624) (lf 15101305041) (lf 15101305041)) (node (lf 3342661) (lf 8560226090190170095654) (lf 3342661) (lf 3342661))) (node (node (lf 3422871587) (lf 1026940568519524376) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 954863184077553718) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 7453376393276635529224) (lf 66527500755017) (lf 66527500755017)) (node (lf 3482023) (lf 8560181070686570725444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 1106006) (lf 1155205) (lf 1155205)) (node (lf 16040468655) (lf 1008892085552283676) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 8486529204579442917448) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 8191102048734865047574) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 1035937874518523976) (lf 1433735) (lf 1433735)) (node (lf 12953575583) (lf 13691076684) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 1026940568519524438) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 1044943972181000224) (lf 3277079) (lf 3277079))) (node (node (lf 14698127515) (lf 864785690750451736) (lf 14698127515) (lf 14698127515)) (node (lf 8412670170696942895236) (lf 8412634126500250615852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280612) (lf 8191029983444245594120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178833) (lf 7231979457584931782704) (lf 3178833) (lf 3178833))) (node (node (lf 11611185285) (lf 100066027552796) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162629) (lf 1008906379606097974) (lf 59928820162629) (lf 59928820162629)) (node (lf 1630362445917470794) (lf 6272568601973985820684) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3391869) (lf 1071984269562019934) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40133852209157) (lf 917515) (lf 40133852209157) (lf 40133852209157)) (node (lf 864788446912544912) (lf 116559775957036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 9150539935839179931724) (lf 1745107) (lf 1745107)) (node (lf 16712016057) (lf 7674728322658879438870) (lf 16712016057) (lf 16712016057))) (node (node (lf 5436219409) (lf 116555749425163) (lf 5436219409) (lf 5436219409)) (node (lf 141300197744825) (lf 917590) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338139) (lf 136347495825494) (lf 6510338139) (lf 6510338139)) (node (lf 3195173) (lf 936849888569327652) (lf 3195173) (lf 3195173))) (node (node (lf 14832345229) (lf 105560632983576) (lf 14832345229) (lf 14832345229)) (node (lf 1035937878814244998) (lf 1116987273641639980) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1062977070777794724) (lf 828753600028393480) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3473755) (lf 891820490707484740) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981061849222) (lf 7527046286976412385308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 918839884616663104) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 8560027917512914272268) (lf 15906676941) (lf 15906676941)) (lf 196619)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 7527172387765978988572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972615) (lf 8412724209487914467392) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 8560145011103226118156) (lf 958547) (lf 958547))) (node (node (lf 1663115) (lf 981884780365135883) (lf 1663115) (lf 1663115)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16644833480) (lf 9150621000632472748108) (lf 16644833480) (lf 16644833480)) (node (lf 3162371) (lf 7674611231267590848538) (lf 3162371) (lf 3162371))) (node (node (lf 14295474309) (lf 125351439925259) (lf 14295474309) (lf 14295474309)) (node (lf 8338874188302428700867) (lf 917610) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1117015860944126048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 1026937269984591896) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035271) (lf 8043681236124437119030) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266394310) (lf 1044936277747367944) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3228009) (lf 7305793463174249873470) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 1026906483659030556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 9150503904843137646664) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 101165136347158) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 981890277923356683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362575917) (lf 123158724870216) (lf 4362575917) (lf 4362575917)) (node (lf 999920078253801626) (lf 8412724220483030745172) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 108863999754272) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 12885426200) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182403) (lf 864785693569187884) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 999906877268279364) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 7010555475006696325162) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 1117012562409111576) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1026920777310191670) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 1071965572092706824) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506547) (lf 1071971073677459524) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1613957) (lf 15033491552) (lf 1613957) (lf 1613957)) (node (lf 12819226791) (lf 1026906484061798428) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1035937872572366920) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 8560081966206000955414) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695919) (lf 981896874993221643) (lf 1695919) (lf 1695919)) (node (lf 12819292319) (lf 119860995244116) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 1117012562409111638) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 130855843004448) (lf 3162395) (lf 3162395))) (node (node (lf 8043492070650799079562) (lf 1008900880973791256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 47834058006599) (lf 954857684774584364) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474425541) (lf 7231817306008113594376) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375445) (lf 8191237171017337569328) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 116558702215196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 1035927977370370102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1630361895557480490) (lf 7231799293808627335180) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506557))) (node (node (node (lf 9740205143286557491204) (lf 16643981323) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105564995960976) (lf 125355869110316) (lf 105564995960976) (lf 105564995960976)) (node (lf 1745093) (lf 8265123241897275113548) (lf 1745093) (lf 1745093)) (node (lf 761917) (lf 7674737329858134196246) (lf 761917) (lf 761917))) (node (node (lf 11879456905) (lf 123151745466379) (lf 11879456905) (lf 11879456905)) (node (lf 140750441922744) (lf 126458467762266) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338127) (lf 1008926170815397978) (lf 6510338127) (lf 6510338127)) (node (lf 3195179) (lf 8560145024297365651492) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 109956934729752) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 981879283881033772) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238713586335782) (lf 8191102041038283653128) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3318163) (lf 1044942878038360132) (lf 3318163) (lf 3318163))) (node (node (lf 10994466657705893576714) (lf 8412490002516081475612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854107422429315212) (lf 8265096213702441074752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902862) (lf 7010528436916257636364) (lf 16040902862) (lf 16040902862)) (lf 100064618266648)))) (node (node (node (node (lf 1138821) (lf 918820090991050763) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 8043699236229295472668) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8486529200181396406336) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7674737324360576057356) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 100062672109579) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107989974220062870) (lf 12885606464) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 981901273039814740) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 1071984264998617114) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 10469212184) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 819749695953223724) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600452128) (lf 9150621013826612281444) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473729) (lf 130854233096230) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293657) (lf 119852807929880) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027399365) (lf 8265060179407863906358) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 7674701293364533772296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457387) (lf 7674737351848366751806) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 12885426187) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 8265123215508996046876) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 9150539933640156676168) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 999881586956828694) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 105560632983563) (lf 1187975) (lf 1187975)) (node (lf 1564735) (lf 13422690376) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 1026937270387376212) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 15973416992) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 704536) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 900814489246040108) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 7305541231908302716936) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 1071961176327831594) (lf 3162443) (lf 3162443))) (node (node (lf 1017906985415508131) (lf 123152819290136) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 927853687049044106) (lf 1116992771199778870) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 8560226073697495678984) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424633) (lf 1071971073811677254) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 15301640203) (lf 188423) (lf 188423)) (node (lf 62126769446959) (lf 1035913683719208988) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1117002666804592712) (lf 14698569875) (lf 14698569875)) (node (lf 17249018103) (lf 891813891356016662) (lf 17249018103) (lf 17249018103))) (node (node (lf 2214731789) (lf 112159246647372) (lf 2214731789) (lf 2214731789)) (node (lf 35738356260897) (lf 14227947604) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101305037) (lf 123152819290198) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 7010510435711887654948) (lf 3440925) (lf 3440925))) (node (node (lf 33537319477261) (lf 1116987273641295896) (lf 33537319477261) (lf 33537319477261)) (node (lf 98530627489893313900199942) (lf 954857686116761644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 936823494652723208) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490133) (lf 1071978768916791344) (lf 3490133) (lf 3490133))) (node (node (lf 10847144907794593103878) (lf 125354795368476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 7822320312737077985344) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742797) (lf 1071939184081682444) (lf 7315742797) (lf 7315742797)) (lf 3408255))) (node (node (node (lf 900799099506311300) (lf 94563771711499) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1507492) (lf 136350985551916) (lf 1507492) (lf 1507492)) (node (lf 52232641372183) (lf 981896876469731404) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 8191264178321450680342) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 9060614230) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 6376054815) (lf 1026940569324912730) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 8191246171619522560036) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 109958276907032) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1008900881645305900) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726957799) (lf 7231889363602151653384) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490145) (lf 999907981276201030) (lf 3490145) (lf 3490145))) (node (node (lf 11745452195) (lf 8412535038512355262492) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 8560081960708442816524) (lf 131407076245678) (lf 131407076245678)) (lf 112159246352408)))) (node (node (node (node (lf 1204359) (lf 1008892084880637963) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 9150503880653881835548) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 105560633327680) (lf 62128917192781) (lf 62128917192781)) (node (lf 13651122103079349665842) (lf 1071971069919363084) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112710479126669) (lf 900825487650652224) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711688377) (lf 126456722931776) (lf 16711688377) (lf 16711688377)) (node (lf 12765561280206010400794) (lf 116555346788436) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3383707) (lf 1044926379994693664) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 85767678558232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97926681079912863791333380) (lf 9150404810258172526636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 126451354255462) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178821) (lf 8191237165519779430438) (lf 3178821) (lf 3178821))) (node (node (lf 87046201075363972919787536) (lf 7114244120) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15638077641) (lf 8043735279319965663286) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 7674728314962298044424) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375473) (lf 1071978769856315454) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9463472261) (lf 13691314252) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 981870488190664732) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 109958679674952) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 7010501420816051503126) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 109960223178824) (lf 1302667) (lf 1302667)) (node (lf 4228309023) (lf 119860458373196) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 116555749605460) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 1044942872669356064) (lf 3293455) (lf 3293455))) (node (node (lf 10671595675) (lf 15435874328) (lf 10671595675) (lf 10671595675)) (node (lf 125907840311429) (lf 900814490990870572) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 828744803935240200) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375437) (lf 855785096081817648) (lf 3375437) (lf 3375437))) (node (node (lf 1315106069726666756) (lf 126451354222616) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1679437) (lf 981884781841825846) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 1071984263790657544) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539321) (lf 1071978770661621834) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 1106026) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 100067101294636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531287651155091538) (lf 8265096220299510841420) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712130745) (lf 130854232965142) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473609) (lf 1008922873824018516) (lf 3288473609) (lf 3288473609)) (node (lf 11806208975238779502624) (lf 15033172054) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14832738461) (lf 1117018059967332438) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 7010555471708161441828) (lf 3178785) (lf 3178785))) (node (node (lf 85837127663781805736280076) (lf 981890277923356696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007083520195) (lf 1008900880974135340) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062977070778040516) (lf 7231862342004387381256) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490135) (lf 936853188446388286) (lf 3490135) (lf 3490135))) (node (node (lf 127005875298467) (lf 136349911810076) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 900825486107148352) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 909804095509102604) (lf 7584194605) (lf 7584194605)) (lf 3539327))) (node (node (node (lf 1138699) (lf 94567328989228) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 116560447045686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248573974) (lf 1008918474234003532) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 25636552766) (lf 1071978767171960854) (lf 25636552766) (lf 25636552766))) (node (node (lf 1728659) (lf 1026940568519524359) (lf 1728659) (lf 1728659)) (node (lf 13624713411) (lf 136354475212896) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 1117012562409242714) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260721) (lf 1071984265669705764) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 112155958018072) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 1026915280557473836) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805324288167) (lf 7305703361494888349704) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391845) (lf 1044946176573243466) (lf 3391845) (lf 3391845))) (node (node (lf 33538393350187) (lf 7527136358968959959068) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 105560230510656) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 891813890684928012) (lf 62129454063665) (lf 62129454063665)) (lf 119855827861528))))))
set_option maxRecDepth 524288 in
private def p31387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eae3e286708edb1f3433847098f9619c230fc7af0c3d1a563d5861e89971db426542b58e120ad2009c69500251a4634880128d1f1a3c009506980b241a283fc0f900ae41fa856c061215940ae046902a876b023c1da40b1811202c2057c089015d078e03081e2876f023c1db43bb811e0eea0f3c06103cd079603081e483d301840f441f9811a07e21b2c06306c904b602f812c80f7017403d40ad811202b2055c0890155049e02f812680ef017403b4fdb81163f6a0a7c08b029d0d9e031836686d3018c1b4500b860a402a87bc5e70cf143d607d812980be04a2879c68d0cf11be63d386f89fd71a2c7f550f18bd608aa877c68b1fd943b605d85f68e1b17ac1f3436b80c60daa385c76f0e191bae37587b10e1543ae2758b5c8e7b1c3c39e46cf8f821b3a874c05d2105439e0d581cea1cb02e4871c0bd0a0d1bf602e804300ed1af602e80f1210502ce35e80b2807f00fc02e86fca117422c04c407d808a01f2870c3a91559437e39486a0a1bb1ea486dc71d0e360b8a86ccced09d6332a834c23b20d11ce63e18738a1af023412080d08773023c1dc43bd811e0ef286ac37d08491b160ba80830d89434e05e80cf04d5094620982508f271e4c3e487d70cf9094612885f4801b09f400646c581f209f436250d1817a09ba867c033013143363a38426a19710342fa50c9880e431e12685f48d831b0405950c580aa04bc09050c38172032c13545018a1e1402860c6a50e9542fe19685648d6f1adc059506da0da075a3d6c7c90f5a187a83cc05520f142f606680cb0be9421606e807180aa01c283cc03500d11bb609780dd046e0032364c055006e0dfc035400d80aa1b243b786ed03aa003400190788d93015435486c9210942ee05c80cb04dd1bce3b786f2a173033c22050b780be061409347238f621c8a399c70f0e65422e84580b28d731ae40594501816610a428086b6a15f42bc17150818356420285ac6a50d6142ce25b844b09ca126a82fc06120bd320e67983a9190507be04281eea14b18a4852509d80ba4272858c74d0e1e1ad2846c08901d6088484650af8f6e1c52856c24303c5194632890ab8ce21ed43e487c6a15302e406290828ca718a4329469b8d361d5a82fc24320bd429e2218514a14b18c432850a38fae1d8e3e48762871f0e3c21e47b78f721eda35fc6bf016542863af87790fb9427e31486310ca7194c22484b90f6a117c3a8c7c90ea142760779082a13718ec2758680a133167c7f95089880e17d2074c0e92111425e12985f4a0cb02e405f906480e7017403980bd0be9406e021901aa12b1ec4375509383060a0c09550918dc61a963d886a48257017c09546fd81d201ca362c05701661b1409246af8f861aba12fc6fd04bd3fde34087d38ce23fdc3e9508f9fbe1df2846c04901551bbe37487c30ddd422e35b87c10d594226044803f01551aee35d80b28e5b1ec4396508785f611dc1ad508580d2000408f5083808201ca380c08f08020342362c6c50f621aea349c6930e011b0e3e086c2a103093c030828103c51b463ce86d0a0ff05cc08f507d809a4072394c7c10e5141ee36f819a84cf02e41335079823e01a483bc6c30f821a8283ac6930dd941ce3eb90718f921e4a837c0eb04d541b637680b30d261afa835c39d00f141a60d281d4a0cf097437ec0b30dfa1f0435b5065808e02aa831ca750b4629c2830c061049e417e0d581e280f3017403c505d80c2093c0d581e4a0b71f6c3d2c6030d331a643d25059856e415e318867f1fc2193a03ac04500e91c1e20b83e68d3b1a7438341b38366189a34dc69b0f794156261818f0a29027e04f83f08d3f1ecc34f87d320a718c434050518eee1a6c827c71905b9413680680308eeb145431684470eea1d4c22f504b835a01240e750498c7a1a02823c7110e071f543815045819e1412821c18705a141063a887c90ee540fe3148652a07b134433c503b823a09fa36bc6d70ea71ee43a946cb8d361b2a81cc04d039d1d863a787058faa1d8234bc6970e0a09fa81bc479206b1d3c3adc7d50eb540ce015802d0a7d40c626f809f02d140be321902d823a11ea815c24903f140a633e86010fa61f543cf50278a26110e3db87b90ee910ee21d80bd08854096316844708b9408e00c802d068940860d682aaa03f0a9c155808d035a092c0fc501d80ba03bc039501b80ba0e8c03c5019811e102418283bca02f02e405e850286c7018c1b150158e5e1b1e3ce86c6a02715cc2be8626a023030c0648030a01f19c43c087b90f9540360d78626a017018c2048362a01303fc22c500789ce145a802c05d00e5400e07d8114a003135c1f845258bd619e228fc4250e5214063e0874689fb149428f86788733140406684fc80eb0174078839900e93ffe33882db0f8e1f243894ffd839a07140184ffb89be19e27fcc4bb0752175c24c86710ec23fde3ea87c49feb175c1d485ca9fe718a432885471fe31ed43bfc7c90efd08361068fef8ce21be43d387cc9fdb17ac7f5c4d70cf13fa625d83a9093d3f9e25b849a9fcb10c421c80d09fc719fc7f0c7b31fbf1f543e94fdd8c5218d43294fdb820a053a7ecc6250c4616542c7825103c53f5e3148fd58c6e194a7e9cbf5055e2d627e8c45108a600c27e7c5d9161d3f362ef82590c113f2e25b84e5089612627e4c2590bbe0832327c6290c9d) (ReplayFast.packedGroup 6 0x112422f522d811e022c267922ca077190c81d5233898e48c6321811d08f640d422f4017804a005c08a522f87521732916c44f096148ae33b81688ae315c431352298d3218023d2c7a50ed91e9e1fd87a6a44f07241175225a2d6172248ac7d30cfd220e3b686990c0d21fe44189150bbe21fa441c5d30bb2220a34ec6370d391a5e34b87d8a447088c135469d84fe40fc34e87bea443139c24d50b5806601ac85a8796a43f1a6c22f521da2ea1c228ced19d08b919463148650a43709240d881e4a433090c9045217809602ba90acad315760c5c55452138c26186423c5211836a189a907c627036a0aaa906c7630ee61452905c085046a1afa904c1ab03c9481e079843ea40b08fc0bd86ba837706840dd52038c7219fa900c403087947fe01691d51fa20452628c5ad0b5231428fec5db237947ee2d185a70b3e312a8fccff10c9d47de15782dc8a9314c42a451f580a2442a8f9d1df01a2022c15551f18c523f5c15790aaa3df0abc12c8ffea3db180c8f5c6990f7547a63a98794a287450c1ab473da146126a009c73d0025479e01983c3012d479624b83aa827305cc07c8138a3c742d404a51e18eee1f128efc08d049603428eec24f03c5476e1f2919ea3b308040d281eea3af014401851d58a76474e3248626a3a315942f385e90161473e0be8101025947362078368a34f10248d351cb8b92472615b91c783d60a928e2c7690fba1d9c3c685c70c2619f2138c0eb015d09a613880bb04d1470e16182a4a3833f7c33e51bf8cde46cc15b82ee8eeb19bc3ba51bd8a5e151a8ddc44708bd46e62b7874d0ef946ce22391b2a36f14548dac7770fb946ce84d91b188be1d4c3ec51af8d1219e28d6c4d522a946ae15b909aa353092c16851a7860a0d928d2c54523471e043ca434ba33a118a1a1c343003a0d2a8d0c76d0d3218228cfc0ed015d46763ab87c4a3371a1c33c519989ce465e25b8514a2c317548b05195828e0aaa8c9c7510efe151430c845ca323131418d83ce894313cc25045cb8ba6172a8c7c76d0f1a173237ac76f0de946362719052a3170cec2b251898d160bba8c3c2b7054d4616269917ca3071b6c3e251818ede1cfa8bfc7730a2545f60a384aca2f714e4018517989ce12728bbc7570f7a40fa8bac75308bd45ce318903ea2e30c7c3908748a2df107c1e6c5dd079945b629c85370061456e261915aa2d71dbc3d55169882e144a8b3c44f0955454e25c9152a2cb09641075163835a07e28aec087010245728b0c087010a455a8afc7b70f29457620f83cca2b7020c04082b10322057a8acc7b7207d455e29885cca2ab1a2c33c51538892127a8a8c7430db1002602c87310e5a41d435d800903ad453e0448168a29b1344258514b85fa0e1c1b15149809602b280ac6af0e551e9e17d837906b2437c036412580ae11dc3d390150249451e06c83c5007602628a2c03706e60d648a1d0df00d517ce12384070be545062f583eea27f02f405d85f4a27b036c01d83c9013144ee13580cf087944e6237848ca26f14a433c51358306049a899c1870a091f061cf87c0a26303cc135512f880a1412896c02d01fe0dac2c1c5830b12189a895c4930a0d137626e8678a25303ec85b430986120c1c3135127848a0b94890512586060d12862c2252189448e174867880ef0e5403b512181e609ba88fc40f06d54476075826ea23700cc034511980660df41e4806b222f42d404b5047a08e0b6a83dc6c320f54456123826aa227136c33c511182ea04e2887c2c701a1443617b8356a2170c0c1a35109898a19c2883c183220b03ec0935103a122066a880c4bb1ffd43fe1e48096a1fb100c1b150fb844e19e20b3c0ed02ce0f8c05650cd8d6e433287cc6a500d943560219004a19f0bdc1ac50c587ca02ba845c1830255421e38d8670a107176c3bc507f85fa0e241a350778e8e1092836c5e71ff541a62ad83469f931a9403847d581da0f8405747d185fa0d1a3e7c6710f9b1c6c16e430386060c0431347cb80d241dc83f47c98f8a1ddc28947c78de2425483447c3825e41fa3e0c6670b851ee6040908a8f63016483647af81c24352362c23f0d891e9e1fe90868f3b05b486246ed82da1bb23cbc081219d01b602a806c80d30154034406f80aa01ba035c05500d5152631585488273020c09c41d580b2075204cc081013107c604281f08277020c09d413d810604f21acc05b06b102560408094875b021c1d6435780b60d5a1adc05b06b5076e02c81da83af01640eb41d980b20762092c0570249048602b81208247015c091411f80ae047a1d5c0870755025e040809688c318b423044638c5a118a22fc62d08bd1176316845c8f230abc7e4454b8c56152a2a2c62b0a89151e31585468f1f017c841478b8f721e2a3aec7b90eb91e063dc87808ef31f243d747418f921d0237bc7c90ded1b563e486d48e6f1ec43c746b78f821ada347c7c10d1d1c763e087368e371c7438d46fb8e3a1bea36ec71d0db91b3638e86cc8eef1de43bb47698ef21da23afc7790ebd1d5e3bc87568e8b1de43a246db8ef21b6a3c6c7a70f2d1e1e3d3878c8e871e9c3a147358f4e1cd23c1c7a70f051a563ea86948edf1f543c8474d8faa1e1a387c70f0e991c9e3878726856b1dbc15a46e58f3a1b92390c7c30e411b9e3e186e68ce31f4433847c58f9e19c23d7c7c70ce1)) (q (ReplayFast.packedGroup 6 0x440c83c48ed86da018c02f8023003e0054476846f068e0d1408a85e71ff614a42918ecb025e39c41bb8e789d973b2c1bb8ec491db018c02f92e506ee23b2972d2e51cce04bc75d52e58a4239a40978ebca5c7193c8e087b28d2b09d496341a982da02cc35f86e520ea05b40ed8279023a0a84169819e834f06a40d38694a5c30db495952df8a1238da96dc3711b3d4b4e29885d50a8d4b3e29a8560a59b007c00a8ffb02294b1e2e285c30a6a1592960c0c7016e17142f4826aa4d3032405b84411d751f2e09787ca8b2f14bc2a2400d847e00322c9c5970c42164a741c16d1d0541a672a812f1d5940d67ba8f6786e63daa772c023002a41a244acee5006a41e40d088948c2f187430b84789c6f0db43d3848e91db398c0978eb8912b1a8c37381bc912318c433e4503894e140a445c5eb01520fc2442c4cf0cf120567238d888f4f1f9495c88150f4e199c4178835110a065c427488580be38bc08e88468fe7018c02e8d8906ea363a3d3c7e51ece1fcc442811d0f4e121444a47a78fe61f94442811d206a04bc3d3841700c6017424483a50622224447692b9111523b622384610ea21dcc4524891a5722242452c4bf0a29221681a87e50fe604bc7b387a7082e018c02e88bf11da12141d288dd062212fc28a904108c51fce7b388150fca1e9c20b806300ba221471b87f3090a0e9445283112582190c223926908c138de06480c500be38da442c0c5102a1f94064805f110a38de2828e36a06b40d402f805d018a03242828d46a06b20543f29035023a22a447692cd25a540d606280c900ba40d42828d58a06b20543f28885a57222127b3c0c50f4e032428292ce918300dc0358899863e1c843514895a572221a40ac7e52572225433387a7206a226440a837706fa018c2378f66902b40d424288950cce221c45f811d0222230402f8815031e38ba44cd035090a225444c888725b622fa44cc8950cce1e9c963842111ee226496dc11d0cce017c02e8d3ea58f2244476805f00ba047469f5035908e210c223884f097e48c44174e9d8ea246ea723c37706fa3d9a483c6a10e520d5a471c5db24b9225634487a7082e018c02e8e7d1c8e12141d28311053e19a43178645259a4b1c74e88950ad63e2244ac89511c6241c47984bf088e047481a4e7d8c8e0a749364e479cfa391a967c06300ba4b3c7dc83811b554b3e1bb83751b7539f63d38063053e4b3496783771eed391e344806300c2017c44392db053e19a432292cd118e391c738856b1cf94b762f48678a5b7047445f52d99cee1f920e9d0790d42074c35b52b98c8e0a6c95c514585ee451296bc12f0fc94b56390831ca5a701740cb8d588f4f4b343d352d180ba3542966c0c9018a1412962c12f1d651e9e3d392c525994b3e02e8d8ca58b1e9c3f2805d019202dc33392c5088236d2962c29f00c64b140978ed11d8a0de441d52c580c6017c73e8e711c6e0de43f94e77909e065c41a47a78fca03140648505259e017c96887a7258a4b2444a926111e51e9e06280c90a0a4b3c968848500ba02dc031805f003e005433292d31a8e39f47388e79072e10fc73480371c6e03743d38e77022a0f547fd52d385364af274ec06100be01746b78e47025e3a72968c0c9018e018c03085690bee3cae7958fbb0ad63f1a967c667073e3e0a966d2b31f054b2e8e08770a5930324063806300c219142fa8596a58f018c7bb52c580c2017c3238294a5870b6c44fc71b0fbd2216448819711091fce46087f3032e227a960c8ed032e22a246fc0c7016e09ba452c7f911be065c452503588f640d422e52bf80c6017c02e8e571b1204bc7574805900a1fcc1a987fca57b1f94423811d105d4aee0e48276a573018402f8294a56f017c02e8e591b1604bc75852b58a6a1652959c0c9016e1102397c01b03c50016353872f06ee0d5c002806aa56308dc3d852af82fa049a87cc42521f21d2a835c04520d54ab61fa83c107560c74391873aa55710441b250ed817a43b21dac2ff07694aa60d981e2a54f0c3431352a58476076a951c7530e294a8621b852aa53f1db43c685c6a53b11bc1f8529b8f1a1d9a94cc127052d4a5e3da877f0a894a56319864ea527010403c529186324a3e2988544a51b1364295528b8ce60bc2944c5d309ce4a2430c86150f26171a944c4e70ba6471493f52878c32117a942c5db097e16ac18c9192a36712fc8d952838cee4a060b48047015d498e29a92628e871db43a183d0a34b176c29891a50b8d49fe25b84e7093149f629985c6a4f717ac054822ca4f30ca419c8030a3ef0ae48fb527785da49d612a8602a4e73dc46c883731ef549c66b38f0b06e63c323d1c7810f4549be322926d8d1219a2935c6290986491a934c74f24cf1d6c23d5265898e46ea931c5b50abd374e047808b09a612ba6e7d2631ba60f046e7526387860f147335261823a396a92fc0c3016a110292ed1e10a29496e8e087aaa4b309ac1794fd58c523f5292bcfdf0cfd187e30f92558eae1172929c4c5248d49463ab861ea49f137c1f6524d8ef2492e3da90a4a493022404692278bd2489a797c089011648f26f7cf2f041237ba923d1590e11491610281fd1be9490e06180bf011e022c28284aea48337941008edea47f14c42a3523d89b205a291dc70921571edc8b94fd5a1563f5291cc3a90b8d48de1d48498a46b) (ReplayFast.packedGroup 6 0x14a429386788fe74b84302c471069e0dfc1be8023000e0db40318f751f6a09d430246ed84fa1bb23f5c12f220601a23f0c01f002a11b408a84d90921181633392c688e311c41a7803706fa008c003800d06da032406380b700c6017c0298021206a395c3028179087a3dcc75783bf0bd60f941fe80dd03f237fc799823b0f7208041358f4088e30d3c1bf802300c6017c2388e7325ae3b1a238c00d06da199c2388475819202dc7e044718cee19cc271852b091d11ae1048098869f018c003802300be398c96b8eb8834f14d42af4023800e017c1b981a720d20ddc1b9800d000e017c01188031ccd008e1a785290046135c1bc8373000e11ac33c8373000e0de40d3812f1d7e199c011836d1f5511ae1b6805f1cd6199c7d58678869f069c1bb8373000e0db402f9269025e4acc73341a7800e0dcc1bb837906da003401181a708ee1ff20d3c3ff019202dc030805f1caa399c6928e451cd6199c3f0880b0882202485284d70a521eec3d98e330d3203740b888050ad21ff423a8471034e19e42e892b10c11008e1b6800706e60ddc06480b700be008c21e8e668047200c006400786da008c00a800708de0d1208cd2290f75001e003836d08de04620e9c1a103a9046608c86650919048e34d90a480270ae49014007800e0db423580c9016e11040099136800f11bc02e800d06da018402f8053069e0ffc3f58d8b1cb23c441bc817908ee3e147728ee7256e3ac401a80dd00d21a8439486c302461e74003800f03a60d6a3f5c00d069e0db423584e306ee1fcc3f5852b0cc212323f5cebd0fd619e21a7c063069e3dd23f5c66109210d3e02e80631b124afc1a78eae88d70db423586750fd5200e23b88468fff23dc2d788fa8027032405b80128fef1a7c85247eb804600547344351846e068410487b901320d44358909503ad06a647b88a904b221d2009c3df0879003671b836d00c601740118015001a004c29085270a5236346d58d59035236ec1b88ecb1b4106a602e86670352360496086788353017c02e8d4702da038c06480b7087a017408c8da10cf20efc02e80611ade08dc0318dab018e014c01086050bd60f946d981f91a7a0fec6bd803b04021ee208cc46f0231004e0068e3706da01740d487ff002636d46c68dbb06de199c89c8da0802738dc00681a90ffe0db428e852300260dbc02e8023002a1fdc3f58ecb1b0d1fde030805d004600547658d688233046496647eb8fd619e405b805d002a04646d186670b8a179c2f48559015e357c01c8d348fd7017c02e86790232368c6a08d5302da039433383f700ba014c3f58d77010a08ec35b86ad0b8a032405b805d004600542f385e90ab202bc1db8d5f1a6a367410283c301311fae063802103f217a42e2411988de3af2009ce370a46147433c81a9001a017471b8d8b0ffe36dc333836d1f5606a4006805d1c6e362c3ff8db7100611bc6cf805f1a8a01846b680c9016e008c00a87eb0926044413a80ad1ac234ec01e81a100260edc6d8401381020bdc02983fb078a1fdc46683ab0232004a44acdb1078a34ea413c147054d200e333836d09191ffe1b6805d004600541ba83711b3e36d423783451d7a148c96641a9801a38dc1b6806300ba008c00a8da91b56148c0d4837b1d96366a3fcc4b924691fae06480c50a0d06a6006805d00c636246d68667035223ec239c63125c506a602e800d00c6017c6a18d891aaa36b4333847306da123408e81a9113a1fac45c818d0222209a3f5c05d00c60a646c4447390161ff40d4c63525c5003671b92df06da018c030805f03520df41bf837308e6120c26a84670fd63c8c7378ec301ba04bc0b6880b0ffa18d432787b31fbe003434047eb80c6017c29085291ce23b14097880b0ffa18d432787b30eb611e422587ff095619e4302c0c9016e0f5421e447386e60df4188836d019202dc031805f08e6148429385291ce23b1409787f90cf20c6421e85e7100511ce031805f003e005481a8e6f022a3b0c13a815101ba04bc0b692e51de90d3e011801506da0d1c2a080dd00c601841bb83811ef23c347728894835338dc96f8d2f0a4614841b68063004600540d48ecb1c8e3daa0d4ce3725be34bc29085231d7614744768ef1090611bc3fe8679101618a431a87e101ba018c030805f00a617443f58fa31cce3c741bc8353069e11cc32787bb0f661a640d381a9046e181440447eb8ba218d4031837707023e9c32787b50f661dfc3ad92130a8a200c2ac87ea9de303741b6806300be007c00a811504ea054433c8ebd1de60ddc7318ef71de13bce06e805f1cce3bcc77bc16d25c91fae06380b7002a00842f385e90fee202405787eb03f210747098f39040a3bca75ec023002a0d1c2f383449d770db40318023002a3b2c73cceb906ee3aea697c36d00c6008c00a8d2f1cf23af4765c46f1cd30d1c73483449cf314a47654e698bce4b32697c8ed00c6017c00f801501ba34bc7d28f771ce211bc0b6811504ea05449728ef69a5f0374476836d00c2017c029837706f239e429385291df6120c23787fd0fc2202c7348d2f1eda3c7c1a9834f0c6a11cc32787b3034e06a411f82371f26449c7a74efb819202dc77d8fb11eda199c33c8fc1887a3eae2f385c49df7008c00a834721ee0d1273cc0dd00be007c00a8fab1cf23f04237816d1dca045477d815125cb))) (q (q (ReplayFast.packedGroup 6 0x41c4919c7a10c013eee2798fbaa45318e433e4fbb86a63eea909c4e709d6325a905c44924fd481622e847906de144a8fec44923c6454a8fdcfdf2135478e3b0845c99a713cc66951e189e649828bbd17708c5110e22190a48d3f1a7c81f51c586a615b22e7c5330b9d46e62d48472a34706b42b2517da13646d445251799fbe480a8aec5b70b21452e1998564a26f10d4896c33507e1449e2e591198f1a1f6c33f5103867e072c2b250ff8f6e429287cc1910d8943162ed8670a0f714c47e05035a346151a815c5d31a39401e2e585d322d53f063188ff29f571ed43274961831e25827d3d15f0b953dce3158f729f4b16ac77d4fa3832205727c9c39f071a164a7b9c5d50a62463a68dcd230bb6346a3f5c0dd0fd53d3e07090f88f8703743e148198b3a20623ffc59f0ffd3d0631c856c800b03840024f3985f24ab2799d24524813c9602c9204824b05e40924f1f882244b26acc5d51ab1352e31a8d4a9a7b105c69e446b807211aa0d4c37903513bee2ea92909def174c8e241bb806a06ea628c59f18a13bd606d90fe9de7111c91944a188961282778c4b722f13b9e2ee915c9dcb036c88c4ecb896e401a6d9c4d31b6535fe2678d7e91430fd445045038302140a360c1810d81222e26f888a8a9317542a44ec582024aba75ec5d324f93aee2ce91fc9d630ae48244e71897e46ea734c0ed21891e5e06a879682cf011c0b34e4587b6087c719cdb11c6602ba71bc3b9076e0c2c8be4e33803600740fc80cf076d36d630c849e9b67051c2574db1817602f40fc802f076d36ae207914a9b4f107c2894da1810e23d47e589029b030954178469b8d363f726bfc147119923160d581e2917b121c24188c5063622f26bdcfef041d35e60328311074935d612181e89ae306ac0f34d6fa2be40fa6b0c1a52549352625c8d489ab30c6c2a44c87990e35642ee85db190935666438d190bc23242643c5d30bae17546434d4d96ae177c65f4d4b888e11f26a4c4c7098a285a478c5ab11e1351e32483669a8b176c8fe85470a62322a68bc5ab0b4a16bc68b4d3d86ee0032697c6490a6a163a692cab90b462aca629c2ab042a407a47bcab111e316bc58348ed86360c6455348df8b3a16ac2d48c5291bb31348fd8c4680d338546d1803300d1235e0d681ce919b113c25648b98a7a00c2454c2fd21f9228617c83c1075522762bc92aa90eb06c4815406981aa478c03447c382e604bc83d87c290e300f41bd8543063d140e20585028be3060c16845ef8bde033c2f848198a5e46e48fe47b9834207540de86e98dce1ba208dc2f707ee0f2401d913d0f721ac408d872d06ad202603d8079017a00741b148038bc215123ffc6330a5e4a5c32747e18bc23fca399c4b908921172379c67d1fc240fa362d1e10a3513fe24984fe8d83129c0a746958a421412302c1ef0de6482a23ac4590c4d11c6171851b0eee1c621adc4830b890d3e15b87f680a705e423b81208047096415782e2801b00341be837f1f6900367d183811f4d001e1b680c9016e00342208023000e018c02e80531b12361c1b78d8a80a7001c0118053001a0db4333848e8327354c6ab836f1aa9014e031805d00a6366c6d4837b1b59014e0d48da306de36da006c023000e0034031805d00a6064c6aa805d1aa601741a783711ab6199c29486c506da19e42718474869f0dbc02e8d568327014c01192d080a711c40118007001a0db4031805d02e2064c6c48d8707fe0dbc17b8d8b0a4e0d3c02987e11a65014e35a80c9016e0174029808101ae00ec360823f047610f46c28d75077e025c0a982a31a990d3e02e80631b12017c69f847707fe0324063873306b615a42fb8d90832711c40118007001a0db4031805d0d8a064c6cd86051b5a018c02e8d9b0d2a34dc01d80d702e2138c3ff8529069d1ffe02e80631a6e366c2958da90ce61a2c1e4827507e2237c46b88a1046235fc12c88708d2b199c27187e10a5619cc34a47e18a521f82302c06300ba0db41bd8da90a52181469b87e1900619e2302c05d00c60dec6d4852902e20db406b803b069f19e406480c7016e018c02e8053004210f41df85eb07aa07e46d38d7907fa08ec3dc820104d635fa0c9c00700460034302848303260d3c23b87fe8327008c02f805d03261f846a44803819202dc1f2843c83271814241800d09c61b140c9836d08e918160118007001a017c02e860506e2200c6a04605804600341b6805f00ba181423b848d0cce3522302c36d000e008c302848c8d8b007c00a84d509b204520c9c00d000e008c33c85290d8a11dc0c946c580be01746a0826d86de35120d4c37525b5064e0038023001a11c433c85290d1619941ff88fb11ee18c481f85af0f761a6440490011152031c05b805d0ffa06340c988191116058c82b826d03521b146a5480991ee16bc46687f3883a177430044758ce619dc23a852a8fc3001c011800d08ee18141b6805d1b461f841b78db70a5219e42e888fb11ee046608c90a48c0b017400f80150cce1a1c2418da311ba045418c831509b223c487b88cc869f0db402f805d1a820dbc1b88d45069e3522238c023000e0db4031806100ba35ac6b38d6906de0dc46b68d71069f149c29486670c09008e1b6806300c2008c1a7837d06fe11c47868f231e4a199c95987e10a52181623a867888e311c430287f3100b) (ReplayFast.packedGroup 6 0xa92a0fcbf9055e2d72a0ec1110911506e3b287530e65316e655825916a125f662d8b93282e25f2a0ccba5193e2644a0bc44b09ca40baa0ac3152339504e43a941185020a92a07d1a901724a0a8d4c2ab23520a9aa06c2590c05502e19c8562a77b191c9b5802f2779436e86d87dea81329b412c8a9aa80f17bc7a251cb8f421e7c8388fdf0cfa1a0c30991caa80b1e843cf90711fbe172c8e4938ca8074e5c9419401817a14129ffc63d0cf91f2625f87c8a7fb102c1db51a385560a9c12591a2a7f70c54812529584b24e8a8f5d39f23d64a526b7cd6f0b914fe60d693bea7ef14d42b153f583d60aaa637c19705c5317e6378c5ea7e7090417853f184b20b8a348c6d10d21409e813903ea7df11247f353ed88923fa28d1d1a303f24fae00d802f0689317e62f84c1096e317262fcc5f097632923b0c76124414f8e9f1901f0ac14fa629a91d2a7634ec42eb85d9168548862249220968b4fa42eb85d916894fa663e85e516ed4f1e29c8537278d35366a685d30bb22d629f3c5df0ca14f9626f85e7003a029419f92e68dd71bac1604123824611829f1c53926d54f8625f84b919e14f7e1d783e6a7bb102c28253db888e46729ecccab216632828fec4b923f94aae95593cca77b00ac22c93bca7af12dc65653cda79a4f1a9eac08b004e4daa9e9d315058604fc9e8c127051d4f3e29985c8a48f18a492353cd818e07e29e5c24120dd4f26045808d05514f1e01893c582864daa9e1c539036d4f06691825917114b9e97383eea77f09040fc5101969231f46868b7719da304c12c9100a77b14e43134b4b87524a225a4cb490bae17642e98b4aa77714cc8e59202a7734ee467e85d916e14ee62e985df16dd4e169c285d90ba62e2a9dbd3b70bae17645a653b79712179464953b589d64ba444853b384b22fe2814c6310b4640a29d8cb6f0bca31d29d7c4eb17f14eb694c82b725874b0c33f4ff587523fd49c685c703d60adc30c82a9026e3fa29d5d01f0acd401e1d484bb200e1db43d581eb0f1a3f7c15282b727194ea62e985d916f14e9e3da87b320e23f7c2e5849511214e962798890a74747b485253a1856e4a629cfc5a30c014e760ef939b8b2a16449ccc41106c54e5e0c382a6a72b179c9525393a57e0ae4961539189e619f2976c44b25d94a6632382a5054e21d409f814325314e3e31d867ea71b171c309867ea7171be438b82daa7131de438982e2a70f03a41d253859a46177c5c45383897e12dc654538189d641529bfc3531e812d265a48c910bca2e1a9bec4c30982286a5a4c5dd0bbe2d229bdc75d0ec92df69bd85df0bb62df29bdcd190bc62e1a9bcc04701554dde26184b7147946ae7ef91aa9f47130c7d152df89ce4b7a9bac6490a7a189a9b9c0eb01554dc627984e719b14dbe9b78cf1097a292a9b7c4b7098629029b3c6250c464d9a902c2af24094db619e83f0a6d70aac153824b03f14da625b89d2a6cf077c2cc536589e633429b1c13705554d86853903ea6bf30542618a0ca47718a491d535d83ea08ba9adc3110a91413e36d904ea6b30b341525357a6ae287c2608a4aa6af13242618c80a6a74d4c26084c314314d5626489d4a6a731ec2648a42a6a3139c3b287d91de24d3e8299187826e461a9a6c2b91ffd4d2e93e9349a0e6480a9a3c6470c4d468e8d181f8a68b2e7c25b8ba0a687112c5a75341a04e42928fcc5d523f24a3a99fc5e30ef14ce625c9338a67b0c6499dd28f24ab49543c2409f89be027a99cc31b23f931c625c84c518e1468e29c91a2a66f12e425f8ceca66b0c6c8ce533388924672998c31b23254cbe31882af248d4cb615787c498df12e426284bf18dd4cae0f59156a60f4c1c3c2429da3860b0c323829d265321d4148532789d619f2992d15f0b8d1d363a687b2a13314bc3199098a2f7159c2b0833f22f548160cb86c48ebf1ddc3af87570c76111c2759204a647192414a53218622118a8bec4eb22f94676316919ca63f0adc7fb531d849a0a9298dd1c90cfd4c6608e87590d9a04c298bc04901614a9e18592a6968f17545a3531585860a9a642cc850bc617845a44c8596fa17946424b478bb2175c5a34fef888a117a108cfef04214c4e51484c918cd4c460c887cea61f0ae45d0530d85720b72985c25504594c2607680aca60f1d5c2315305861a14fa981c457029a12b2980c401076d4bfe18a8462a5fb13ac92e52fb860a10241db47cd8f9a1f7a97cc2a502fe053a97bc5310baa4a7e80785469c4714c42ea929e9c3f0c2c0829011077937e670f8df90bfe388a97ac40108814bce05e83bca5e306440c689b0a5df33344d68bbf09d64982976c4f309314bae31d84f31fed4ba68da8512a5cf0ef420083f092c3258450352e5819a0b42970c4f319a94b7e2758cc6a5b71e543c0928e86a303641a852d7a58e159a8c7c5d3231d4b4609b8168a59b429494a85af15de4a9455652c1886a0342857d0af207d455e2ea9156a57f18f415c867ea56f04fc0b452b3861a0ef2958c75108bd4abe3ab87849b6b36d4306860f0b9a4a6c24f4db58f56463c3828db4a55b0c3417f855ea55706d40d685609d7b18cc6b78ebca1ff168c91490ff0fb14a562d19294a54b0ccc93152978b46415a948c293020305f4080814ea4ff3f2c3b08e70a3d347a422f526986221172922c137054d069e2d981a6a483)) (q (ReplayFast.packedGroup 6 0x1f7c0f6894b032e22b43eb87dd0ec61ddc9108ecb169e10842428b36915b3ac434193a1162d1f7e875894d16ba065c3d4c63b2596145216fd0eb164e07b4594418b8c56116409b902903162e3425b8af3096e0abc12c87a90fbe265c28881970c7a2eac94c82b70d06227c16f47df8f5218ec4564511896e19f43ed87df0d321c6c30384210a220b7c15b82b925324d142428b8e915b096425b82af115a26ac9c18197090a3f3462148ad84b20abc8e5867d0c0e1f7c288871b27e11ea612c850b0c0e1ea438d88ac971b0abc3bc87ab0fae1c1435c89671d622e348598fe7176a185498f9298971b508c4d6496789ce13ac66646b9855e1eac38287790fae1c4c456896704b20abc3bc87d70e2631bc35c8996915b09641578c6f2769062e0c584b71531062e9d7862b03161de43d587d70e0a22b44b3cfe70c2a19f2456cbf90d7318ec33e418b83164ebc6008c0b12ce112c85987650ed21d743ee902f21364e845c6418ba75e062c0f6917502222faa0f6c63b216606563b487dd0cf9062e9d788ad17f230244af88af0c7614c433e87d70fba1dfc8388777259a171c28a8513040607b40c581950832152435c873911413f362d58fcca78f18ec31e8bae9f9b10847e65345897e4d12875c4e721d54ed627384eb132d4ebe27393ae9eaf09647ab53b1a2324b3222cc459241e4eae80f865f04ed1166814936b005e00ac0888458a59b14c42e4520fa41e4daa814d2cd20514ea62698147230a12c49cb93dca053051c155901f205209dc9cb829b2351403e807928ea59b051c966901f265b0a6c13b52cda59a051c80f866504ed4b36269867907b7134c0a391a9272e12bc1ed8168a58312fc25b8caaa1bb12fc25b8ca69f9b43743044b4584b23f345a282daa563047472752ab8b562aa2952c41707d14a1621085ab250a48ca951d37b08f549a621692c0a46b454c902d29b0b8d45d62248fe722ea1d928fec3a906361ccc8fe8755026e1e3499582aa990b0c6c9ed4b47968e32128dfcba3131e047464d51a3a6d60aac015802f08b248428bfc62b25ed440618d8733255e152a6d8c31b26751d8614f94288cc71d840a3901f04ee36c4836936b00424f1c33182a705ce1a32803d2a308c536c63b08111028e407c13b82ab054e134c6d890070d1a19e4a01902989a612bc7198168a00f0a9c155824b203e09dc14d91a305a216e405c928327c53fd62ec932c9fc73f8c81f4db189a6051c16382e70cf24a0c05e8db10a0a36ca65ec7570f7a45ca5a2c6990e2d25f625c844924d21592484c10302511f26066843e8ec324242f3941d254a1f243b08afb275225f2383c3a70e0d25f631891590f2a1f649dd8af892131f2457587c915f61d8431887c9168a45643b287950fb23fd456047c98f92179ca0e92a50ec204444848af109ce50ac65f90ff197924262f392a512fa2b3c9dc85e7097e242496687b50f6641c47ef93bb15dd25f62f392a50666137c273942b1a9a2b6494483a707ce105c8148ad48f931d8408887c915e250ac56b47c98222317c3b087c912124eac9da8adc921332ac318903f0f6a1d448dd8ccc8f9304443b0942b281d1d86a0e811112fa1d84687890919da32c42dc862d136a4f1c3e4829d053e2f1413b839919aa407c279811d239e396a3e4cb7718260abc88082b705720a948038bc48ec325f4a0e8761066641b49f285e728422c423b0c97d0ec233fc27381111982324c9c18d23083e4ac48bf476182224e0c3b08ca916de4ec463a862d135633f420f920518121a2414f8ccb09d646fc3e44761a83a044456b9383089248d414f8277203e04dc3b0845e92fb25f4575897d283a4aac199906d27ca179c57a94218d125082955c97d25562bd2441c259055e220a955c11118be2b3c9558689053e0bbc15b91b315b94aae57992ab2757107c55f52ab8c5a29ac9d88ff90c0e1e848e5877909d6507a7fcc259153125f6a0e897d1ff24f9457f85e720da0ccc2dc86892756157c045853725553fe64be8aff02222b44224941d0b72044462f8ff90d120a7c334862f05de117ca13c2b724ae1d3a7fccafd1ff22b02803c8750c8e0a6c1484ff98c5a2d148038a6d055e2a6a4becff912fa41b434493298222122a4bec11112fa509c4be8ff9285e139c25b928907524ac43eb93ff0cfa1a0c5ce862f056e470c14c9328a85f32541d4920b0eca1d4c3fc497d9ff2507408885b9053a1a2414f866904ee18bc80f813705de0adc25b84e70d021f5c3ec876325621d7477883a912f93fe6a0e8ff9066641b49f285e70d1a50862dc93ab0abe159c0458143027e14dca104ff9822250bc7fc942798ce0ea49448cc29ff350bc2738ff90c5a50bc9db84e7096e4a241d494269ff311243168c2317163fe464a542fa83a044491a940f95762d2c56c53bd88160ee291ac5b9096e4ef409b92210eca1d4c91a53bda7c64ef4a07542d88020ee29e3c5e727c6050c08693d5278e157c2b0832d1ff950ae27384bf0c6245643b287d9269e4882a14d01f04ed4ac622492b0a84f2d345f482af24ba065c4c553cd9fbe4eea3d2c2590f49468e80f91a304ee0a6ca0752ab8bce4aac15282ab02fe050ca10827722f60a6c01093cca8430714a108ffca84b13cc382849aa847065c92e48a5832e22927fcc2af1ff1508695c93cda7aa00c49e680c705a2) (q (ReplayFast.packedGroup 6 0x2ef65de862f0c8a310c5a78c45a3c23272621c4f316da19f409b87d720520aaa5dec493007a468c09b8b6d169e07fc2d5848718612db631d84f308961cf639e867c842700f40ca8213164e2eac3178645090e2db46218ccb195233f467c83190b560d4c29791930f1215b25b6cacf16da333467d8c45088e48fa5b6cbbd16ba2db459c84470b3a4cf25ded1e115dd2eae01e91a3027e2e7e343829f05de0bcc162913104d6438c9464b27828e0a9c16282c724cd084e01e8195173e2c9c94c82b7059a0b3c9338a9904262d7431d84471755084e1578213199a111c8ce8319090e31125b7c2b90fa6480a593c03d09b2466c1ed81950c562a645938b6f177a33f415c91ee964f00f426c919b07b62e7c5418a990c562c9c30a8447283e0ae448a4b27807a49d45b88b27090e2ce293ac2af233a0c6401e848715592e7e01e84d9233618ac5cf9299059a0b3c5679267a7aa00f40a3936b2062008406883af09f236ca5cfc3db16a22fb45cf82af0fa64afa930d261097212ec6335261995a131463c5257863230ba922ce550cce39aa91fc3190b424cea910ccc11842324c1579334990b333c6428c78a41b11249a151e98892112c65151e18b3a07fa8dbc437085e03428bac4f322e946c694d8fe891730ae45c645498a7622e223cc5d50fae1f643bf875d247e11e42a4517588961f149758769056e491424d50dba6ea00c25afc4f316bd42ae25c8449214313cc81a4f578c62051c26982a705560adc0f58f56a10f18ec08e8eb120a7428423d50358f6a1ecc3b18fdf269e126a814c1eb20e24b3234fc6310d3d3fc611c80e720cd3f9e25f8ace9f9b426c85587d89eaf40fc3da87b320e23f7c8ab9053074e138c2574f39a4ce1eca23cc37108f1388e08e8e2e807b044401e4c0d98060abc5b34b73981a0abc5b94cc58c62051c15382b7207e1ed43d987511fbe117c662905296fb2df47114d5986364c1c6ac403d807a122a765c5e30baa2e22726c4eb199d388e8e1829910ea4f4a662c4e3088a4612637d0b1084930062d481fe8d5b1c743564459855607ac22c4bfba43e42920ffc5e30c5607fc3bc87ab25ee1e843b78603040707f496641ff83fe1e843bf9071247e080c9664befa5b64b32302c2350c092f1e2cf8af89777193c7f8923e9767487c32746638c86198a5d6c2a104ed198e08e866296ff4abc6ac4663a546126a0c5d2570f3d00f60c5803d0cc62bda0c5c18b007a2bea5a9c5d50c560b7c7114b278baa1b162d5933c8317062c36286890cc61d840b288ad8bda19e20c5c4df115a1b141cc829d0d1200f414f8761164e09dc09b81b902220bcc1778255056e2dfc337818b097232645d091e11319062e5b48b53031633ba5bfcb7f171a2eb464c863d08922eae8d8867e971b18ec22584f30e7a1a025bfccc516a625346524b7d80564f12109c62b23dd062e29885d50fae1f6c3bf86f720e21a642a482130b8e062c3034b53a71e3312362c111115a00f45be86c516fe2e3409b8b6916a62c6c5af92bf089212e4279873c8d8b198c323929905360b3c8d18277028601343624b8d807a22b45be8b2716fe04fc5c682a503d62eac5d98bbb09724c3a5ddc2b917712ece5d98cc517722694677811d04b209a47264bb389723264279888297570abc2ea862b0eda1e349664b8d87320adc1688253048a2e345d584b9193232cc2798f56975733145dc89a519de3fe408e8e50971b0abc2ea862b0f563f7c8f78bc719de335c2798eb096ff22b49d591a296fb30145fd8bef097218ec27989a78cfa253674e87d6915b051c3b0902891071754441403d934e00f414e86890cc60a7c3b093d5164e09dc0a3813f02c606e4088816507320bcc177867904aa091415b85d1129a22b466591b31951269e01e829d0d12198c14f8761164e04dc0a3811107320bbc15b89a725be4f1c34087d70ec64fbc8598c9a934f2eec4d38cc725be49825b5d1b70d012c9e8e7812900564daa4a6c03d053a1a24331829f0ec209dc09b81b902ca04440b1867905de0adc593894d0bd92c9e2738b270fae1f643b1875d27de5062593d09b20922eca4a6c68905e6095417782b709ce253459387d70ec64fbc9ec4b27a13641245da494d89ce4a241d386832396181c3eb84170efe4d6c1f448eb8b3649d2456c5ed25de14c4475868323961f5c303877f20e2105c45648eb8a6213ac90988eb17564a1431e8c390cfe49a43eb877f20e222b62a485c706220e9c1f44883a59a41cc34142d7a1360b5c28a47df855e421c8fb46fb809a439a362c12721ce0a5235cc41f0d8900f63318195007914463d087d70c060b5434141ff8a62180c0ff8207206a4b3222cd1e925990b7e1d38259055e18ac33886fb042602443b687830a920c44952888283db0abc637419596fa174c2ec85d516fd00f622c81372052198c01e92df032a306c67b8cdd0c7642cc3b487dd1d621a049d08bcc832b00f4331902908b204dc96f81ed05be12dc3ef86b90c16183c0ca8fe685bf4b7c5b589a7198e0abc12c81970c76436c33e41eda5be2ff40f68c068317024418883a7254900f622c81372052062c87582df007a2d945b88955216612dc0cb920c807b43ac3ef866f097e12dc4a68b5d16de065c31d85310a2219f43eb87dd0efe41c43bb85c70a3210842ff928f0a8e00f479c47dfa1d6) (ReplayFast.packedGroup 6 0x115c2564b738bba46825aec62924a52d4e162910e96a313648aa4b4f8c6247e259cce671a820ddc7314b378c86112c1d484bb09e61b149bd8498965307ac5944b35828e12c2594c3a70b992c9e05d80b905a12c6617e8366935f14c42e342038222080a331c5a11a41083e2d685a9156d080e101803d0cc61a2c10784d90cf217b459387ad8c622b5c3298af08d8b13cc36244cb8892111c6664495888e2b72101c9af0cc62df401e868b041e12541018b190972132c3d68b1c9633175458c8b70840712545be803d0d16080c59484b918022a32594c5d5177e2c662d489c3a0ae4e8c15b8d808407125410184cb8c6e194a101c6370baa2bcc2d4864f17764e8c10187b4892b2df42ea803d0d1612545ac8b150b523f5c3dd86992372138c3008417251912565be85d513862b3c24a84cb174d125656789c31fae1ed48388ad90a6217548dc84950b8d270e6008ad8935f3d5c10749958972131463a497789762aea39ec6490b21198e0ca820f0cc61cf23a4ccab0976319239ec73d0e9212e457984b915e216a482b90a5056e1ed481482a48e9325dc3a48a7512ee18ac99747498b5218ac3a447ad8f5a2c624bbcaa30b5225dc60490a5089240d42798bfe92ef300459487ad8c6211243d648ad89c6111c81647ad8b522eca3b0c449088e2fe239ecad70a621cf43b08b5116b216a48dc90a5092a4c923b0c76115b216a494a476197da2fd4265c4cb0b5218c48528bbb0c0607f49d3473d8c561cf45ac8b250b521d26926905705aa4e8a39ec62b265e30045fa46c5889640b2331c20f0c3e198c7ab8cc5098a2b1a331cf5715ad187e0a3901f04ee0a9c155824b0c9a499c16782a08c2f0c6c92b44598efe48ca109c63d0572185a107c03d041e2d1c10984590a231a2c26c88ac88b3187c22c92610cc647a4315851123fa48845c44511969a31b45f482af0a21198e5b98c8488b3187c22c8b8919ca324c22384c5244111660a386632352187c15581eb054e0adc80f8277050a483c22284592762131431d8c6c8cc700f426c80cd09f638dc6d9461f8c56328c5ad8bf7055e187c93091751959187e6608ca30c76051c15382ab056e07ac9d84213807a13642f6919a841f084c1074479827e4e5a107c20f164e187c6608ce519fe13cc5be89c308f22f4a30fc20f007a1a2c765866323d2187c6738ca309721b146208433251a138c25c8ecb16fa116414e81370e79187e279863b1d962df430f84b91885187e4ca8ba9023a187a331cb27195a333c223803d0d162df44d78bc1023a187c271928d0866123230fc63b20a619f223cc4b9088e48c2107cecb0c5611e46608b8919ca30841578511041e33fa288c4b922e9083e9e08b89055e3b2c01e84d9028e0a9c15582b703d605a4048938b041d11e6765862b007a136456d847915ea12e48f4851118462e2c5ec8ce68a2312e4288863b188514465b38c03181a144230bc259258514465a9919d0a8607fa23cc147203e0a9c155824b24ce0b3c5d6429d8c7618f45db421384262c9c3b0813f05390b7e14f82ee853b2e7c01e42138426065414e84b915ae12e401e8ad90a6212e431582df0b56132c301860108f248345a7863b09e619f43eb87d90efe1eb43ae928f06de185a23cc47904b22faa265d1cb092a501223cc5ab0c7613cc225867d23961f5c23c8603040741c410142df8972121c5eb8c31166a13cc12c91cb2556180a14ec03d09b2466c14e8213032a2bc401e84d923360a7416f8af3007a121c26583191f4a16ac5f7877d0efe07ac7ef87a1054a180c15b867f0c764ecc5ae44cb8cde2f6c61c8b390c7609649c993ad171d0f6e33782b90f9a4afa189c7390e910b7e1df850902a2132c64b8bed19561c7462d8487186616ac30187a1239650143bf84f5251e0c4c1d5429d828e0f6c153827b859a0b3c9334213807a0654343821305be0a742438761026e09ec28884490c3e0c6422e87550e9e1e0c382849b09c613cc9468ce316c6105c2d5854b089211743aa86992666081c304461f987a2e4433189768a23327c5d28b8d132109ee01e821305be121c298829d032a18ac2888449175618bc3228b37177a0c6499d845d0c3e16843a78ce1179e3f7c3ad84f308f609ec8244bbd988630fa59bc4490d8a310c59b91e118752eae2498baa8cc713cc33145118a2218bc3228c43169e31146504511853a124c8d181370a2232845d38993171b13cc22586628a232db45a78c310b5607fa16fc213032a0b7c315803d177a2e34317848717ba2e1c5978b3d16c616ac18c84f322ea464c2884bdd889218ac5ee8c1d063204dc22e9427054d2e363158bbd0892124c8d1813717be307459e8b8d16c53076224862b17ba0c64999845d055e1d3ca128bfe97bb2f745ec8c3c97bf121c01e4bbd97e62d5c5ec8c9e971b13cc18c91e309350b7e01e819504262ef416f8b8d0c5e19142438bdf18862d925efc4490c562f7c18c933326760abc2d08c1c971b00f40ca821305be2ef424991a3026e121c64e8b6516622e3415b82b925322c7264ec62b17be0c6499982af15452f7e5ef8c3f17b30abc8ba42df977a112401e86c505be18bc3228c4317b2121c59b4bd9a3c2121c61d42df977a11243628531092600f426c91a3026e121c91a8b6d17b22cdc15782df03fe150c9994bbd8c562ef47e991751941))))) (q (q (q (ReplayFast.packedGroup 6 0x49861e0926088e30ac426184709ea7052c153435785623d4a007c00f06ad50be155817f05495096a139424a85312fc26189cea84f509c0cb818f1391509e54d818d13a9509649d892f0322245aa11c0f100f5279615782b113c950861bb836f1b45506e077807a96bb18d45ae46b989821ae2a0cc41f0a351f162f3941882bb1f1436d815ca833136c19d8e66a40b0ea42eb92050931503e33a8ecaa80b18b492d54038bd63fea8f7c5df23dd4f8e755812f1ca500362cd8379001943e632380c1016a0224046829b04de4f8c334449b8896126a6d7c56b1b5d3d4e26190f89e0f3c1c2b58f52a7f7054c0cd53f188de0d1a9f1c673045945ee2f3917aa7b7179c2af53d98bae13243bc51b9a37238ba9b6c0a10bd608bc11881f501e64db401851a587e20fb418883a723494f569e393d383ea0a929e3c031029a0a9a9e2c32b076245029e0c3af09f212aa9dac22f01d602b29bbd377148e12f467653b38ba6491a9d7c2b309861de29d6d07d05e54eae1d389aea74f07cc15253a1828e4c52814d02905e14e5e1eb80ed080210f286fd0df00dd1c7e394871ea71f0f848a4400581c20012807c5d5201d076611f827d0dd607629c5c649052d423e33f908f25a54ab695683b6a6f73c5472e827d1ec5468612a91a089470c2c25183bca6c32eac018535b85220a540c18c31024d4d3e0dc8276a68b464c7d5534383ea0aaa99fc04701614cf615782daa66b17a40e492cea66717a42b0532f83024e5a8e2c5a523893bf602a8efca64b037c07180e71aad3bf602b805b1a853be677c83f71df902ce02a80df046a02ca829c63b20a61a0284dc4470c76426c2759052a63f01248cf5037843209a2812d025088e40da91bc44b246d4c3e2099096a61b179c2b352f79eba15ac78452ef8c460a4244cc03705f20f1444c80d500d91f4e2e992ef0f1a171c9c6860d0fa54bbe3ed876d0c1619fa96dc40306d14b3630e847ca59718b42638778a58b167c5838b130b3a2c322cfc59f160a168c580459f8b3e16a458552af84ea0bca37fc6e50dfd0a260f481e5051206ca090c0f902414aae07c813a876b102c25383b48fd705b43f552a58926053a951c68b05e138a60b78e28a53f0bec1fd8358a53700cc0354b3b8bbe176c59d52998172033421e528f874e12aa942d0d705493c660c2812a9bb302140418dd88d6b1c9c35a4a038bd2157a4aec95d0ad63bac2a18f8e924f291449381971411257676b85431e3109260d8824903c5231607d90a902591ec6462804301764012005c409060a0daa004c00906b2002c00887b0923f25740cb8191123d25764ae818f140549de17f93fca4eb13bc33e5263898e491a8cbc4e5232d49861fa8426a4bb130c92e4bfb888e2fea92bc5a90bb6494e31586510c264a7a926c625095a12c418693fca4830ac4986523f91224ffc5e45235a37a48343bf9233856e1e8493b5143a0ae450c9d152318cfe450e15b9142a443136c1f84ff187f205ec7f841d1856e0744148521382f60af48ff520da406423c75d520b853209da8ffc0e707f2419a8d0c5310f061e348d08546a3fb49042e3514fa29e45ca8f1c5dd158d47862e985d715913a960f9803c9d47058c0a74e2d9d4a3a8c23b8e2c919b133c46651cb81be01b28dcc6671c711a5e31d86972135424626087789b1b396c9628d8c9b4f13046d3419981ba0664848806a9f5b0dcc7d648bf800e22fa3fec4eb0ff922fe27588bea36b13ac44651a3897e4d828d0d103037207ac115518b88ce189a8bac4c52049453e3da875120492ea629a806300c22ea28a1c25505d9443e19b92629f470ac47d148198c7220625cfc0a9173d26be2ea89ae966b134c59a51038baa4b32871c68b25193b9e2f591029a4b1754947446b8bce462a06cc0d908d5238e2608ee6828b134c0a2479d8bd23492363c02f23fd046e02b811a86a3016c1a843eb8c56238a1f4c3eb0cee0fa2002c37d006e01aa000c12f000a0ddc363879d001e00048a150498c564cfa81ac513236a1a02814c26504c60342811c4bb0e113f8e027902302293f4e31a864e9eaf13149fd4d23809e0d12649cf571a4617746494f578ba6175c64a4ef589ce4122765c08b229d399e044808f07dd398e14286269c9b14dc197855e9c6f159c2b085370689360631082929a8319242ca4d258a72070c2b04cf1a6e239346784d218062050c1534cfba836482a67cc33b07e13316045808d055532966528cb50982319a652c4bf098a320262dc08f18b53276311939a9713402c2c94145828a2e22022c04500f1326679f8dfb04123b8a133c0cb04cd325e3578c8580763bd262dc2ff0061311614a91350521310e12781e4987f4f742584c3d8c52493261dc3b107cd2e3e2698457028a2e3c9fe84b0971f134c5c784ad076e05148084c39828212b2619c1071ff930c614a81038206189a610c3750702362260ec5610a6e14e43eac1070061012e02587d4981b00d43dc4c03800e20ea5fbc6311fc51bce31886f297df185422e4bd9a4262f625efceb51b1e39747b18f430dda3c525eec1c904612f6e054924e97b332642798ca497af4ed44d284f313312f0627584e715b92ef63258626977713648cd4bab81fe189a14ec63105392ea62d986450b292e7e26f91409723349455b4b8f89a612aa5b9c41d16e52e3604e81689713) (ReplayFast.packedGroup 6 0x5d40b9816d02ee3a120bace2502d605d47184e259c52389263fc521087529265248a1d098631faa59c5b51a5d52c69d89015a02a44f2a57c0b9019a11021e3c3c70782171a7f0cfd71fc24afa0bcc17102f238e29b0c05d00824d82508c4c9098a2842989d313098e131450f54ad889e115c08a5183864a30ea86fc37321bd443604282350d75437e886803721bd3e8e7d184c323050576158815c8f9b1f349014b81815217ac9734b4d969a32242f28b80969b178c2f08b4ca957178453254a98bba1eaaa53d4750b314eae83893aaa94b18e42738680a01f18ac80754a38bb6523a304c41f0c11524e2da92cea0ff32fc2eb8c648f8710841ab46ff82a61f0a028c0510ab641fa12ec0e304ba1bfc0cf511b81aa446a988c4c32621292626084c914913b3e1378228983f3b3c2ff8ea897a3318c2e98c64979b2f342ea8bd09837306c2ea8c1ea7f705ac9fd540d8bbe5032a19c5e1292523762d288dca3b308dc8ec4695830e1a52a10c63b264d4f2e1ba9420a783174c2e45237897648da059c08501652e3e0158b8e993b189464e42038a82080a1d6c3c107594ec61fb9432a07b17ac81e4217842e4f2a825c21b20954e3e26693c0a537035494d538d881a431a454c4d71151459e26791669bb302046ec40ed81da4e3a363c0290d8d046e1b7811aa67717549d84b45855e2d126d8c5d51b614a862ea933aa2df18a433851378ba64e325c7c019171d327622a8c9c8d8b18ec36251018bc244026acc4c51ab130ee2688c3a9c3f13048b748a98d164a82254c4a91c3d026e04d913687db402c45483eca09b013482653fb81ae4fea090c173024141be110906e849b09348b14815902a3dd2a50c62128c9527e26b85e708664d1619983e6a0d3093c0f4451389820c6c9a244438886415224cc5130932105c1d3906888e30644238541989825062a4ed4030079227e275889ea67b047499e50a7a14e3f7274ec4c3291d03d631a84bf207e3a743da409d813a03d2a4dc5b724dd1d7e25f875e913f064444f545b8bba516a128c535256a09442c7549983be06da90ec62d2439525e3bf852d0a893ce679c864ea3db47b43275495a0161c32a49c4c5266137ce3168df2a9230acc2ef8708a91f0ac4384469b898e1a6c8dd45a18a5e16842b6489f9d62227c920548d898a453aa45c09302bd4f8e2e993a29b0b4f8c6c254899d6e397c0978d90a90f13442f383b1065a0fbaa42c40708814fc69e8812c986b18ac3168c349c7717949d744598bb61164692418b831618026e3c04f27e1371671d8dc51b8d511625d9444a907051c9b541b385260a5412781b2a9033a6c721812f1acd51fe12482a50556093c0bf82d09c4743d47115179a2f21df28d8c3a92362171aa3ec3f7084d1ad601d831d0d6a025a82dd05b0d053fde2628ff6a8f70e7c21d5479828e141a000c3f7000151de0b6819a85bf1a2416f4d9f86664c321a5c62d069536766cf83c31b3939266e78e6491db23b490a8ac29c7702446e28e3b041239226afc033007200ec6af547586120d8aa39c01b00560452a38c02b005e4fac8bd8346a42b48544768315156151be08681070a9151b6027910a91db23b490a51e5890e4a4a888c3f109a20ef41f446918106068c3489110920f0ff48f2406d80da0fdc48350dba3aa436aa35d16d039250faa34c0fd029d4c260239308a8cf011c056546586120d9aa31c45708aa3ff268bcd170b3a16945584d17956616ac58048dd8b422c12331c8dd1a2e198c2d685a71a29198e68b86631a3930e627d8c388cc7150468b8662a8c300ac00c81cea8bf010c03c545da2da158aa2dc41f0c010c3618683baa8b32bc42988aeca8af0c6c401540b8a6a16d4a0554558cea0fc2a29c04d2415505630a8df2a67b429409886cb0f7937de2ee94149be7131c90e4de784b24cf25c5cb8b16f6107c5a64205840a37dc6f381fd1be5514633982eca89f10cc8004cc9999213ac675544d92ce33baa25c6230525512606581e4a88f17ac21e544587523bdc24e47a38bb6167429786010f461512a1bc061286d510e2079132a883192487a42118566179404984c904214f3e2e993cea87f17a42b2543d83f600f2850c44b214150ee56f862327522baca1cc4f30de54f8618883a7173d1a7608e869ca7bb111c9ebc31b098a11729e2d32f27b94d7666293c50bd6044c0188f3183824d72770c5eb007932d69f093d719693b7607680aa97b717ac5ed4ea38c420a42156c28f1d8a0ab2628c3f902f61ada46fc0fd1d4501de0208076840b237c79882051dc1237e10482011db9237646e8c5111be316290bc3d9242d50de0d584a2a3970bf41b141d5887a075422085eb22a906ce0d981e4a19f0fdc1b790ce87130bf41c441d5887a135c22040718d4e01c2001d1cb000607522c6c5870b1a189a280c1710a014d9e9b39374a86b1c3c212543386de44328ebc0df20f101b61bb806c875b0fd417c83ac8a030fe4280416f82de08e435b4695880e1a52251c30323ad01b6070806c8853039c2ff84288717102c251407d871601f22bbc221009515c62bb8570913b16d42f492c687130e2444e4e3d84ee372602681149b8b371410281fd1b9137166e282011c7930e62698c38a863112c902506989be0f9a76cd0691b0d08f611e8ed904723b6a11ec235047a3b7a85ac0d52169)) (q (ReplayFast.packedGroup 6 0x1c8ca918503ea39423d3c5e720011cf6140824882071f1c8ec40c988ee52c2063c007021a1f52062c1df0e7900860818126802b367469a4007800e031413b4007800e008414f8015108d007e2ce9234802b00540108483090a031a00ac015003e213c01084eb0f4d007e2438020802b001c0108689003e0054064811509b220ea3f2c3731e39032601080c78f4e22fc42740c580420a7c003405f8a66471202ec2f70639008643687e50042213c02e882f1fae1ed43de87510d96211c95e8e710262210c0c7811110190176010884f0fca001c06480c500be017414c8505108e13ac6c64021980638c4003886d0042007c00a845b022a031c1728299105e18dc32988271095031e003801f002a116c08a84d90d1620ec13b40b7888e4872031d44704d50086031886d0042105c00380b7053220bc7eb87bd0eee213c41584c3018d20ae42787e50a36063c063d329101902de031884f000e02dc42388fb05d646ac3b840b78916018e43680211806211c7ee87b50ea210cc41f84810ffa210a010c06300ba300c4368e2b00420e9424083111086211c2238fdd0f6a1d4423040219c5621b4601836d111a21544658e35107e0084266884b10ca217c1d48ebc804338d4003868b018e02dc02f8015004219e496e8559105602bc0fc920b257a371271ac00711e7179c7f5488d980621b4715859b000e1a2c00a80210a8221942ed88f309ae19e442f85eb0a6220ac0e7920b111a07f47f948f38b36001c41f8e3511e60a6444691f910bd3eb61788e7789c60d3a71ac31b1c6312044214e2b9c5611bc2454e2b9806017403183a50b3621b424588471fa61ef43bb88fa9753063c99e48fb8fca213c0889381101923ce00388e98d160bca46dc5d72471216e08e8dce9077001c06380b70cf2488c1794835856e209a2fbc2e70cf101862f39344800f211c60185f70902210c0038061180617dc41d87b50ea220d406380c5088e1fe48dd8461098a0c44425883f0866222c933483ba07e3f7431988f28bef0184326932910690186003885b10da300c243848525b217dc031806100be122c14d92bd1c5638d42b591b8906b007c00a81151806120442784850fca211c73b886d101a130c27590a6800f001c41d885f106a23a45d48854906b17dc41a88db0fae23a414d92bf105d23a6718886c91b717543158063000e38c47d6805d0ea241c488181eb1f6a213c243848111f623a422393dd11b610cc1d2831108c13ed67188fb50ef212fc436848510853ed62848e31106a0ac4423886d101a1e9c15584e5028e212a718c5f70c9a38c45fb4519832e14627d6c86d0b6e20ea465c85b0b6a20ea443c0a90bd608c2405c5e917751fbe15c917c8a27178428945f7910e17dc4058887106a018402f8bf7056e0a3c15c87ee918f05c40cd48c3856e2fda443c05f00ba032406385f529111ff626291ba8bef4ae4601882f106a1ff42db80c7018a0b4406485f705723d923fec835018e0314030805f00ba0b444438487109e1e9c8da87fd032e52046c2827d1c5d221e06380c505a220d400388cb00c6018444388c305722ea44638fac91973ed400388ca918f4bdc4634fb5a592001c44388c70b3a3eb6030805f26f53d162e986009c630adc030805f27160a826dbc52f0b3a1512446c6350c6e22326d6cd3d1b6e3eb47da4d3d9a7a4f2c6d64ddd86664f6a1e3c3c70c0128de5d58469209928b629c81ab0ac123de1e1879691e328dc2798a2c841f23c410788f7160923c658988f115710d161a383450bce4b3a3d8c07328bd1c7e1e4803b06de0bdc867871f063d161e80a90ce824b02040438ddc80e701cc08b81ab073a0e8c02190050176482413a87b10c9204941ca907d052638c4873803f26aa07ec05e836d212e15a42c7853b076e3e047bd929f0e561abc7b88f45228e3822092c043073a1ec480280bb24120e8c13a83950c9201cc08b82930ad202f405a8279215200fc1d0805d0b0e42c484b858f0a76152407b812522220eda092c5051f0204947c550b1a12e3dea2c3c04303561ec480280bb24120e8c71890e7043a161c1554e31816a0e8c89f8e309d070ea499c409987ea0f0c21290b1013139ee12c89c49ceb138c3794e618b522a8a727c64d091538e671c8e6105b2393a5f6c44b17d939963138e5188ae115401840739d0601ca724c30b23a901ce13a80729b9f373c7248e751ba1161e02190050176482405a805d0b0e03f42a44587808640143d880bb2412192405e80b503564d841af85f50b1d01ce0219005017601cc2c38e510f62010c80280bb24121924732853b2036163a73ac3c91ce939963d88043200a02ec9048649016a06ac9b085751d0139463d88043200a02ec904864901e202f405a803f073a01742cd85870b1e39ec29d85491cca041c7284e65877e373c1db8e65079237422c3c7b10086401405d92090c9202d40d5858706be4d82728c59b0f62010c80280bb2412192407880bd007e41f41ce94b30b1e439c149853b1cf652d472885eb222152d616187b09ca338bc72885ff154626240c68a1ca6ab17aca2751ed85720ac43e74e85962629dc12c8aa49d0703ec85481269c631924697853506124d820fec64f0f6a41c48f681fd0b9138a626093549c4f34142758cdc83e3069411d81f09c4b38940b581731c5538967418e2682eb) (ReplayFast.packedGroup 6 0xcdc9b2827504be393c24885a7066e4d940e4810b03ca230c1565163a2c62a8a0f2c25f1c9e12442d3833726ca07140e6810b271e04440e4859b036602c42f7921903ca310ca28938b074a002ca3894271c02307c5645365998a166c2b18ea38a6e4d920d9d3db0c4218940d980fb024e032c0c18ea2a8e324fc2d18942a2c7168c54f42ad855a4f440659162a8df2c3c2d18b0884870794121822aa8d7090c8985463a8c6168c57c84bf15a9518e57e84bf15b13f3e7e78a74970b347c2ec8b84a71702ec067843e8b4f169c3268b908b4f16bc2d38b0a8923097c2cd86490a6a518c72783370ac651ac12f849128c6393c2cd8535066e19241d28361271600842c8538ba8c6097c72783370b3614d42b18cc503be073473040218c9242f484b8021271551ae02190050f6244fc2c8407380e6158a128cdab04a1518e326848ea8bb380455343418a6a1924662859b27ee0d04197939d1cc150c629a83411cc150060f085f48923166c12f94010c9a12449ca843f227e0e3469754018806101c6975207a40e0bca248c5350b3610ec9ed833b09214f5689f9484a797166c7268cc50abe1894310904c9c6f159c0278e36a78f166c99a538f998a166c78e8fe50abd436686c84bf09822aea86cd0d915a13a8e29c81e51d4526ce493818d032226ca9bdd20b021636729b6ccc50b36159c1968faaa6cb14e4433428984860a22819d0331755320e6418d12a4bb063c159925ca6c30adc8c650918bc242429aec4bb0a6250c29a7c02f003a073a9a2c4c918c139d673a90e2a6734d9467452e1898a32ba41dc83b0d3d4b6614c920b0df60a42964c6fb24cf441414a52358972131455f50d9897e131456050cd81725002857c44f0c4d42ae97090d89cc330ac8e9407380e60e925eccbd911210b3e16682cf01a11b1e00e86c693fb3b1415348678226499a431c5050d370604258451b93fa0a9a276c631096e139c81344e9874e459a272c18701a1097e326825f25890d5e2ea8b0e84bf0d5c2d4864d041e097c272848115b11396326835704be083c2d48ae71fba1ed43a88cc50d364f744ee8ac9086613942748281104e42ac57944e98c92230c92544e595ce111c3248277021a42c423083111116439c9ad425f8c9a4b141ab85a90b5a3314964815115fa2b9c4a1825f1cc20a6491a920a84bf063c31a84c310ce218c34d82b11fba2b643da87bd0f7e429c27290af0daa1ddc38d84e309da13a4579851b05ba23340738239026e097ca4590cca5230b0c9489314a5930d5c2d489dd15ce0d5c2d492c902222b62964c3570b5203d457e52bd8ea239c22fdc18d0562131c2fd52b9848e164a933c10b006137ce2238df286af0d5c57045fba15e17ec92343578c9a083c933835713ae49a634d9268a50b524453752798c4a1642933cae10c9a083c1ab8fdd24ce49a62408ad2a4cf1ecc7ef863524ce46868d08826a4cf42ac576524ba4960a9a92ac4f909564e3c87183b326010d5e1ab8af6a4973b1414b523983be35021abc357134f04443188ad315c212fc27589a68b3f130425f8c6088e3139c379435795ee2c144eb847105320d5a238c59f198a09dc91a8357953a11c41ab5235809a1924161931523860a4c07e81ad0202152473252239ca242a28f9c0fb0529477e6a083610be9476616580d0a38b13ac379435786ae2a728dcc2b1259545ee107917aa36f1ecc7ef87b520e246d698d9102984b03f408a4a1193961324553488d911a284461251ab831e50628bdcab1214a1ecc7ef87b520e218c48bd82a523430adc33f517b83d6440c55a516f96a60a928b6c147104e1f1c0c391a8a05f13348aa4f8985664122625c0a909be05a234bc11d0d2d2cee3468ffa909f213c59d8c4a9efb130c3284f69a05e187481d45f98efa1dbc88144718bf617e42384c2988ce042c6144e03a69e41ea614c5490c4d0d5e26181910c520ac48b783570e3617fc17148bf84d23a82064cf791c0e3e247c28e5d01923dba417c82f117e30a2700ce03112b22541e183c11bf922567b483c91c01005600a889507820f2469c4e039c063df41e28f6aa23b08ac88e822ea28f09a47a14a378c4a529a003c007146d39960038e649ca3001c728504d800e41328a0c00728b943860039462a1b7001ca3550d7800e51c22a4c0070a9142c6003946ea153001c86d5051800e4d72380c0070e01128e00384a2a053001c8145015800e4f527fec007278d3f96003916c9fb3001c9b64fd3800e4a12690c0071a4130760038c1c98b7001c62d4c33800e30ca5a9c00716a53f4600391b69f6b001c9344fab800e45ea78ec00724f138d600390d68d8f001c3634e31800e477a715c00723e536760038ffc81a3001c0684c37800e3f92018c007006130ae0038fd09807001c7ec4b21856206341714a0fa1c22ad24fecec50525139627290a693cb18d48ac48fb93ca27f41598b209197149410148bf8bc21754615488d898e1314507486d83724b4a432c3f90849217e2f591ae8a27131418d85130c26185492a880290ab50cc7d5484f8bc6175459e484b8bd602a411748478d32176c8d08602908750cc925415d831a057241fc4171077138c871482f8bba17846254617986e185c626482b84b2298a3e3c10d0f8d2036828851a8fab07d426f80a90faa0c0418591408fab001c07f80308f8f))) (q (q (ReplayFast.packedGroup 6 0x6a45fb939503ca43640d4825f0b4617ec7ea4bf784be168c0d485fb03ca2be431b91e1248e130c08894508bf7174c584939523c507960f281a909024e2c31b825f03523f542fd939528c62b3449a8ad715762cdc5fb8835906a2b3aa31c4b9098a2afc41a8bf68bf7168c0d4859b26f624fc25c84c515de2b146cf85e70bf54e2e0d48fd509224e54a2884c726f535e625c938a84bf097c0888d78a4c7051c8d450f7922645844884d79a1ee2b649d28d7915fa12fc7eb921fa43e111c5734d7995ce250c9d281a91fae1ef436587b30eb61ed43a886370b36111c08e847d069a498c21984611af204ca931cc8716ba2b22138c22104e143de31881a921ee4e540f292471592131456c50f7a1ee4dea8f0d463248d43de9d2863704be06a4662859b03ca491c2628ac906664f6c6cf853718652ed626c9155038a4cd42ae8bb4820b04145248d9c976b09d495780c72312091413580ef06be03cc1d24a49805e0c1c6014a11872e438a1abc4d721ed097e1ab825f03520cdc9b28481142200845da81e5248d284652485e71421097e1ab81e5035218c412f9451272a4784923425f8c620d5c0f2825f24c64dea12fc35703ca06a49ca91e1247507960d4859b2916079412f81c91b3d522e9ca933516910d5e4a189dd29160d5c24081a886af4e9431b8afd09863f5c92387bd06ae1ddc7139054a91b1524857508ba1160bbaa45c63113ba2b64263924706ae2c12a42c6290e121edc7ee92470c6e2a02a38c1cd281551be0fa81b6a87346ec66e542989a217ac1f883e7014e02841d78b5320294d169a28a25098a286a9a2c4c70992318a8f0d1e1268927de5e184c313ed4f2e4eb84c91585478e2e991e2a74b00845465387944646ec5174baf8c6a18dc5d74bb58c6a18dc5da536da74e03429a2cc650992289a99cc18d23d94b86152942f05a14b7e96f93389d4b0a9c152813f1d4a034293ec14b096147c615092ba82930a9415381f302920342638c3b7096531866388c610976329a669d1f124f92ec63198bb0999333242738cd28b3f167c9708c7aa4fb4d145114b2d80164e1a504d15913920abc4e249f1965a27c41578a08965b0ac41598b2c974305349b54b97938e0acc52f4b9397262e5c2628ba09727130425f8b92a4f3164c97d84ab0c4649e2714ce291582130c4e651f1898e131450c4fcd85723f326e4c27728c237225eed37d148d12465ee84c70921467e56384c913b5169e8cf942915a106a60d485a69b3727642648ac4976318d431b8bb0967b29c45628a89153e17948f84a1182164f2a1a5c315069506a6326859b0352284499a917a942328440888c549423166c62a81a90c9a45ec5f38a11035249f46cd8637167a491a93eca630566272a59fcb3f0566284a274c8910b96138c2744d9ba4fa06a66cd859b266a06a2889c5eb222528769b68a1d097628fa9b6c4c9097a31da6cdcc550222366a6d4d0e50a55366e6cd8b490b5e2b2458e89dd099248ea6cdc5af0b5a31542cd8b0517cf14d45f341a98b5e16b4582400d801a06a46cd837b1b5130866108d8b06f23dd2947c0fd23513156326848c963b27741598a7493f32c7415989f8967b2cf462a85d9167d49f60108a7a967b174c2ef8b3ca3c3131c2628a1ca33f131c25f89d4a2b30acc1588a60a29f15242c8507f8bd235be0e485669a3f467c9154c8d865a4f6a121d21b04852f465d5811484bf097c2d18fce970b2f442ee907e84bf097c5c241e583ca168c8f08b0e83cb079468f85d7191932f62f3936c97cf0cec9ed4b8397ce179459843418bd2455212fc5d30bbe2e0a0f2c5d30bba322a010c1e5197a008424085a68043097c65e8535198a166c9f484510226114c7308d9d03be00841a04cbd997a18c412f927d0bd2179c2e8862926f651bc94781c51ade168c5388ae3158a13148ac94910fb227649d2948315dd35be585914f0a6607ac6b7528f997a097c93e946f26f618c42f385d10b362fdc947903f056e0c443da856320e214b48e3d1c70b9149f665e863103ca097ca38937b24fa5212947d28f0b462b8ca468ac4a51f2b9ca468ac8a4fb18c42fd927d0b462bbca1c8ae2a4fb2b9ca1c8af28bf751bc0e685a7038a4e3c0e48cc5099a43848aa9163207e1ed4838927d0b4617ec4ec86f309c6051293ecb0b1f9e1bcc93e84e3251d52162d3825f198a166c6cf8567241651bc8f0833922c6307481f87b5237251464ee85a313b132f665e825f03ca193424693e9198a19242cd802103be5144870855d290a0d7c804548583c214d46978073086217d2a28c535198a166c9fb940b06063994804514f8c5229d456c8ae7159213144f28709055e470c5514cbd84be14d43248cc50b364b3c0e281cd1cca32f45669439159d32f612f914f0b364b3c0e681c5272a192466285351cca157c1888cbd22eb1ccc56e9175157d4e2e2628c76a29f192412f859b259e07146628535039a39942af8311271616bc5548aad229e2aaa9c5caf315b22b9c8a7c4b9229d4dee56a85a315b1008629a8649256a16441b0802084a34fdc1cb92cf0cee19cc9fb82510a552f7655d84c9139d124626289cc83cb097c24885a71c9e0cdc9b282750922169c12f8e4f066e4d94a3881e520fa17bc0888bdd284e3ada5eeccc50b364dec17986731c990ab62f48bdc83cb12442d3825f1c9e) (ReplayFast.packedGroup 6 0x71443388051875396631b864f22ee1ed2595c18f1655393e5518b31240a041431b864f0f7e1c6c4ee8a75031a47da6a5c90d22b62092598cfe1125e3f84082917b0222393c9028aa31662142432682a110722f2c0168a950c6e193c3d9875b0f761a643da90710c9a0a840948a97023a111c2468d4b1cba11ec1b6839b0b6a0e7c1d183ff1caa2a7c72c8d3f0a6600dc1e38f4ea40b19348f8917a9c9f044472751fd838a2eb28f1c9c927b22a4a8f0c935237f2154499517b9fc245ea8d8c64d1759316e4458bdb0382316a8bdc1050c6e193c3da877f0c9a2a7496981b91759043ea398277021e4daa8bbc62913922a6c6198a60821f07346124109821e04247f251639116316c5ed5137898630f27f8c5d327c6415c4488ff10c0143e60238c24966317642e98b30a1b7508c86bc3731b1d3a8e63190231951307692485e9183939360dc8311140d27a615882af13d130760868c1c986717649d7446b88d61f14751487f90fe2d24751846a981f042c0898c3292c349242f48e4d0f3a219a492c92525e225846074149804a05226e9c64d22f51f1e6e987c69197137c465416f804e05ba000c0dd00013eae6468faa818b14f40624db78bb636da5c7c02d171d323629b8c8c824b020c0924499896e1262828cb531fa53f6605a8fd8a02b182ca0a4ffd89a241427f7ce7d21f13f5e2e991fc8237036c08d435180720d427eac5d7236101b61bb806c9f730efc90a416f8036435a001c2370005038e071816e9f6312ec90241d9a7923ff20bbc17703b136c62628db09867492486d4bcda792405202fc63f00bd2f2e619827696532f342ed85d31795281e4258b29173d24965038925032e290a5ffcf6f1ef20dbc7c24b5785662d5a592ca25237628ca4b2cc13141625945ff84eb0885280659282b3140127fe7d889ff05662c8a7d8c2af0562279a597cfb1165e0acc5054fb1855e0ac44f94f698c4628da6ddcc9f214232a26ccc325289d2fde18786230b292fc67d88fb906e636ea5f6cf991b320dcc7ca4beb809e0d225eed0a5108e1eea5dac627060611a46914b99a37e13145cc8c69023a26125d3d1b721492e4e8f18d02967b4cdc59e4b59a1ba32ba59ed38319612cde3d087d72462180a51ec11d259a40ea4fccc9f023a2642461cbed17d5132e0f28a3d0976286a0f2c4bd099231d20d4d37d17ba132463e4105835207945c98105099617a42cd81c90ace0c4419b89f9274a230c9bd49f98042168c5448ad5118718dc5f844cb97264f1c082c1e50cda132c08293a5161e18dc81f87b50f6641c47ef93bb161504160d481051726132c0f290630566514401085a315122c2431b803d0d1612048368ad5158a40fc3da876313f2230c15349f9826e051c9f68aee89972cf401081a917264e5408281e5198a166c26589f90d1612043188bb527ee094418883291422188c9fe8bf1174e264c65f8c6519422cdc59a8caa93f300f4265cb3d004206a45c9947103ca27e45fb848128e62d649b58fd70f6a1d44265814d0229132e33784cb08bd2cf60d48b93272a0414662859b1ed23f543458481176a4fdc1288311065228443118b3d27fa2cd27eac03d1ed300840d48b9328e214d40f28cc5172e18dc5fb848128e6331c9b58f69029a394478e803106be0c3c81f83a70f6a1ecc3a890711fbe3f541598e749fab276c89b91c90b953da60f2802103522e4c5fb848128e64dac09b8cc7172e18dc9ca903f0f6a1d8c7b482b30ca629aa7b4c9cd13b64fb44e94bf783522e4c082864d17ee122a73ad26514d1331e4e782b314cd2fdea3893950a6a33142cd8337221e4d9433981c51856219c13a835f061e3f541d98bf5a40e4eb41d241059726008432682a12576041259ec0210c6240fc3da87b30ea21d6c8ba8a7f126a2b343628ace820b079450480210c9a2e4c0d48cc50b362cf45d6901f021a30cc08381471fca04148b182af14e90416646832902092cf63268021035207945048b930cde33142cd85a3175a407c0868c33020e051c7f28329191a2cf4082c10506be3f541874bf18cde45da513ca2705622fd25c9c1e517e22e4c318866f0352120456c921f207d2fc62d481e50cde2fdc31b8bf115a640fc3da875123762b825f8c1a909022e4e5c993a517262fda5acca2705662d625aaca4305662dd2511cb550566288a5c9ccc517e2250c57e8fd70f661ef4381875b0eee2b9ca0b8af327022e4c4ee4bf1998a16a457b893d1fae1ecc3de87030eb61ddc570941715da4e044eb8b93807a209c3e382b709c63da235ccfef0c4d17ee5fe91bb17e1097e3fc8cc683cb00840f2825f0b462a2401081a904be079473a85a30bf61ae4240939514fe29f426294848d7300840f2825f0b462a2401086b903ca39d40d493951726097c2d185fb0c521c244f28a809fab14d4a1683b900e610342c946b99cea06a412f85a30bf60794010862902222a144e38a89125a063c9ca86b914f939d60f2825f17ef16a40108a8683cb39d40888fd517ee097c0f291e099a333442618a2ea3c7130c52751e18b522bdc26189d69fab06a42408e759cea079412f85a917ee2b4c2d484bf15ed39d60f2825f17ee16a40d48ad3098e13144eb8ac308663f8473a8a9c97ef079431b825f0b524ecc58141e59faa06a45fb939504be168c2fd81e5022238a401094849fab)) (q (ReplayFast.packedGroup 6 0x314c66285c50b764b1c33b854d022630ac313857f091e042c69b8867061e15c417a846b113a02c433985690b360a64094806312e603e40bac2f11cee14aa07cc26d0fca142477e82d305ca4efc295823b0d8205d407c81931aca0684348827d0dd6076a348cd9506de365a0c9c37306fa3e5c70b8e951d8609f437f40f99bb21f9411d897518b2364c6a78d771aca064c6af80f902a61a424bace7901ba04bc0cf86e30dbe1a9435b90791df125ce89d8895a0b20bc23d3cda904d516ee13a8015a52600522a9cec5051d007e4bc8975003e25ca20dc41b136e10744c14015802a09da1adcf371acd09b659c8c4d04d907566e98ab8802b314c2378d4318a600541ad8c2909aa119c241905f0d1644c470a81d50b7645542a98bbc8b77417c614868b18a613540ea87a706f616eca2e90cb048e094c17645bb97123e347c38895020a30ba0eac68b041e45542f683e9201600346e98c5703aa310200ac35b18a630a4233848320be1a2c89882791a8616ec0e287a727d217bc69d917706d2473480580cf017a459c0fc826b1c02517459b80151b7e04145654b37966e3c9c082837f0702487c7d44f279f660df47aa8f2702063cf28bbc5ef001a2e447c64d3ba0ba486417645bb89061bec69d85ef0b75350e82f8d4318510d6e6298c2909aa0d6c2ac9154a26342341794d438d160bcc1778245226109b61368d429f5f45dc7d7505fa0be09da614c48f1852314a8d7c93b1266250c5a58938a0bf314c82f91ad044623a28bbd00b0019417e62991770446417c247441b883610844c451779e46123a880d1ad091d42b626d83eea0bf11b48d75011984a0aaa806c623061d3f1678b856b1ef536be7c28f6f0792381a6b9cdaf1ae53cde78683771e2127f684989fc9e470a7c34482f29e370a7c13b4efba15a47741784e73809e2f42737c04f068d38765378a73138a3bec5334cd7809a4034313904d0a6e073a11fcf611cb609f4789423b847608fc79b47e58fca335a4c3c991137626ac88089869c0338045634e15a0be41841764e13805a007408a4db9a6d6013c6124dad8876497c7274d6d998a39926b5c53b0b26432c1874d69842a4fe269dc64905220b2c32492669a6f15f4184901128e934d689d82f299af35b46b4836f1ad51f963f2837d06ee3c6a3f2c7e51e45316669a8d3b06de34da0cfc0dd033d00360068dac989b0df41b98e6e966f2cdc1be83811c292cde70e837f1c25075662c85d3189a17b41f4863b27562cda031cc531852123c031829903aa3f142378db904ea042c0948cd71ce649642019176a4b313543458fed261219e492c82e524e70864152525984520bc439e824b2112164a739d2db06a5335e2378fc5198a042c26a811322820a64094868b1b7219e42e885ed086e10bc7398cd722ef51d42c48f6a99af105c3458cd705e251ac95c826a99af335c5894e7386d20d4e4a28ae9151e0d4c08e8e7286a72ba41a98b0c9f8b0a642e2846f04ea303c7019385162644ec2cd84170d163f1289dc0f322753f161788cd7856e335a0eacc531852018c949829903aa11bc6dc8dad021604a47b38dad08ce160c7b54faf8bda4dcc1f44f6b928a2ba4547811d1d013d9e14c94a11c8f192c8c54db9841e09d49b24d8786ee3f120eac5c30b8a14d4247846f03aa15f48c541d591e6119c2b88b13159610747db8db906e63eba031c48f09aa1a2c33c8d8703aa100c17982ef01e6091403141d5a5261a2c23782f305de03cc122826b03aa101c9394d87a526391c237837b9ed63d9c1c0837b1b0d3d9e6c7837d1edd391e247868b09aa19e42e2855904ed3086610930699af0a740c54815902a391c7b38d8a9853335c2418c290bde2aac16f829f0d124bc487a8e5f04ee0b1c162846d235e4dec8bb9258a6f714147c58369266f11dc7bd5259817a496266bccd7185319146144cd799ae0b7a983cd8f1f0a0ddc7bc4cd78d120a7c13b82c708ce11b423791af22ee517c2f7901f28d24c1c939496792ce335a964d20b05964b22983d00b239a12aa978c29f2416191c16482cb2412499a966c53b0a7a219a629c48918a61232918ca8f023a2ba290fcacb07522bd290ac5a51619314e345829f18a53bee2638319260e3bea903c5ef2911268e4d18cd9031e28d22ddc6630b763e32902c4c70972290266bccd709e65132723ce4706de361a801c277009a400a8fbc3370b6a09d49fb51e39ef63c5c2b58f8c98a709dc026811501fa314c957519d809e371c0168114a2f719e42ac85bea2ef088c1794f6b9f0a362c1bf8f6a985333143c1c11318511516316876d0f060c642a28619233935e612c8a648e9335e43a4474d8e9a193a86ec9d30972273a80ac9d5097a2baa7f0d0150ca13a8e00583e6932b26547514e4da37631aa674c08d011208ba5acc53123f2393496948c396b2437425c8ce88ec31d844614f4f83ea3966155942f28d1393e6468d9d1f55380e2f392c726192ca678e943e95170cdc607410f821e2a2c7f08b2896632c0c2ed8b0e9653043c55048398bce0cb461d410f9072043c0828b29021e29e2594ca8d14be09649f148398c9a0a8495d8105021e19341508b291c062a1a087c10f1fc224ba087cfe11c9e2cc48bd81050c9a0a84902810f0c6e193c3da87b70c52396441c89c914c24564a4891e3097a179c19d846b1532) (q (ReplayFast.packedGroup 6 0x319268dc2770382219a68acb67012631b2689d137248e13044f34d0f9d3239040978d629a03437425e84c7159d2f1e57b8ac115a22f1c42a4b8189be2e022a2c5ab0a8933ce85886b88f4b177c3d24cd78bd633141528bcd1ea607cc7da8c3a9977346c2ea902a990727d42618b7a97ff4a9c1f74b5b94a6130c6834b379ef23dbc86d8bfe92e72cdc679461792e6185a2ddc5bb192928a6a398a0c8b2f2d6c63380931451106e20d859691074b9c0238edd01560f9c05e92b288eb0c0c23a481989c6220a2a9c553054d097e8dd825e83a348340e8881892d3065c4b44c5b804230f2383cf450e0e3af2599cedd07cd292e13e862693734b0467784b9196525a60c689ec8de713bc379496392c625a40cb8a4a92d725ac4dc8b32836b39640da8a0c98b3469c8e69166941b4dac6299468937325ac4dc496992d2258c5064c5786624882629c0cb03f250ba626c4c5122931069658712987f473c8d4818383060a9a3d2c2af0f4930e6054832526a930be26480931af530b661c80d098530c9c4334c1588de4672494c8050a420f54255485b90b624a25f6cbed182a364c1bc8f8e982b0dfc1b88d9497ef120c8ce4bbd87e22ec697a83ee8fcb35443f28eac97133b0476483731ab92cfe067909726392ce606792e4966f320c6898d152512340255ec53b201a163a51ec6230c420c3a44ac89513063472509ce0f1f360f247ca4a01a1120e924f4c53b17ed26e615889f49307176c2f08c9492eb4ed4115497392e625d465d4979a40a32b425e8a2892eb0c5418c8c8892e70c5c18c8c6692e327a4500496b85660abc5064963831e063460a48a98bb62dba44ac5dd0bb6322242dc9b9032225a23f2c3731d5d1e9e4d989628e6b343c2758ce48dff024c6fc46eb987e12b2360ccb90ff233da2ddc31b198503a633a867301d21af41ce83f08b1b04fc16345838cea05a22bfcd8f1d6a04bc72e42c7858e0a9a2b8ccf11f8d153613b84378382031a217cfbd1b0e36fa1c5cfe50c4d0d4e2378fe2868f48545894271927a47844a2426d8baa174c5824241805a0d1a11dcebf1b4604bc735401fa35e250200ad293002a08ec344824120da005411d8241053e0444244810d1e36041c8c488e9048a3cbc00f864705963f4462d92c8803f005411d829f0222122478d918911d20914837801504760904344829f022212240868f1b11d243d426f9189048a06e40838f2f02d205fc33c8fd11fda1744295930f04da49bc8e68c212912007a136c65b2216335c1c583e884830054086823b04820a7c8c488e9048a13643448f1b04e205a433c8223028e34d43d34241a83a005211dc01503b7044424641758ac603e629c8537018d02c62018440802b4a4c00a4063a462251200dc1051571005600a846f18a5005603180b1002a03e413a80150056006c662829f2282075207cc015053e018c2e180b10b8a071444e8c5308d614e42b286730b3603e489d817481f302c400a829f0b8a071429c85c318a615948c5857f036e07ac14c889d00c6006c53d862f091e11ac55a86770ce647442cd802b025203e417282410a560a9c13586c121ca076c4bd8c4110b630ba0edc6290c9e1ed43d990711fbe13a46168a13167e4f620bbcaa714c62ae44e584c9056630f2031c5bb18a611bc6298015053e123c11d806302ee02c400d8cc50056450410781db08ce0a6413686eb086e10bc325921122dd09b600d802b228200bc13690fd086e10bc1a981b122dd0d4e29e8593219206da136c5eb1f5e15c211dc177002a0a7c058801b198a00ac8a081db053209b401783670ba2083c015812906a62ec432787bb0f0e08ec2c18317158a2b2455e805f158d09b60bb80150162006c662802b2282314c2338299025209b40d8858d001a4c2400a829f041e0a642a6822905ca0a922a6d13b040a29bc52f892b14d2299408e83171cd509b605881770036331401591410a7a06dc05881db03ea17b20bbc015053e17140318c5308d602c42e1889d258e19dc33985690a9a166c14c802b091e462c2bf857d02520b4c44a913b0a561f9413684e302ee1fda2cbc97912d6107c4b840b198a611bc05845838f761e1c3da877f0476165c6928b0884772c045828ae100be2c0a0d0c32f10cd02c600a8cc5053e314c2dd810b01621a440ea80b1002a0a7c6298cc50b76042c348820f0476076c24785eb00c606842c1423b8162005414f8c53198a16ec0858691041e0a6411d848f09aa455437592db0dfe0b94939913a8dff04a42c183528dd70054629829f1ece0032348c113228108ee00a85bb01620a7c9fb820f03aa123c0318583002a0a7c2dd80b127ee075411d81db0bd606822c1c68b112915c6345800d20160fa40558fad115108ee0588015053e16ec629848f04761354172912324e64fdc2f6438389923e2211dc0b1002a0a7c2dd93f7041e314c662827d0532042c247868b09aa044c4338549231618bc031864f05e23bec15b8383069a160c3fb84e30a5649e420b823a870735ac129859284fb1144433423b8f761ecc39a87030eb60e0c11d827d062e24cc55f86c5157909f65708a3d127908ee543831714f9076e00a829f2202314a058c5bb002a0a7c2cd85c50b864b1c44e8673016205d40d0c2e5277e0a920c9c7b31fbe22420bac895157103e655c8175091d02c600a829f0b86) (ReplayFast.packedGroup 6 0x97e10390d902ee29bc6c382b3007a275a105d43b19e5081e00a848102ee2d1c345825f0d72081c4e18ac8840f05dc41d90a50f661d6c38187b50efe18c45a3820b040e1f842a5861b063629fc49a8acd0d8a20d481d420b8d1613144e18ad8840f05dc41d90a50f661d6c3dd86990f6a1d043bf8631168e361c105820704e20c6c3018ad884e3193440183d10c32105c87184e304e2215453f902d159920ee85287b50c6212446c38f89198e21544e646b994ca210c533425f82ee29bc85289ff0f661d6c0bb825f1746263c35c8c9b0d8a329c8178827028e043415b8d1f10751ae65118cd31879097e4ff817713e6097c63084c5205e31a45cc8447166204340a384e31a3e438a12fc609198a42943da875113fe27cc0bb84d922aa42c435c825f0c46051c59a81691c8a0aaa4f9d0a50f6a1d440bb8cd3187a0acc9c349538636152a304c1770c9a4b145088177146e04447148b47214a361c3dd869912a60acc4eb89d5139a276484c82070c122c724a9d0a50f7a1ddc3d98fdf0f6a41c453893bb16ee254c4f9938116c528de6a88a1182ee19349628a110c6205dc5e38a37168e42943da8629158a4ebc01e8d42958b299442a8a66946f05dc85287bb0d322b0ca2d8b04942305dc5a390a50f6a1eec34c8a1116462cfca198ac9146e2b1259fcad5146e2b62591cb01160a28de87f883f273d284685287b70f6a05dc5a38629092230f46638b1d14224cc44e6949114c9284694289d693ff05dc5a34995817a44fc51b42438f6e1ed44ca877883bb0774121409981b602624f8c5df0bba2c8a466c5e518ed21fe2f28c3c8a73470c98a921b0a710d3e1a7943e8fab136494047c18586470c43a85528a7304041474185830a2332128c5b504a1142e21084ec89c30cdc2da93f684bb142c30041f784720b6412e417782ee49240db8c1d01f250fc0fb839b002907de0bb81b70c9a07dc08741dda436077488e41f7821a09dc92480f9287e041c60e811103ee16d432490a9224a1f5442541f7a87e170c4b8946f1e3906de0bb85e9036e303c95d81f713e212d408290a50f6a1d4443f84e109a21f0485287b31fbe2f62270c87f02ee17a40db8c0f257650fc29b81f713e212d408290a50f7a1ddc3da90710ea214b431284e10a7246ec4ff82b705ca1fdc118822b09c6519c15180bd18e127fe27084b5179a011c156825513fe4f8c57349ff99aa2c944cf8ce3235631aa29cc5392392415a4f8d1230bee08c487c82a690ff05dc0db8105214a1ed48388751287e07dc2f4852d181e455481788f3096a39640f585390f831fe48dd8adc8a732e142e48ad683ef05dc32691f102ee06dc95d8105287e14d429c85e90486188482c89fd052d06de0bb8105036e0054545833903ed0d3e1cd9332836f19340bb8105009e46c40db81f7984a416415341b7a49234ec0d0846926e905de0bb81110c9a0414662827701f206dc2b185650ba2179c0fb85b5002a2eb400a90a50f6a1d443e0834f098a2b242628a93158e35e49f147c1802a21fa0fbc177198a03e40db85650cee19cc2b1810503ed19f61cf90e283ef07dc13b434f8ff230f435c91bb050a209ca0f41f7807a11cc27187c10a5506de0bb81b7007a331407c8107020a07dc2da93951e3a19f48d8858d1422094427192770c462cd428390d3069e4a8a33ec0c503be2cfc8ef41f78c9a05dc0db83110222041400a8bad27d211140918d4d10fd06de0bb810704ee331407c89f112e227fc78e81b703ee05dc01e84d9020a42943d98fdf198a03e4318867d20ae138c15b82a7027e30dc2958673073615824ffc64d02ee331407c8beb13e22d24082920b214a1ed43a8831102224faca41917510fd27c60bb81052362005401e8a1109c611ca43fcad9152a4a54533417782ee14d45fd864910fe3654326887f091925c690d941082ef21fc5fd920b0c9a0414314817728e628a46dc936b184a011c85287b50f6641c47ef897113fe27c43bc49ff8922169c2f3944e92e317445a484d1289e43ca0bbcbfb2416193443f81051ba6380c6ec864d214a1ed43a88631092205dc328897125fe27fa6ecc5d125ad374e43f864d0b8605bc6dc487f97f621fc597c6490a6a462a43fc46b17f6482c082887f214a1ed43d990711fbe36a461e89f193e24eec5974da99b364eec8cf4bfb84ee36a48d8801528e6374c514936b184a502c0238bfb0bce367c26887c107e12fee8d88da928e6041485287b31fbe1ed400a936b184a502c5a48491187a2d248388cc717f62b949dd8ae29ba751cc6dc4da984ee33143268bad0216044c00a8fe523ee391a6cbc4e70885361e31890a50ca21ed46c3904929553656a388bd09b272d2461e4d8794de17945614d7b820e070406384a31c922e7a3e4c0b90f91357e53684bf14cd2cc631a8f3884db3ed41f840c184da2cc2046c08d011202d40608ece97d7179c6af85608ddf0c0c5f541f18dde07c26bbc9df1596024c53b4d6b9286107c4994cd7979a0c9466b4d6585624c426b1c2b1016d357e8a585c28bf317e49694d5da6d6314c7ed4d51890200526a7ca9d15262a6c2898a949a87275c4ea89cf0a26273269dca8b0b862582406c421101931e663c8a410976287a63cc4c9097a31e269bc5b5266934d65398afb275e276a66dd26519b5125622484949a3b35c413b4c658bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b642408afc8c6f42943da8541032a18ac69a86150a82065400a8481214a1ed415992cb15ad186e31881fc8c2b259485245fb8c6246da274d01509864da213fc54109d2255413881b90bf619b42a084e904fe18c47f9853118fa471463545fb8a8209c40dc827f0c2a17ec92946158a82321a2fdc271037241ec0d444e9820a09c42fd81b90bc209fc31890a50fc21ef429686190c3614c43bb84e913b6185435c8da7283213ac0c7899e8c2b07040e38cc51856189c0dc90a50f6a1dfc2a583110f661d6c31890991a122f144da8cd50d3a047436282b708fa33b45e682a5069a510451e81f304ea432c72f460989d628aa274c2710372178485287b50efe152c18d87bd0eee09fc31887e10a6213a46588c9f09d6369a2fdc27104fe06e42f086290c6242943f087b50a6234d213fc27f12aa043c00a848104fe09c40dc8c870c623fcc30c853118c6182450d427f821e04142fd8637002a178413881b90fc2193c30d85310f6a1dfc2a5831b0c2a494c4a884810f661c0c31b8dbb205e087415282b713f209fa4a8c01509022d5c512461589024d122fdc01504e206e42f08631214a1f843da85310efe152c240831b1749132e8bc91bc84e318541038177099609c43378cc50c62043c082864f0f6a1ecc3a890711fbe17ec1588a2f149e4e1c85093bb0216044c51c8951149917ee08286310c9e1ecc7ef87b520e21d440878cc517fa30642fd90a12776042c0898c07182e2546a5690a88c2b05dc26593cb0c2a132c0bb93cb02ee132c1388baf248d185601082711879132e30a84cb040e2544010898505624294318898e930b18c44d990a48c2b25442658021214a185415889658c6246dc4ed4615840e25440108615137a259230ac9850902132c4a8866d0042081c85289bb0f6a1eec29886150efe41c434c8d25078e289a4dec631174d185618d8db10c2a47e24ddc84317e526164a88021040e2a845a78317152125ce18d845c899725cc089810b198a09c44a884cb0042261461e49b3a36e2f924c7d1b71435261601090a50f663f7c3da9071139a12f46d486490a9242bc55f497392a209c401084911879132e2658e291375132e4a889b3131e178401090a50f6a1eec838869912e6132c4c28531078e28724b9c4c90bc225cc2408317139526ce4d989509377263c4a849b38922263e2f08c5a930b2d3c26549738ffe00845a7802114aa429432487b5292e42ba4aac5a915912546103810e929714bc9bf45a186e6168244ec5b31139252629e949890ff072460e41b3867606ca0fec5d903f9215e345852a90ab0ac47d1483b8ba6270a41ac0b520511cc6662916c8c13131c5d9450181ca140223fc4db1fb10a5e16989b285130a2414b444d9e5e136492a8c2c856b0a8c915420b84ee0a9417282b4840f0414105820708fd090e088859e840f04440bb820707a2321c8528631236e42943da87510c6218a4121866f089911fe105847f0c12429431891b7214a1ef43bb847315f613ac635899f235628ca304c20704161824089810b198a11fc0bb8c87214a1ef43bb87b31fbe1ed4838877f002a482c35c8d2527760c4436085490e6239647a786f314951cc6103820b0c12044c662810b241611fc85287b50efe05dc64390710f663f7c3de87770d724eec36085491a4a0c4400a90af0de6416415246f3998a07ac0fa915710ce0e9c1af8a3c8d8333845e78d0b137e2ea452b46b99a1a29644e0938119c51826852863108fe46dc2cfcafb158e144c56b44e99a1a32442898cbe88ff081c23f90a50f6a1d44318827705ca0a946a88219205e455425a91b7089911fe00a84812416081c87a868b02ee321c85287bd0d961ed43a88631056a46dc9a28c3d08fe087c9a28b2509d2215472644e993222e944fc813102ae055417882a31b8111fe9a290a50f6a1d44318902f089b36ec42a87f918e90e0e8508c9e856b08a487c82aa84170414905817715860ad41058111214a1eec34c817708fe42943de87770f761a64226838328b626f4713844287071ecc7ef87b520e218c43268d05247e19fc15b92df054a07ac274420b856a081c1c181770b3e42943d98fdf0f761a643da90710ea233141e886c1190e1824a2d93bb195e082c4b946098f6a1d4465b87f919e90e0e0bb859f214a1eec34c8c87070611fe521945b14a10e0e85287bd0eee1ed43a8844d20b20a9c612804708fe09549d1838288ff42943dd86990f6a41c43a8822903d60e0ca2d93c1250e32ba226cd031a3246ac4dd42b5802a12041038271056a1a2c85287b50ea205dc1e889c30d810f463e38e77104d0ad61038177214a1ed43a882b519a61ecc7ef87bb0d3207ec169838310a6215c7f84383a87232e215accb719b6293a138c177190d097e262831b17de2152103d20b020a1824103825f022209c431890a50f6a0ad41c190a50f6a18a42f193af238a27421c1cac10706275215ad0a50f7a1ddc0888a6d056a25244f3938116810ad685287b30eb600541b6856905a6178468986f307a224644f089eb056a0474275873108f611fc226835887a342943de877707a213ac9c08da712a90f464a591ab16c909c631881770c52193c3da87bd0eee09c41e886b91c76275a35cc98514324e0463443d1a6a631ec5aa887e84e32dd44a889ef27022d8212fc20704be05dc35c803d1075) (ReplayFast.packedGroup 6 0x199c332824b0f063054a398e13091201a400690fd0a42149c60181b503ee24a450641b58c8a51cc70990fd1806005494c81b5095651a48d443519d720de46a9400d9c264a4c00a800d06c603342078b390a561334a3482a6849709d437f93f680d3122400a806903ee213a034c88d186a0054417806912b625bc4b68d631235090606790d080bf331402f41b5a54e4c02034c9cb14f64ce4548405f80be06d403480150542044432f946c80d3017c0da8015054204449498241091243d412581f70cbe51942df800d11ba4a640fd81512352058c476823b00d1092e1208111002a0a8487a865f091251945dd824b049241a4152424b91ba044424492930b7e00342908d3d002a1bb447683d50bde080c6d98a1c848309040888015054243d42449293022207dc2df8ab7126223b468b823a848324c400a826921ea298c2df8ab714f62a445558d1704b24ac202fc1b5182a017a0fbc6871fd9079e00c824080bf09d402f4179854a0914970405f968206d42448509002a0a8432f86650b7e43d49498e1328e651940f388fb001a1484293880500be07ec7f693090a7e4c043139009095e092c11488dd11da0a8c5f88ebf04763d445f6817903ed092e81b8205a2420914152405f891251942df800d100a17442908417002a09a446e8bf102f21bb44768fb907ca14fc4b28627040a111402f89b30f1607e4125835117d91e2e48b84c712690d46687878b06a126ce4d98a9c8f1738e416c812f1b05017e5998a090e1248743c58ad5159a2b5c02f8ad8966718ac3168ad286a33a9c7638e9f06a23782376c2691d7e08ec9228da31ea23c843768b3291f7122400a8c35109e3fb44468b34909f23ec42789cb155237cc55548dd91ba345c5854b41802a0a84241865f0cca06d4949846d28ca19e42e885ef168250945c44b419562272c5488ab315562abc31582b1098618fa59fca85023a2b7a59ac015190e272c53d8a9115660ac45b741b5836a00541508b350cca197c83680f917692cd60da80150542199437fc46f06a60d5c244456398a6053c9b541b5802a0a8413a81b50cce05d20dac2752526005415086670cbe159c2b1930d28ca19dc2f486250a6e09a437f8c7f260212ac0da46ff8bde4cfc0068a6313962adc37f8aa6966724ac4978b4512852cc653c811d152d2cb673d89dc964b37fc69983731bf92c8e78683ff1e252b160109056958316cc3344abd94de09645824aa1983e3b4a039d08900e529664a1892b04b224ba52bc6471356042c4c88276929307d44a44a55898a37da528d21b18860a92304c4e70c11293e3ce803103963eaa526c5b91cf9217e268885e9497466482087f893e327c45c14a3da0b62c4a51bc6470d0e19a2519d3950866527c2f38333165a4002515c64f0f761a643834a238a66489224cc311093128061d88a00943b2ac45808ae11f762bb250ccfcf0bbe174c5394a11a58a16f4742826913f1280622a8c3b09a244bc25549ff954a0ac44ef49f98bde3d6235cc6490d7127ce4a28aff13be4e0457449ef8c5642424f3caff0986277a4e1c2c30a7314e432492909383222c5ed8311074e33ea4d5c9ab130a070413b49bf937e2b4425c8aea937f12dc7f3445988b24f847eb49bb8c8e09dc858854d0c4e4d6c185830106be07843d88a01157926d631c863b15c526ce54a8319152126ae4c789869323311482e92090526032c093498f84ee043408390e71889261ea398985930a310c8f98c44930b0a4c1489449220925ce5d8843a92cb3874531495792660c6c49a45f9805600647308488899719b426591c90bf1255695383ba92a32dec4ab818f13e9211e1928b9e8dd70b2c17741859d8a061437547e196fe25ca2a2c5db0a8918fe31f87e087df012476e43eda0160fb41f747e189d6496a375c4cf0dd51c0e26d8b3321591bae22786ea8d83245c25e89388d734c8c07d8c448d3b17ac11182708aeb192471e900301fe4c8c2ba86268ca7029c19a93548c6f077c62245118a82176c60d40a589be0294896425f821e090e0828637040e090c288859f0a82321c6a881b9214a3f043da87b30a621d443ad825e8b3f1a2c8178223255d097e2a089870b3e097c5cd8c6b0d8a31d22cfcba5193e1b14654451184fe044431b8207037242943da877f25a6167a121c63704fe1504288827f0c6e15045a3820703723f0429882428c6f193413f863721de4ca231bc6370d16232c13f4637807a09fa04fc0f1013d18560688fb527bd09fe087810504fd110e1d3932a84ff09fc31890a50f6a1eec3d990711fbe18542f584430baa47e44238311002a18dc26d810b1cce044c240861b277639647a786c110ce30ac379854906124a9c187463784fe185422190a50f6a18c48fc83110f7617ac42387510c6e186c7f586531956264c6cb8cb28ca71fe4579463784fe185422190a50f7617ac42389dc8887185485287bd0eee09fc00a89db21de194c198861b26ee2bec31b84e72142110c4cf463793564e04665461b998a00542f586370c35194e34e86310ca61ae46548d9713211ae6a158af08ca733b43298cb08d3b331400a85eb09a218dc8c19429066a335c15b87f709c64c0c08a4637998a0054216843516a63d4c9b6461ba30650a230ad0a50bf629cc00a86150a82065485287b50efe18ac15993af259618dc29892d30c36)) (q (ReplayFast.packedGroup 6 0xcfc3138e65145a327232ac647053626aa14bc2970f4d0cb62e9922485bf314483b41b1a80606c40e4884a836306c462580fd01160b7c077832d254e2e7a16fcc4b01fa022c10293e51fca50fc19681f5006108160a38c4a8363312c07e808b040a3eac32a81b0840b312c07e808b01de323432a80a9290e081405a813f05be1a32102c6211dce312c07e80b5109649ec0e1820522c502d643f80b5036216e400a40b5811e02d40618f2f17b62e7c1998440836302a42f481c9020e21fc156884b01f215940868333065a00542e18031048247f40d890c71ed2474a106c5df23de4724106472d83ea080a38fc1c91c6d02962f58fb5014a458a37fc18f14951bb616191c30532482c6b482ea8a330a6c3238015293612144d544dd95ee2b8427584dd13ae24f428c905489bb2bdc57084dd0a331dc47ef942089bb2bdc57084dd28422c1c57089e50fb113765828af715c213ac26e8da71585137657b8ae109d61bb455886ff15a613743448b05153a1084a1087dd0eee146449e44dd8bd6137237fc6ed15621d7c3ee94208ddb1214a108ad3257a1f5a356c63b2721198e7c593371cbd197e9ca92ac8bff0ae453d45c189d64ba4a10458785f20f1448386ad012d139620284e48af73f949ed457989260e6229cc1531c0d14069148c8e87ff0b0c14c853886b3179c7f290bf1a410b7e0f981f527ca3f448b142898c8a2b02143c1c902ed08f62f78ab90b82198c7c68aab0c76193c56284730f6a1eec8388787047a2aac1448c490a5e0a1a144caab0a660a1e2b6847713fa3a0211ec2b7188e313c29885d5238d082614d800c83c706e410341d392e2492a0e5c649286244920bac1051f81046e2e98105274503c655e8a9c81df072c0e1803081d318841448d8080b3005415040538782498417c9170808704bc0024039846e074a004c00907464a4a004c00900a60a6401c800900a61af47cd8021198a41ac7c88043154a09d40c68eed13be150c0ba8b068073010c01c906b082e002402c803f1426415c12a803f159603a41788aa5032e2bfc7f68e8480b317fc0108b12807300fc35e906b25260db41d18395007241f43d88f4b1bea3d1c7a68f491e0a03941fb856b07fe433c0c78c970e5500e69498039213a3b7a01cc6bd007242747a54039872a0e8c1b6906b00a61af4004803f01de42746fa8f471e9200e42a183c905ee1c7c18f85690ad61c8c78286b1050e486c02c913c81df42747a640e98ce65152004c053008600fc1508015213a0bc4339867504ea43a407880091dbe3d2c6fa906b07460fc42b38f471e9a081c2a183c919110026029804304ea0a8400a80e9022243a407880d3213a0bc4339803f0462231433a836d20d60e8c1ca83f1040e29dc02c8249023603bc7078e0b1c1a373411b8008823708247778eed1dd63ba476b85ff0ad616ec38f40e980a643a407880d300860a8484e82f10ce600fc13a8231118a1a2c00a836d20d60e8c1ca80e904e2254402c824901de046c6bb8df4823708dc08d8e0f1c1638346e680098ad60fdc0b68008823709c46bb40ef9dae37ac1048f0480b33ccc6f7811a80a700fc6fd80d70d7a3d7c01f8dfb20d63d6c1e4929300820db41d18395200a3d8c7ae80bb01de0fdc17b8f3f0bfe014c3a5872d0e460d64438856925ee4824771404383c643a40788f5f007e010c0778c991bf63b8c8358f5b227a0f24358872325260e8c1ca8f631eba0bdc438404383c600fc83e80430f62517c802836d01e208f424390cd1ebe3cfc6fd8f091ec217fc0408058847b078c80d8f6283c708f40f18043200a517c2db87b1072a44fc2c9405980b208dc28041e3853608f416f859b198a1914949804121d20e5424280bb03c616542a480fd054d078e2cd86452552078c5249009104e51ca16fc667047a15a401f8e0f1dde42747a6820905be3e641ca880885bf00fc70786bd20d63e6c2c38f94847b08f433386bd20d60a6c8f29293072a09d402090e9020e02d48a080bb03d243348768fa11f3a3e7c2878af912ba2bda11ed1e505be509a08dceed1db63bac6f28e3f1dd208f4799811a852f249c14b818f18210dc62d9933286a30d441b8837f1aa914fe2ea862b201e45fc3b6831103721e34503452b9a6e005228fc62d1fed13f62238a54897f12fc4a694208627179c8a541b5836a0c4c4504227a63e089c27e43ff8792147c86743d58a7e2ad41ff859b07aa2ae42b48ab70ba642949d187bb1d6e11cc82b82390d3215e42bd817b0c023abc74d83f901ce00221ffc3d51572041475a43d587aa2abc1ff89cb09862aac24484eb0c763acc5b58399056e0614227852b0b6336049a343ff87fe104e0888aa887ff116c24483d587aa28dc29543d58b620f54343848307fe2fdc756801511da3fb420943ff87aa2aac2418aa9088e16c4558859b0cbe0ffc16984128cbf1a1ca018ab51b622a9a1eacaaf07aa2aaa2d8c5b30a7d104e5488413156d14fe2f78eb68a5729ec4988e231555104e1348a6304b23a821ffc01515210f5675b83ff08260f521ffc3d50a1242f428243d589d63aca125c3790b6106d61fa83c10f5d014e1b7947c801f1b0c394847707fe003c0294069831a24c202fca69152e0964573400d802a0a8402f800d0cce0054322947f00d2331485840698c4e29249cd400d998a0054150805f0c8a) (ReplayFast.packedGroup 6 0x3c4474d81710336004637186e10d4a1abc94d86c9012e49c478a83bf08060e3a005c183049a0db400581211e16015c008815100ba0efc1eb8de9007601bc35e8d6680df4a6c06a911680bb002c34d80568023015c005888d00220f5ca334011911a241c008824d073e002a008cde9002203f4743824d06da060c94d86a30d5e03540908f0b0076002c02b8401111a10fc1df88c5012d004678a8de9049a0db40c1929b0d461b9c06a81211e1600ec02e8115009a3b5448b8543037e06f404980111181015e0908f0b001609341b6805d111a3c3c02b80fb0f1e359c1cf8f1501c60454023804d00de37a2071c1211e16223402b878f1ace00dc787824d06da060c0a880e31bd24a6c06a83c5222d038e02b80fb216e3c4c787800b0306059c0b18e87095e125c49c4057801609341cf8e4300ae3c3a037ced50a86226202bc1211e16002c12681830d7a0e346b38f0d07f6437c005824d071a3c3402b84771e26002c126838d1e1a0fec0908f0b0d7a359c01b8f15010e0db403786a10e524a7c2b48fc50d2a3c2474d80e30be63c0a037cd67030601ba090c00b072e0932058c0e5030600cc94d86a30d4e1abc372809723ce4fec1df83b480e3359c0c18fc880173c44446890700e23c2c74d80e5049a0db40c180050d561c3c090811f00163c4c28788648017002c058411f911a0efc1e494671bd1002e02e8e1303063c2c00286a10e520934245800b2762266448f8f0d2936447a005c05d02da060c78580050d561c3c35386e501ca09341b680b5111a047c09d8de926f2519c00592bb077e26340cf89b108560ac42ed80b68277060c00286ab0e1e1a8c35780e506da05640a98f0d1d0e103c0c085048017064402e81831e160014354869301ca093405a888d008e4de4a338115184a07ec95d83bf01fe3a1c13b904b001605548468f01016e3c0c2fe823504c1047e0c180050d461c8435086cf0d8600dc02a824d06da01744468d29123a1f8c4918ee51bd2011ca338115184a0efc07b8e87023e04ec321823324fd04860c180711e160014355870f0d4e1b9435086cf0d86019474d80e5049a0db402e81511dca37a40b18e87010605ac0cd850f1e2644a47218121255606644c9926124fd01c674d818304ae01c472180fb216e3c4c287893a80e309341c38f0d073a359c072836d0306000423b8f1300e20e64249816d02a21b4495581471d0d095e12683871e1a0e746b3804f1d3603941b6805d111a045461280f701fe03ec7438e251c86000423b8f130732124c12b86d10276054c6f4914907b2453212bcd67030601c2119c71d05f20eb4450831f063a1a3c29884490ff209cc928419981ca060c4468d6700aa00dc00281990d421a9c16986e50336106435b823304ae09bc78143238b8a083c78a424d80ba1222100c0ff05fa404c1b34139802e013c09c87d082df05bc1c48f1682730bf46ce8276816344a4721405d81623c4422d888d08de119c785813904020efc483800b849a060c01b80050d461c8402e831d06463c3417a82f907263c3c78a808f0016150c78b8ed51e3e1624826413981623c441be83bf02710df60588f1108de3c2c126845b0306223403d8d67006e0014351872100ba0c7478682f905ef402c787424d911a0dbc1be8f0d00ee359a100c46f1e1602c4788845b030608041b6841b1e1a0bdc09c846d1ace00dc126800488db2234874413988de3c2c44683c91bd2011ca338e9b02a2058c7438139200a359a09cc16b01ca060c00286a10d4e1b3c372819b0a1e3c4c89481391c85106e242836d08de3c2c22d8183072a0e4c6b38f15006e0014351872108360f0442f441b8306262c19185a91311080605882011e21093696a86a28403060c20d40b18162119c2368201049a459a058c0b10d37223434d420183060e64100469b880210fa126c69b225d02c61df845b08de3c2c35e8d67111a3a6c06e824d0f2e02c4938479781ba093401b818300d61a8c390805d063a3c3417a90fc849b00dc0c1836d071a01ac78686a30e420172100cbd71e2503661e486b10f2e03640fd82011daa093478b4183911a060c483d0e91acd213e44690048d6b0f2435a418380ca5204483818300ca213a483c0651d8a520247dc05502e20fe488686a5210923160a98e9a91870f246378c84911b44fc78b406d806e0bdc03643b59d0e0ed47874159a5361a8c39086a10e5200cc1fb83c91dca44f49d8842700ba055c0ac85df016d21c61c9830506c5217e97d8f0e849b0934780484fa20a52023d3c62b0bb61eaa335d06123aa417222cc5310152469420b84588b4f1cc441387c7056e138c3d340b58b4e50f405a41a78b66069a320c64105724b0a2cac299131d0f46344906c816b169c1e890d90b2a357c05a85eb10be19ac65a88c30042213a42fc66b07a2169c86c8d5f016a165465a8243118519ae2d390d9040a357a12ec66b04ba2242417c5ef1f1916562ca8d5e90130a7ca4d80148b2b43641e8885f137d0f462d38595101220bc4388ca507a2317a438c595101217ac59d85a6909f26e45ee8b3c905f169c0828ca50bd62cea404c03d0b4d1fde13c810e8f4f00843fb45959abe26fc2d390d9096a490c39881070c8e4cb414d81c1094615341d88b9e8b2316442ca8411218d1d7e12a90f0867f36740db41a78bce191c0d393950a6a))) (q (q (ReplayFast.packedGroup 6 0x50c402781cb06b204520a9c011054e0164246801504d209040cf8cc52176068c0758219042a07d407e8201044e06f405d85f52836044413e886728d209c48ea888518b21a34769842f02a5089e11384db2539089e113801d22c6384a113ce6f222108064b0871f191a293a0dec59b041e32f44b0871e802300541208cc5217601640d180bb04d217d410a821901a6067c13c941b050a0a0414182a3037a0804107802112c24b3c38f8c8d161a2e441b28d7307020042100ced328363a5c77f8dbf1d0200d43e541bf885e2ae20dec5c5258e153c2e189950c4d068e1678fd2833f090485d80f3224238d49ac411f8566047a0cdc5b3266906666db877f0f421df47ef85db24061e8c91480132426180a0c1d2db06f506062d193a282e3345451a416f9d8e3afc1b98d5a82b31f5ca10415582aa12144a2415582aa26848e2815882db008412f415982aa12044db4155890224ec3188155020a193c3d98fdf02b2508419b897f133e136c2f39395145626720acc10502b247143fd899f0c62193c3d98fdf24ea1eec34c87b520e21dfc9698075220622449f1825d1802108c0d184f10c0905ae9ba886682b318c4082864f0f663f7ca10899a82ab107c2608105268201d4275899e82a725ec50a818d235a2f8209dca5b14820ea450f41399d2614e475a41218a6e159208fc4c90bca1c2208cc02b174103b68a693431ca1038e0f980a481b3137c2f5845881af13ac3d440d58c7613aca0240b3830e51e2058c1f3058a0aa204cc5e7036200f45a8861e812f09ec413407da5ce02ac979870280ef105c41c40758ba60462038c6330e9a15ba037c4d7233501ae830827680bb3474002405784b20abc16981fb04ee09a40dc8d2b0419012e8e78f19121212b2008cf290ad63eda007c5690bdd002e4318398800b002c007804b00ba0014785804f08de0bf43e88d2309ae179c1f6400580ae223400590e91ace012c6f4803301aa14240c180051e22148474d8f1302e201ac78783fd05f20f140378e8700ea067c00880710e7500461698f0f00220eac249946902fe3c2416c82671e0501d60c186e300e31a9488d406f82a6161a035c0051e22003c201888d21d2359c035837f10e23c52035c05d030624c2002c05d001e22348748d67000a0fd417b405d80ae22348748d67009637a401980d5001e060c1b6838d070e01ac7888f0b0d4a036478191151e2d015e0258de9001e22348748d67030607ec02b8f1100ba0db41c390b507923c2a02ec05d1e1e402c007405d80ae3c440fd888d001600448748d67009637a4019800f0a120fd404c800506da0e047858f1508de080409c4057911a002c0078403071a511c402404b911a002c008937928ce17ac02588051e21012e005888d0022519c26b9379001e105c025848108de5252025c00b111a0044a3384d726f243a46b3804b1e1600141fc8f130a461492025c04b0022011c00782fd070e04e458c82010689012e005888d0022519c9bc85eb001e43a46b38183211a086c02e8f031e02201478993251e220fe474d800511f63c2c1c0846f00a23c52007c88d001643a46b385091e1a012c0078f1106b60fdc07080051e1611bc02b83bf084a01c43a5405d8a3a148c87d4057800a3c2c0708011001614240c1888d2292348c6f482ff25363c3c35583c32869003e025800f1e1600440768de908de013c00585211e263a6c293818306a6309408a83d31d0e4c0c7878153092e2482007c00b1d3614847898171111a43a46b380dd1646012c786805b0a12060c1b9803700d61a8435386a5001e1b94721819f220e1fd478482bb0d75012e786888d001643a46b3818300963c441cb8521073e3a6c7858b231e2a03748a285690bde3f12025c00b09020044709836d111a43a46b3850907ee03840028f0b009e0e6c78a80710e96109421483bf1e060d2478b8247257609aa002c011001614240c1811f000a43043d74011801614240c18151002237a402381631d363a1c0b5804b1e16015c78880e503361b8c3528005109e359a02bc04b1e1600446f48e9b02c63a1c0b5800b02a214240c1888d0d7a359c01b80dd03361b8c352806b06da49c4201843d07ca2012025c0111bd23a6c0b18e8702d6011c0a8800b111a015c1f0806f009601d46b3404b8a12060c06e819b0dc61b94352804b1daa475c7818e691009012e02583e10aee086c1138f031e022c8c0594057802237a474d81631d0e05ac0a8800b0a12060c78880e503361b8c352805720d6359c1ad908480af223402b807d1acd015e0088de91d36058c743816b001614240c181511e2203940cd86e30d4a421417e80111bd23c44023808906da0e0478a846f00a208040b780308023002c0a8850900223c2c02b8d671d360174743808b00ee3c4404b836d06b60bf45e58dc6812f03540c1929b01621a9c78986e5118d01de74d80571ace03540088f0b001605442848183111a11bc1cb8521100a3c4c1ef817100de0d0c0cd8f0d0a82155c371843d1e2a041439b84071f8a092a037c38524010176048800b09b24b4202bc01120d63c2a008c01101ae3a6a008c1510016142444680571c86004435e807700f63c44786836d07ee230a008c03b062205442848183111a359c7728f111d360044a3b405780760c4400581510a12060c44680fb216e3c4c3c78d671dca) (ReplayFast.packedGroup 6 0x30f20e8c1bf1546072c53a82af02222b645648b49098a0a6c62d8b1283970a6c589828705362c4c010811115b22c140e588431591072e582829b1626008431891730f6a1dfc8388b0f01822d620dfc1bb162606fc345801509022b644a18ae7088e3f743d9875b0396008414c920b0dd646249d69105056e15fc34f84e30cf9072e3188869151a090c08e86c5160a11ec579817709c643848c241bf9286068c0ddc4870029068e58989dd03762b648b987b50efe068c582827f00422c3c06092d3237206e49058aa283772c4c4ee81bb160a09fc07b87bd0eee2b9c9c08afd037b120400841bb962645cc0dbc28714ea06dc0e281cd0c52277443487b7023e2b242f3833b10ce1c0c01683b10ac5068e4ee84c7050e041458e8a191fc1067e573815315b206ec75887d90f6e068c0cb8afd1fba067a0a9c2d304f22b9c0878153162506ee27181a3031a277457384f31afe2bca0d1cae70572068c57e84eb034b1a5c30e90868347068c579844b09e6421a0d1c2d304f2068c0d284fb24c506960d18ae7023a09e4266804b05a635fc56c8e2f02a60a820d1cae713ba490438987150ea21edc9328fdd15b2067e2418b1282a705cc55181530e9e060e7ef92be82a705cc551811d0572426c57e86870c7a18b493289dd177617440a98b050bd2179c53a8ac9055e31320b9cae7002a121c25f8afc82a74f744658ac880af015c3344069857246ca02bc29b090e003200dc173001a01a4209893102e6005454885ff00362abc0cb917d1555006e00d81530372015c55b8ab1002a2a440b985ff241a2acc3228a7b0c7a1a1c334859b211e2ad20b9cab702a606e402b8ab100d2006c41e864702220a6c55481d1021a041c55990a9088a263c6bd8aa7098a1f8455a4153956e006c996815314c605cc5538057156229ec00a8a9100d22ad495f87d720e226bc3988a0e82e7054c531805700d2006c9968a7b0c7a005454885ff1562212c0f5933b1569054e00d932d14f6005454882af042504f6157864080af006c02b932d001a09dc02bc01b00d2044400a8a91027a072453180570b36156455b8bbb016a1e9202bc83d038a01a40a980c7002a2a440e48a6302222aa46468aa7098a015c55b41538412006a09ec0690c5a104a034c9cb003601a410483d480d300540348a908037005455c81530036298c55b81a30279054e55c828703a904f62ef93a2827317545ac41198f1a4f32081c0e707f20b7a07bc021214903b6323829b131d03ae14d80df890628dc2ba865481a714cc46d40959dee48da01ac7510ff100ce2eb922e8023076c008811309190046075929300220054a568033023200d413a8095187e043c7428ea11afa392c0978944812b03aca5680330232045401a8275198a005485485c30bde316404a802f269e294464691e31b3629c454f80571615025607580330232045466294ad215231642e18279006a09d4949801110ce36740d680d3047a3b746104035998a005404a90a9175900ce07594ad006609dc02c809526ea475401a409584ee016413c8102806b00cc13b805904f203aca569293002233144338bcd184a0a04731803527d217141078e6f012a08c433b85eb2499025602c8283184a4a4c04a80a104e22b2a050c0ed01420ebc1674095877e3ee4138823b128900ce0fd80eb295a124c9498011198a09d40e481c10b8a083c6c78f4301be067c8258e070066054c4338031184a400c07b8e931cba05cc09e86d10d6604e404a4153841e17140758cc5005a054c0c1419f84ea3d0c66282a505563cd407e8235006219ac00281a503de1bc484a81d70ad220ba075c01501d6016413a819f0c9206f42cd85c502ee06fc0e581bb16262a9457a8adb0ff218b425c87550eae1a645888ff50fe629dc0d88aca839714d4739889d145106fe07581bd0b8a067c5978058837b03ac02c819f198a06f48ea937510ce12320dec0eb00b2067c3248cc50c4a123413e8451273906ee5568ab9213e2aa20d1cab710562a420cfc0eb00b209e413a8103a52625c401ac0110206083c2e18015033e00d458489bd160100d600a80110b86040c107819f018217bc319864f0f6a1ecc8388fdf1dfe00d49dd8ab4806b18cc32787bb0f0e3d646df8f2d046e00d43dc85a10ffd067e2f78a1113f207ec77f8dbf1e5a00e437481ba8207170c2a08177161a2ae458985ef0b4a3d6477f8dbf1e5a08dc60640eb8206076c13b80eb035a060c0e48a0c8307005461f85c5041e397408780628207040c246846f033e4c8c2e1827701d606b40ed9293141a0724107823d03062cda0cfc1db04ee03ac0d6804d198a294432486c710ce15d45e885350b0a083c7c641038206441c2a9410385160a3428d40eb83b63962069c5c5041e439c79a8f431c0e040c1914011998a0054a0d8269217609040088277009a088410a81c903820a9415581790b8a083c16780fd033e381c06980311f0a0bd407581a328d2054408883431ede36bc1bd86170d6a427c61341a384ee013466281c101fa054e911882e81d70aac07e8277038201348b18e3d1ffa3962008c275002a09a466290bb048201640d180eb0022489c10785c5054a0a0414282ab0176067ca0d822f01fa17d42468111022651a434e914f18b206fa008c059002a09a46628219042a07d400882a701fa054c2e292c70b86)) (q (ReplayFast.packedGroup 6 0x9ae9e9803c84cf32ec64981b1270909865b3824316c109760d692f92041095e1248d750455093605d90b88497515c30c93d6848f156c8fa424184620ad4114423d922a1de4919423783ee372211ac90100d233da119c4e9020a18a485287b5046623c411a82b3187a1764855423596be2da2119c60909d6139c8758c33199508be7368da5025e3b02113c485041107f6a1f8268836f06dc48c89470322253a0dbc9691656278a0d5c343003e23b476c40d7831e035a0bac62b2105040e2dc887e81ab13145b9407583924cb2034c5d3020a4294318811b24761eec7be905708e608e426486990206180200fc069036e03540ba81ab00ea24f400f89410a6214fc01e41b782ea01a408880b481ab05d40b98075127a16ac2d4801b128a035424280b481ab05cc03a893d02ea24ec2ed8069003e24dc06a81b682eb05d40d58075127a01a434388ca82eb01d449e89410a6206ac0b985db00d225142d4863101b205d40fe892a835705cc499822f128208cc49d81ab0906007c03a893d0bb618ac3848781126a3e941134233926e007c03a893d126627bc0ac41ab835608be03a893d02e6176c034801f0c5625142d490a50f6a1de426281b7822224d20d5c4c5090624d2034c173035624ec03a893d0bb6007c03489350f16035449b41ab80ea24f40b980690f1624d400f81ab128a121c2a2801a835701d449e85db003e16a461e4069922e01d449e862b0fd2055400d8015125e01a42d6827f214a1eec3db878702e6176ca4786c1089e24dc4a5893f26ea47544334069928a055400a892f122e01d449e81730bb6006c31587c3090624ea00fc1ab003e055449a401f80ea24f40db822f128a007c49788090465007e00f81b7045e25140348936803f06dc03a893d003e08ce49f859d02e5007e0db822f128a166c0d587e9101224bc15882af122e24ac00f829b1375007e0db822f128a202449782af12560ac448b81ab090e1cc400f422f80ea05b449e41b780ea24f40db89450c6246fc0db894500ea24f412f822f12560abc49782990f8108be0db89450bd601d449e817317ba25020dbc937036e24bc22d81ab0cde19b403a893d00d2255c8c987730fae08bc243893a845f19bc27582d680d30abc49582b1122e01d43f481f7127601a44968647265a35ec0cf41b790120a7c49f8075127a09dc0dc84cb128106ae0d5801b00ea24f42d58172835701d449e801b002a24bc1588917022224d418c866f0cda06ac0dc854b0f0a1d5c03a893d0632118a0d5c075127a006c00a892f0562245c0d58111126a0c64157892b0cde4cb439889412542112449c41ab802a24bc157892b0562245c00d866f00ea24f44a285ad0b4e429449c90a1126d01d60db81ab00ea005449782b1055e245c49584d90bd2466c00841b7835601d40b981b7128a0a1c49582af125e1a2c4a08105107506de2438074835708bc49b81b7128a01d40b981ab126617745ae8481126906ae49b81b7128a18d403a8173045e179c26b9395066624fc08281aa845f06dc4a28173050e005452c811b128106de0db893300ea1a1c1ab8074836f01d40b98937036e24d427e8227890e006a0dbc48300eb01d40db82270b721222113c227045e06c401e422f82e608bc2e98940845f245c0db89350c5a02d449d822f125e509415892fd126d08be11381b700ea1a2414f8669091218846ee4227927635ac0db80b50b8224da110c10d1fc906de49b893b0222245c261817300ea121400d893b0842170203ac94522e61ed403a893b128a18a41438111122e24ac619894080eb251449d80b500ea35ac318902709d624da03ac5e7128a24ec0b9807500364e54199893f020a06da03ac5af084201d44a041b78c6243fc273893909a206ae5158940833f0a6c52b416f86a205ba0b9c1531546045c0cf8a8c82a7054c589801502e6121456c411782a62c4c08b8015149a146208bcaa315ce045c57e81ab13ba064415881b715e6088416e91fb0e2108860a98b130c8e0a6c43482b70522074615282a704ee06b490d814d009a488a0dbc11715fa064415891970ee61dec3b1871b2166461c16e41ab822e2bf40a98b130c8e0a6c434811104ee2b6405a8943021a041c0cb91bb188a26443a881ab0ee6488c8cb8af282a719340db80f70f6a1d44573811715fa39c456c811102a506de5738a8d044207441218b05020a044431881b70c9d088608b8afd1f9a2a8a0e8cad9022e2bf407a8ae6822f045c0e84219998a45ba10ac0db23cd08061b688dc837f0abc0df41238d16048a0f7c53d2471076e29a837083af174c1e341d586da2cda0d9cbe70365072e733826c837f177c8b2418b8ba6062a0d1ccc51d49048e05c8834822f250c08b81230345054e0d189428247045c323829b090628dc2ba8986822f06fc55181cb02222b644a18153151a048c5898ae70c76111c0ea874f1fbe1d6c0eb8af309e61a0423d82b7022e512c2d841d783aa1d3c7ef8ae70c7646820eac1231626044456c848700362b9c223868708c23d5c18c8ac920da2c12091c11118aa06fc551894302222b640a98a8d213e2bcc07b87b50ea2008457384470ffa2b2421981230622222c0eb41cb8396074654681bf1546067e0cf8942839707440e5811115b20a6c58981d509722bcc0ebc20301322c120eac021037e2a8c53a82af1432) (q (ReplayFast.packedGroup 6 0x20c043808522b6064436986db0e0a1c64778802b00ea24047b98902805704b416e4019813e006401580770136218404f8087010a172c3cd878d0dba1f6c95f80a1101e02960418081056213240b040a190de027c46888890d0e133496e80ea81370ad405085d30552026c40b40a19046234c8ad915111c501de0158019122601dc46c886f0142027c0438085104a243415884c9099a3dcc96e891081431a1c4864077813e0ad403b88250137021c04282b122b61b6436e878d024901de2eb88d8805700640dd88b5114622dc0dd809f102613242eb886f010e020404285cb05521e6445887450d0e13341e683cf25ba107445e4019837620dc43784d1013e17ac8cd80190c4a115c22a844f01de00ac48588f509d618ec16c402b816a021c04285cb0f1a1f6c01582b1103e508440d402b810e02142e5876f0ba61f4c7b987ab056e18b45e68ee711c1006643784d10bd6466c04380850136006403b860b0c2618e431e885d03b600ac18591d5016a225c8c7889a8057026c00c80770c7a18e442e81db0c5e184c305886f09a217ac8cd807f010e021407782ff016a463c0d3401990de06ec03f8083010200ac00c802d029a076499791a90142029203bc09b09c621bc26885eb233601fc043808500ee02d418582f704f62f3425382a3261e3cea185c4d107620cac93e8a0080ef027c043808505b2209448689131a9603bc15881910dba3dcc3bd891100ee145a16cc087010a0c343c985ca813721bc268809f0bd6466c98184ab095a0ec40a580ef05b20c2c04d830d9046242c8ad91c10da50c2e268886f0bd6466c98184ab076203bc03f80850c16184c31786390c7a21740ed82ff016a0cb40d3c86f013e01fc411890b112e456c0d386dd218a243a16cc4d1013e21bc2f5919b260612ac1d880ef00fe021c16c862f0c7218f433d885d03b60bfc05a87d31046242c0c8904f22b50bfe17b948c83b721bc04f807f05622044996804d215103be437809f00fe021c0428825121a244c6a582b109861b647b9878d1222173c07781da85b31344256814b095621bc2f5919b0136242c27588f481370ec426885eb00fe021c04285d30b96449c83882b70f422f3405382d9066a026c1f88615082e07cc985860685b321bc2f5919b014e020416c804f07e10b6620b93d50c0e0b646f142f7814e17ac2688485009a0cf423f8bbc8577465408681f51ca24ea204fc86f03760aec04f42df8572020c0438ef121463bd2096c2b9111d027e04f803c824f02040428913037e22d2092c5cd0c1a19c2079c64522b9029614d8dda813f049404f80a3827e312a04fc12518960494a4e80a30102021404f82a30cca37b204fd3d3013e02ec06781a2813f050c05182ff024a027c445804f22c5027e03f8143014a049c26f949d1dc20f4c2008701013e03cc443927b009a4e345c092b309524a9c9a3812d0cb20b5ea44801e824f3b840438081010a493c6f881f32112386a092c0a305ae04940408087010a37c48638e1a824b028c09282ff028604fc05e80870102377c09383991ba238645eb812f21d234e216bc2ff07720c341dd830b268e2ce415382ff05be0bdc16b42ff8146134c0a381688147058c051833b01520bfc47e832309e623ba17fc08705fe233c94488d28677020c043890d120a3bc43b387690f1a1f7415382ab056e086c87b94a503b7076c42e40a382c6028c05484d300fe2e3c926827b08aa4d1c398432381062344485890d288a23f217bc4c105fe0bdc45b42ff810e020470f82a90e7e1c146d042f78106241444d88b911f10b7e04380851162242c48685cb0f1a1f6c95f8893028e191c4aa42d7810e23644699289028e233a15dc083010e021415d8bbb05ae087c16f81631d190b7e343940305be4ef417b42df8d0e500c97d8bbb043e202c041808505ee129c93b8e8b010a020c7448487010602149cb8e8f06de0b7a17bc687251a121c9cb42df917a22ea16bc6872806202c043808105ae121c241834311da384216bd23d0d0e500c0a393bd285a4a3215dc1bb02222eec2e884870576006c4168841108a20dc15784c506950aee343906d1196021c040808510f622cc488890f037e1bd42e541bb857606ec43742bb90de00542428851108a12fc42442b58986130440b42a9810e02040428e1f2302172a146d0a90b790096012802d1a3651820f6c1ed161a067c0f68b0d265a191c14d81c5130907b61548a7103da03dc3df871b055e0a3415b82b505b50a360f6828d02ee06e407b87b50dee0a940f58791022d0ad612c811685530a1c146cb01161217ec07b41ed8dda2a7a011c1ed0486008c2f181fb0a820a34905829903721bec84c86b914624714522428d82220a320f6c28d00461934a1e827f01ee1efc38d89c9002205544ea81fb165a07b2146c28d048607ec2a0920b28a6235c8e1428d84be008c14682af1392193412f828d055e1a340108541293a353a146c021016a178c61e402382a209fc2f1828d056600840dc8c3d02a2130c9059425153603dc3df871b004605ca146c15104fe008415985e324a6130c85287b50efe4b4c57d428b85924762033c0670035062e31e818a81e703cc21d85eb12e50a0e1508eb504de09fc4924281951616f213dd34300610976662825d006109ce1bd801a84df258c42d426d8f6e03da0fec0e903f9) (ReplayFast.packedGroup 6 0x13c018407980f600a4016801d060e01e418490a90c8e0da406682a7091a3164088814e80f301ec183801d005a00a403c8189061242a496d815b06f50626142830880f701ec0c2c29b0021057e062886680f743f40af807b017a0d8a0afc36706f6351c80985730b0230c497791352645056e323857d0b8504ee6b88256825f09dc6b482a4825b04b40c7818d180904b64af81911349049e55f831b159d04067fc8a6a81b71a24936926f1cfa188406d82f305de099415b8101024e121c83e933302e6007c26e859d01d5049e37e93330402006a080c6891cfa422c9378100824b03ac00f4101a40e007a075ca8915c62be408e869709d6187482940dba4de20ba050c21d11ad027e9998b290b85026e5688c5d083e32aa043d0e301033cbc34580150b1a10e42188b5320a20bc201dccc508ce120401d8cf10076138c19b848102222a2c26784ab030a02041d883b3060a4cfc04382750136443c2da867317ea09bc74288be813717bc704866302e1021e240803b099e138c25580810e6a2a2c1d893b702220e9c2708b0d0a66171c3cc877713e50206267803b09c612ac1d38481021604445458d9d08d613849db873504ee020458685330136171c4b5809f22d500ee08581131fca0cdc2408111151602840c2803b1b3a138431382770bde192c04d828503fa09bc7428ea880770cdc240810b014206140898fe5003e04445458541010e11ac34884e123a20e4c1d185ef061e0ecc06d803b1b7a388473f809b025e05c474282691c59036e240850322660a9a043c33709020614267801f02222a2c2a082750076021c187835d0015021e24090cd0766021c282403b85ea133c240836d08b612ac6968f6d07620c149db933f1eee381401d83210e461ac43a580eb1f062e2c1fb80db0792321492e842481d70e846c640a1866e1204088936f02263f94545839901423674235869109c20eec9db85ef0c4e51ec7df8d310c5e3f0c09d925b05662e2a050c111151600bc506409f82222a2c240826f1d0a09a4693409b85320054227922d23ee192c089810b0715021e00f90d5030a42f4a44408580320662041c62d221100d601a89c10ee645a2040d31309024d5a03fcf2b161901de2778472805718c40c484f12345006603b807f0056234c00c87b50e82020407588e48033027c00c40818e82020c03b807f0056234c2f0808701021204464831707961074489408380ee01fc01588d30032026c082890b0a26239485287b50daa456c0888822805701dc00c809b05a600ac087407f80ee006404d82d3021e00ac489801901360b4c0878083010a03dc3da80810dee06fc43e8763010e01fc4118205014101fe00c809b05a6043c04180f70f6a020436a82b1100e06340ad40778032026c169810f00ee243c07b87b50dee049c143887c80ef006404d82d3021e01dc136879480ef006404d82d3021e01dc092801901360b4c087810110ba01fc0418087010a244446c81770bae03dc2e687b50c321d8c7f4890521c24fa2092c01901360b4c087810110ba020c043891101ee1ed43b193e9024a241425088f8824b006403f809908ae115419f4101810e02142e740ef8ba61de204dc0190136027e81f86310031026e41b87b520e2026c04f90f681d7021c04085e12321027e3da87630f6e006400a828702ee06e40e2809f120a03ac4868881003218a4489803d18662092075c881003218a404288f311b20844a418824813f0064041808722a64d4447384811219026e3da9071010e02142e5886080ef006404380851f4e03da015c0f722be458200cc1bb106e00ac00c80770fda0634158886f0106020404d8879090621cc43b84c7088e117c36b815e8137006403b87ed0056456c36e877b270221da03bc02b00ee06343f3407780560ac44378083010201dc8ad815f10a2131c07540778db61c6403b8831248200aa03bc02b05620064437809f037601fc0418081010a191c0b98259037e09a437c871705b60adc14d8e9105260a440e881008057027c407401980560064041808700ee23f404d86d30e0a1284477409b805601dc00c809b11fa12f40dd88b10562020c040815f031a2002075c483108902960c6801e80ef21bc343809b0032020c043808500ee1e643b480eb014a03bc25e84a1024a0ac46da8f730ba62442092c1bb115503be00c81bb010e0214457890105623dcc25a84c90a4a233a052c019013621bc34380770f361b740dd80ef115e02941ab88ce81df006404d886f00ee1e643b480eb0ede06ec0418087097a454c24f860f0906229c47382b10ba61eaa03bc86f0032020c043808500ee03ac2e589050906454c47340eb8106021c050c903094223d203bc087010a1c1403b80a10b9643da050c019037622d4481890f056212f43d3891280ef1c144378687003206ec2f48077116a240c48982b1097a19e41ab84d511a6239431694a880ef21bc04380850b9e01da04dc09f010e021404d87670f1a208c2e588248137006404f881d0106021c250881a8057006404f81bb0106021c0158813103a3bc416f876710221e34437809f00ea20848b08822805700640dd8083010e00ac15888af1de21d9c3c688b510de06ec043808522c2173c459807783362172015c4c3003206ec0418087010200ac4578ef10ed61b740af818f0fe100ae261801910de))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c15b81910a22030a0c8d425073218ac3e78eb30bb6259a080c05915d903be315817315322a0c4548aee80df076457a806f002a014400d805913a62bb454c8acf1a022a0c00f818d0632401c92040d597822baa041c10115e501be00f929300b201bc028801b0906089c1cc80d51b1a4b7c2d5896680df4a4c03780510106035608581288107089c2bf406f909a01642df86450f05016604181c90bd2492403789611516303c235812100a2044c0d084691a3625d402c865d242101be0b980830392076406d80d500de34dc6cf859b0b7225e46568b0d19fe18b407785d314461e840f5875f0c0501be04180d50bd2064403780b5002a014400d80db15322a0c5759425057220320c8c01500a247c206ac0830402064400d8051002a07f40ed80d5159d07f62cd85a5266a2bba06ac62d01b61de43eb808303de066c06a8c73172a004c5f140d58c5a107418a80d50e86095404882ac83df076457a419183b6064456741db8ba6177463a4191810608040ec80db0c5a1c243a981910b7229046f98cce832317a46b78311092a1172041c1d915ea07f406d85b9090a020c9ca8a33277202d40c8862d159d064656e87790fae0644a108cea832318fc575408383fa121406d8191010628fc0f78cab1be633320c8c1db1e35020e0fe848501b6020c4f88a05152a37cc5fc4083820207f4242820101b6020c5a18a1718ba177c6208190810704040fe80db13a617742428acf01061c6c0c8c485159e18b42dc8b21269a0b8c0c88959053628dc4d242019a9231742648a2083fb036c0fbc01500a205cc5418a9902024e4a0f8c481035507be4668b7083c3120402841d983b209fc07b8631236e2bc20ecc0db03560db40f088ff147208d467a40db83de2bb40ec80db15e9079e3c0817a83b3274c158827f03ce09dc4e181d91811079e13f80f713a60ac414c8631236e302206dc0db15320ac44e940db83de00544e9829f1012079c2428e3d2066196c06d41ef83de07844e982b115ea4aec14f8a9883df274c0f3c2b314d507860bb828703b7071450641d981ee1ed43bf810503724b4c0ec8a3905620ffc60341d98cda03dc3d98fdf0f6a41c414381c5277635749f481ec83ab4b142de8f8c83a300ec02841bf81b2080a0ddcb0715b606de18d8aca806b139c01a41af998a09dc96690b1009a028480841ab802a014408741a78892139c24c873282f71e543ec91b481cf0c0c5ff40df86620fa2061c761243902fe05f80c30a0901ce0f88d6080e343fc0bd85df03024e7c11c825b07f201cc16040398b3a14bc2ed827901ee01c487f818121322b143dd80390f0e1a6484a8f41273e0fdc07380de83331a1c104828882430cbc090418f838625220c4c4d7068106160bb805104ea000a0b3d413249501ce385807280d3179c67c4019803201a20adc0191fe1053e00c91fe81bf006479240c580321ada039c0190d7d014e00c9066800709dc29a8003198a1924029807306be2eac6ce407383c216d429a80731a5d014e2da853504ee33143248c31256a0d7c6ce40038b6a0e1c00183390c9214d40f782770aba2eac9c7400384ee16d400180c500a6101c29a804480a714d42da80031a821ec47bc81ef018a014c1d240038b6a000c9ca92fb1efe037c7c28535070e157c7b7867307820a2456540df8b6a4e541b685350a820e441c28d8f27ee280c7b7931f1132381a001c0c5000614d40bb85b503de35047bc81e100e6014e2da87b11b1e0e5c2ae8f8500a63dfc206865e80a70fdc1b68569253e0bec39587390d5e0cdc2da85350c922eac78e84750112124c70383ab11ee024c10a40038b6a031429a939506c20d7c2c5838d000a3e141b6854104f20e1c1ca855f1ede363c2e883b7006e03847bf805305f20f04852831f0f761c94393869920ea1aac0018602818b16d47c6407b820e2642028c007003501163248d412802163a003c185000d0096137817700f1001e012800700f61f9413b804d004a001c03d881500a22c940b380c5008a50741f7404584ee01ec0128007102a014459280df009a059c06280a9049a011206fc04d02ce10ec062c529100a43ec8ed4051818a053c028807b029e037c04884d902d20444762848d01da07dc0d5414fa83a037e0628045802a5094022805180f60094003881521120142022c007004a01ec06f804480a301ec0128007102a09dc402855903aa28dc6978050818b0094003807b102a02ec06780c5049a2014a23843d004a001c03d88150a520d5c6e484830089031606780bb004a001c03d88150882033c05d8025000e01ec40a8805288e10f4012800700f62054294906d01da01162e2820f008901eea2f8276808b3dbc86b8f78804b009402281850a6a19249f4830308d239cc6628bca808b009432483031b8d0096012819f22710096022807b004a44e4003829b146e308407d8dac80f7170c2ad932c80f309bc027c1b700462492012c46f009e01e4324932303be331413b943700f600940f382470aaa28dc2fc407b83be1924a1b848d004b50c4012407980f20a4c323913880f344e4323829520ba4cb2028c021068d001e0038078809f0a6c246400785fa01ec003804f01fa4daa003c0072396104417e80c506cd001e17e8cc51a8e004499681af000e014203dc2fd0022331414d80750a9a346c8ce404f998a) (ReplayFast.packedGroup 6 0x136c1988e67003a4e543258d3b08d601840e692a70e05006600e80490032043a024c049272a044402780a7009a235c240801d00d20a8403c81791d0a3a82034c155090201249ca811100ca18ac0278195003a01a2053c049272a013c0ca81110902055400e8bad00320194315806980aa01a44f3904901371dcc4f9406984c2254464192fd16f5015633789df0566098406b8b7a803301249ca804f090204440aa801d06da041412f90a50f661edc7ef80190cde2d54a10809a8033041485287bd0d9618c40ca865119a227dc5c9933d023a04cc02a80691a0a006452140698a1a11ca032cd0719be294c5ad80d6809f120419884db0bd6186c879404980920e7c02783b1245a16f4030c11102160cfc01d404f89b601842de404989020cc4916801d0222044c085857b258a0a0c30d8331022648b4085857b09b6044400e804b0902065496280290c52429412f87b514de2bdc9d789d6805317bc7b5402595d2097c570401d803a10cc01280290092013c916844f090a0e7c0888113021642a403c92c50bde3b4a027c11100920094037801d086600940148111009201e40858113073e119c0278cc52151013e1cc92c501da2842024c01d009209d4198839f2619012600e839f036500a6012801d085a10d419881130216482c14c80290f8a0e7c2bd4029839e1bec013828b27a2430c1754025803a10cc24286ed0d1a444a00ec01d0bd6315c01f8331004a01941d284850501009600e85eb18ae029c26d83311cce042c23390a8803b009400e8481090a113c916846b0222482c089810b04d201e485485ef0b7a00a2012c01d090a113c916804d04ea042c85485ef03aa20e46ce401d803a136c012806900c20ef405e804f00920444055404f8bce1f1419884db062604244414025803a013c24280d9066200940479019074a16f49b3886681bf514c905829921ce4c8a012c01d01b2037c0128101020603e41c99366820702240b54101804a037c044801d01b2057a07cc08904f9009619880df003a013c24285bd074a0dac05e80f8803b00740aa804f090a120401285e7024209d408881d107324194119802da20a3632012d34f08a2121406c848123aa16f4905826902220094014caa102e50076228801d005a00a402784850662136c03483e920320a341d2404f890a03642408101066200fc1f483bd003a401480b84db07464acc80c8069008a4b147c6804f0ae1040605e90e881b3121406c833109b6040403483e90b7a103472483bc820344fc07cc11126f1036619880d9074a119c80c80df0112011c78f90a90bdd0366020913f2009019619884db071a3a8a027c03f01b217ac24085e70532019407b87bd0d96055409a8111009d03b61198ed081b30e8462b40d589a2004a061c5db18c9026e121864d0c5228bc130949119b90166323866880130024755401380262a6402c80148107205400d40598186036406a8a4d090a01641e8848715ba02d404184bf01361702041c0b501da2ee406c829f010503b64d28997135a260420f85c081ab004c54c40c381b2121c00980c317f2301402c8111097e2a52061c0d90a320a7c00f8add1506020e06c86890732047406a80c2802703b40098aec80af191434380568027020c06c8013033629ac15781f68107016406c811101f20ae431e8013010614d42d9819b1bba29ac06a8acf157e2d24157851e81f304045414083890e0662009c101150603e41698aef02e6004c3ed86990206020c09e8a6a8207036402c81b110fe040c55f859b0fe6006a080c05901b2041c14d8051265a191c4c8800301f32bb4076caf100b20364080864701da4cb4088829b024e2b3c55f81b91ab103b607c8a8300b203642a080ec824f137c2f580a901ce3b2c2a64101950603e607c820300b103e607c8059057218f413c82d3157e2bc499d81eb02f249ea07cc05901f213140888ace81f30efc06c82b90c7a05cc08080f90b56006c2438aeb01aa107c81a40f98c7a1504a2c8af103ce200a077c5a50035036657a80ef050e2bb407c8af115ea036408780f70f6a1dfc0828d2502030164088812681f32bd431880d901de043c07b87b520e21dfc082805902722bc2077caf502e60364082808327c62bc206cc0ef01b22bd4121803901ee1ed43bf802101f1036657a80ef048603dc3da877f0042036407cd20b03724b4c67e40d995ea03bc121854100b22bbc07c8af501de0164578824301ee1ed43bf802125a603640f140f98c921652077caed01de016407c803d15ea0414345883b15e103e657a8105214a1ecc3ad8aed01de18c402c80f901022df46a889ad199a438c5df88ad195503e6077803d00b103be1438af481b742943d98fdf0f761a64318867f0236174c30093ff057e0af40a7400d80a20032003c1c901f2041c2f48277000e34dc59481f5278625c409d4007803600540038bac8187422c72d406f853612146e4405983de01bc06184871012016406d8a3f177e302c677889f1999036e0f7806f090a04042ed81ef01862024037848700b218ac05a89d3025a2a648f68a82818704040f7806f01b6030c14f868902e6121424380b502ea1dcc0778a3b135233ac664905481df176c31586390b3a08f2061c1ef00b2040403780db01de121c274405983de191c14d80590a32040403780db090e12148018acf016a)) (q (ReplayFast.packedGroup 6 0x2bdc1438a6d0bbe00e404489d51c520acc91d4089803a001457b8287007900e653685df003202d491d82b3007a275200ec1ab000a0074143803f13ae49a4570402380322b4a00ec1ab090204140b9801d15ca1a2c41d401d82e61a2c002801d10762c0a00ed0a50f661d6c00f8177003a09e4362811d002640bc266804b0ab209d472e401da14a1ed43a8868b11e62d2400e8a7f0ffa29f200ec1730532450a00bc9d9272a2732002c017011209c400e8005089e114c228811304b9001612f80050bc2007400b85410c9a008407b87b50efe1bb40d5811104e206e42a391bd0a5a120401191d3052e16f475a4023803a044400b827504e1001600286ed0485001600b801d007216a408780f70f6a1dfc011810f01ee1ed43bf8017003a001401c85db0b522f940448271143606e41588d450a8e495c324852d03ca044c0e08d6c8113044400e4039802e32440b689bc80474b4c0dc811104e1007612f8005002e00842a08c8701ee1ed43bf801d004600e42a381b904e21d4404687f900f2004a01cc039002e14c4563403981ee1ed43a8877f0042092a011c017003a03dc3da877f0042008c90581b9014e00140e094530042150464380f70f6a1dfc0dc85470a5a1d4464888d50072322c3248e650ff2004a00ec01d002e2aea00ec01701ee0014044801d0156004c3a490a1194102ae66280aa803b02240028cc5003a004c055d3a100f1007625d80f70f761a643da8021003a0e0a044c021002e030c07b87b50efe09c40dc85470a5a46f496987b7000a18a40e381c103da19246b6801307fe408c51282b117e5005e00b81ab003219340028e13003230e42454017802e193412f802101ee1ed43bf92d30372482c00285d50c5206ac00c90711a4a0c4402a80b50ef21d44346903d00261fe412f802101ee1ed43bf92d30372482c83885d5000a14c46928311140e06ac00c85eb17ba289a02ad20b0bd6135c21983e70886019200bc25f002e06ac00c800501ee1ecc7ef808928e6015405587ac80ab097c37680f70f6e06ac00c80b5000a1934346903d002603a406f8055182650ac54a40e9948e50ac51240df9a1a50ac65f40ab89a2194c0188bcd26c24c0a044c5eb01520434039cf31020e00c200bc1ab003200142f5808b0112005c2c18ffa804703dc3da877f0042008a002c0ab048603dc3da877f00420014011c0e925a5001607680230156090c07b87b50efe008413c85410c9a482ca29829903721bec46b8ebb000a01cc79a85bd0c92037c96c82cb220903b601180ab048603dc3da877f004203a49698b8681d306e490540e38956004a011c0230156090c07b87b31fbe15040d5920b28a6038ca3081cf056e0b2c1648027186e463414c90e3090238f2071c68b24160a6417686fb28c20a3c86193f081b350245bc40ab84be00842a080ab01b2065461e40d981b200f405a80e304be03dc3da877f004209c443681a881b3080c06c40e3803206aa06cc1f101b209fc07b87b50ea2271473a8a6681b309fc08b827f01b203dc3dd86990042503454a40d98156150413f8dc90bc603dc3da92cb04fe03dc31891b7007207b432480f70f7e1c6c5058167056e379a059c4b918b502ae1018a08814f17844a9409d850e29c2043c62501d101065ea8bd316962e7201fc03f09b20d0201fc4d9010e00fc0b480410d7a407480290e3254602f40594087814e4a8c0438015090e0adc8778f2f0156166c06c8207013a105c2028439051605cc547818b16210366053827511d10276043809d09f2004c00a8487014e4a8c47480ab09020e6c98784e321de424c00f8b07045e06dc6608c6726ba328a04ec0a7254602747978b528157029c9518087030e0054243930f21de038c04080ab09020364283859f040e06ea071c0870a42005424380a721de038c0828acb010e4a8c98792c501b2061c2718f2f013a120414580d115b60a7412784c50b260d348128ae881c7029c9518087030e005498788e921263cbc290809d01560364068824f0b2636ac11d801e81b34a8c0c388e909f20d842c990810e7a090446f82aa8157005404380a7090e23a487784810156103c1d282990c961bba055c0a7013a4a8c04381871e5e141c14580a72546005424388e9212643bc2cf82070155029e26c9155044a0054240826504c605a40538013026e088c8778487040e2c1c56d8b111d062b2a055d2c50051029e7978141089a30dc25290e281370064008407fa08e40ea03ed31924c901e62698147104e1cc43e382bb09f22e341674069890a0142032d359223901862f481c303ea4f0c8e181dc80ab18aca51404f89be02a495b90ef054a09ac071404988d239ba00ed0710efe14c40eb8d248033121408884810032007402485e7009e097c318810525be4b8a027c0490bce007c032862b003a00641cc8cf100c24dbc2f585d100aa1de404d404980320e6400e804919e2013c030c2a104de3aca027c049003e136c027801919e24dbc1cc801d066239641248061005e28340f9806500d2315c07390891f26192a034c01d0492007c26d86790032004c198904b04ee0b9c153813711be42f403483e7071a0e7c7c9807e80d30e9c953849d0c961d943b3875d0f1a1bcc67286c517a5018608984db1cce219c7a7807c809f00ec024c01d0c62097c00c81050c9e012496f81928093) (ReplayFast.packedGroup 6 0xe1c2b3859b0ada1e243c390710fb6034c0c584f3020100a60c885c301de00a2061c1c9010900a6042879d002a492495d907f05323c7407d8028810b021487792c5010a1a2c0108173011206840ff88cb009502160d092c5023e02640b980c303f6064400a86ed00ee021418d8156823f4b140aa8191034214bc315801502e60264044811f28ae055e2408052823f1df43bf87811fbe1e8408f92290c0220fc076407d8dda01f40ab808101d9055e00a807d029e45542e8829d02ae008407690e3028e0a9c27181690556407c15b8e4503d6070c3118251032214cc2e4878d0fb61a120abc07d01da040e10181a0812702640318dce80fb1bb403e80150032007c04984e300a602347798076812701f400a8433029e215a03ec1510096053c8aa85d1003e07dc0498103033205c403e844702ae48720fbc151267e053c8aa810328e64dac61285ed21ea0054a3885ef00c6375a081c015007617b2049c0a70126040a019c033004107c675787eb1cad07be068868b058a4fcc15241d783ae3b0c76681d31aad075e0f781d70036356a0f7cd5503aa3b1a0f6c099012a02320f3c0b31f9604820f2c16b01c5069627582b90349078e54481730b3a2a1a077c0ef02e507860eb8f8483bb0db418f41db86da0c720ecc36d084d006e1ba801a83af0ddc00d41d58702006a0e9c379003507462d5801a839f124c1dc41cd89260eea009c4ad002507162578012838712c400941bb8966004a0a5c14b002506de1d9801283670ec400941b189f2004a0a6c14d0025051e0a38012835f1154009419388ae004a0c7c4d3002505ae2678012829f1334009406f80de014206bc4c301ad01860c78060800f331400341358a6a06ba091c03f0fa90126180804881f302f4091403b890a00ea055c1d30a3502561d484f30129026e817801280e34c6c9e0404b813603b4264810100e205ac05584b503c2007c081804b023a354407c82a1031a38ba04dc09b015703b4263805280e304d405a8019002a01440c9814f07b602ac2618070832700540c941ab952e0ae4540416f82de006a019c53103d600ca0d4c10f246e03d20d3cb21003d029637f801e808302943e74005800a01020d0c005160d00a600280288077001401d4199800a165a0cac00504cd05c60028170832700141374191800a2c320c5c0050a0106160028d768303001451e4177800a25420bac00513e505b600289fe82d7001463c4167800a25aa0afc0050b75056e002898282ab001444a414f800a4d7a0a2c0051345018e002806282830014742413d800a2d3209dc00523d104e60029370826b00149ab412d800a32ea093c005194504860028ce6823700145db410f800a3362084c005184504160028c66820700145ce4101800a31b207cc00517d103de0028c9481eb001464040ed800a277a074c005143d03960028a5c81bf00144fa40db800a2bfa061c00510d502ce0028d10815700145e440a7800a2c7a04ec00517a902660028aca812f00145b3408d800a2ba2044c00514ed01e60028aa480ef00145474071800a27ea029c00515b500e60028cc2805700140158189197500ae0028c9280470014101906d160d00860028b10803b05140094017889e004a002c005050e001400e85090042008c1df85e70056004c01e84d102e6041485287bb0d3206ac19980170e0e276a015c4710039008e00e80230042142401e80f513a1008e00e8509007a008c00981ab06da00140bb81c5198a0084318801d0a1238a498b89cf00e2133c19b8a09003e1bb44e8804b04ea219c4e384eb023a429c6e582f5204e395407286b48047008400e8023139a041485287b726a20ea44ed4023803a044455d8173083e13b2010ca19003a18c4935802102a2001400e82b10566456441481ab00324e5466386ed013a418c0b9802b172e01dc8f592970302108c15e8052804300841598a6522e61eec34c801d020a0222010c01d098648ea002c105000a2c0c002802300f2275c0108a87214a1ed400e8629158638ec01c82d310a6036c0b94021800a008c561801d004203dc3dd86990113516c0b94079803a00144d34023803a142400291730f6a1ef43a887630eee05cc04489d71dc201e4009850b034e008a03cc0050112275c03c817305a6214c00e8509007a4e840828b0303f6036c5434089800a45cc03c817305a61ecc7ef87bb0d321ed40608853003a18a49d7810502b62c0a03cc005153a45cc3db80c1003a142432686290d1a527474e89d68047008c00d40718356006400e8509022238a408282871b250076002801d00e22bdc14381732812046c57d4071821e00e40b9828700f206140f6866d01ee1eec34c8279252e060416a883300e2298203cc1ab0072120407b87b5004205cc143807914c22a5431885df27ce4b2c05984c51392004c04c8a9280f306ac24080f70f663f7c3dd86990f6a41c401081ab02e605dc0e28287143248ec03c939503da50349dd8a7280f31244a418013246a25da01cd173000a00e44eb8859153a022433782af14de01e400990a115c102263da80050072275c3148089190e2b0c3bc84c502222b4a044c005035618a400c8ad301821de425c80130b4e1fdc04b8a868073001454e81ab05621fdc54380f70f6a00e400c8ad301824b2a01cc0050c522b0c9ec8b02803b06ac0028173003a))) (q (q (ReplayFast.packedGroup 6 0x51cc105863903d6054c299803b0ba6013c9e7878d0fb619fc15b82a7029a309478e804720fe23ac156404180720684096804100aa354406d40558072005400c801f000a015408080d701d1015601c920b053a00842988005009601540f591030f321e343bb87db00c21454a0c84eb0241018628493270289015601c850924160a7400a80190226005c0108277000a0a9415b82e5045202b486681e5074e44642e34041834209dc01c8021002a001410581eb00aa01040d0804b0ea6014c2318311063602642f580d50395015601c81eb000a384ca398021043e011c0188c2501fe0a9c15b85f701aa519c05e83b7103206ea020c795220500e601c806103420084096800502da0102027c7a10f3e41c47ef8070808314c4315800500961db43d5878d1fbe01c431d808c8073018409681a10c56001402580e502120ac43b687790e1219c43c687530dba01040108051007212040908159016500e6028800501ca0ac4315804b009e02cc01c831102be4d5402a809104364d8c0b0403988c600e2020c061025a001402581a10c56042407282b1013a0ae40204061a5760a8466281c9004217a4002805100ca34dc00f81eb0322018415b807d26924f3a03ec0e502120ac40c687cc80c307240288d3700c20a9c07e8b290c4202aa039c01d0021013e6b2918710a900d60958d84805f022415980ec805750bc95282aa80474eec010401d800a00ac0118095007a028c01085d1198a04340278b7d028209a401a941300e6051c153810726d6407c15b82cd050a3f940178c3700fa03440d88093074e4bec8658599003901f633985d1227e4a3412884e3223e0644783818080e7013c0158021004607b408b404f821a00140158023007a028c339804f011e0204095807d21c601cc05e90d3024602bc95182a3255e018c6e2408f800a00ac01180a3028209a409582a100c6392a01ac003280d00ae015811100a612e43168005007a2d440ca808f0f563f7c05280b10d5a00d2058c6ad152d023e002803d16a2023c02740a5814a4c54027808f032a0444029862d005612e405282a7056e013c0029315016205047ff40b18212177c9758a96814b00ac0888053097218b40028095009e04dc05880a500a20ca43768565028206e405c82af041a045a05ccb6d152d02c60a18cc504420252052c143005604440298cc5012a00840ca80511b3a25f4a4987550e9e04640c840a3817204fc941409f809a028204ac0050205023e1578078804719cc002802280e74cbc895404f800a0222015c147005500ce6c6801e8057001401586250c42483a015d329031e0014015809303860a9c155901f000a21d40f582b70c46138c0ca8b5100e600cc027859080e7138c0ca8b51000a1584027c59b02820602015d3290056063c002804f002611e40b482ab1c6640c471882a6809f4ca4015818f000a06bc155901f26d60edc3969031034205a490b856480572d4400280cd0362024c1d38409081a0a9c8d48021032a4dac15b9367003b4d2c0c84005800a0082003c67f20e626ba002c007034214c400e8147026e0014662802b022204ec7ea8098803b00741534035a57e046a00ec005037a0adc00e800703420aac01081eb22064cec3ca863b0ea61fe40934033804206840c88639267500760028cc509b20a9c0868107055609ec0f981af0386004c0db8187171a38aa002c005013e00140c78147003a024c0e180bf0149007601a82b7000a051c0c7803301622e3498a80070342056c01083a7011e4bec865934b16a606440db840b01460074311862504f61cbc2cc4035800a051c1534033800a063c3468679000a063c0a38033043e05a2019c1470555001600381a1004201cc019800501ee0ea415581eb22ae1e643b481e6806701cc0028021006603d404a810e8067008400381a10a622d2c08094210fae41c49fa93c0800b036c019813700e612dc0108005006a1f5c3b190b30186040201ac4e727fd00ce2738137000e068401a804f0ece1d8c3c687730066044400f8021288a04244528038806700cc8e1404f806a12dc09b80c3004100d625b84e7026e00d402781012842428c24d404f8032123a01ac143026e022c00381a101a6527434680210586013c01a803903a206fa01ac4b70069034e273810527de1d9c3b4878d0fba008488191c90d05030e1d48ef125da043a052c1af0326043413d40a3831e070c9e28012813f051c6254093828e063c0e240878126005400c808681271a3429280d52226021e03980db01da02940294085a85e0aac07e92a4801707cc06780bb04324d640bc90f10382071c2f5822d00e60aac06583d707c603f41558cc5254a00c40d7800b01c501ce66285eb09be02a4a01810d020e3cc4039916301ce021421684350346028c0688e31048a49ea042c0150cae1a32015c0a90bd6041c0868f3100623664008402980520214345852725b900a604285e901860644010802b0a6600a413280f904560adc0f5863922321722014c0d3010a17a40618ce903de50bc04285e9018633a4069915503de2d4c0a4868b05e200a40a78189039e07d410b809f1e3a0a9c0be80870125034e04280ef0392034a077c191004214cc04280290902062427181b102763ec404c40d3832200842998029086202140c485e90bde0d3c29b9155029e073420a834d0c72) (ReplayFast.packedGroup 6 0x18ec8dd875302f62bea004c005002a00043768a9b022e014400d8075090a09a45369409016a34ac8f74001800a003c00580010012006c00a801f003a01ac2f88b2705a2410c0bf827725c243546c6800d01d619142db86690cea004c0e28625271a03ca00ec005101203aa007c015001e000400d8124801f001400d801f1012005487a8e53167e2cc40cb8eaa8003002c0028001001215a40f48015090a02d400790f5003a008c8f183a307360e7c6c8866309c615e489983f30816397c7bd8f711f0e3e041aa803701c206d41e088a10e761c7435287230e8e010c0ed81dd03b21dd41f5401d80363d92000c00f21ea00242b481e90036005401090cd017e3d9472f84e528863e1c8f18f7b07460e6c6c88001003900860108023872a0b5a010c0090ad207a400a91e31f162b7c1d1839b073e364400e850f1f0d00767578f7100da3e1a004c0050012091479180050016032c00e8277235205340268147090a0452004c0cb0012007a00ec01d002a003200ec0cb019e005427f800500363d8412280bb1e4609dc61f90d50065002600d80090069006e00282b700361a24177401b800a0adc00d864700a20a44149801d03be16dc2428059265a400c0269105020e503c0638549019a0d7c022401d800a006c15b8647052600140cf800500a2191c001848504ee01ec801401b800a0adc00a82a7054a09dc662800b01fa09240d6804d006230fc2428e3d028e058c0b28579003604bc81c80a103f619e432b86610612128c95389e9003a078c5ef86bd0191007600a8579001a08fa00dc005001616e400c4015800a121c0054011890e0012006c4f309ce2b7a005d293003600340028209003a00440058021004619a431093db002a120c11b401580220054a124023800a004400a80228043001400e8011002a0084011c68728490036002801d002200340058cc5002a01440b781d700420f4c1ee8687295e46a489780fd1c9e4a9402480e280430f7c1ee8678803b0014104801c80370014104800d0016008400d8f7880430014104800b0042006c0028209001a3622010c005041200340e981d51ee9007600e8011001a4a4c1a98082803b0014008801500a2082413b804d0876120c4029473184a0aac8d4821d18a5006643f803c802f065c5424011800a007c9498051002a30fc0888151001a002c104857f0912142402b805d002234fc6c4856b15c60474544401183a6019c0f8400d801a001413b804d00160054028947f198a0044322836916324b6c05e86fd04e50046184946528ea4e64066928f229d002e002866704ee013432d800b198a005402892930022006400b862720264b3409a8083184a2014a5791a88033001400885b30cce09dc32d8661002a0144a3f8cc5022242c431380190cf2027c97082a5019e094c7b44011800a199c13b8661002204448bd801989b21222008c0110b7d005e312846717a10046002866704ee013432d86610ab2154433c862708ca2f42005c46f048d0016005800500760042002c01902aa0094002807302ce0684315804b0ce21c6c00b80df0046001400e4017803206840108016804b001401c4019800a00e40058019001a00140a0820f0b8a451a011c00500f10086002813d02ce06840a080ed056e18ac04c82a503d630ba00ec141034d005e0b9804b0c5600148f78078800b1bb40058015007600640028073002e00a40aa8191003a3f7c3b78022803b1dc40ba40178042001400a8041001601cc00c933f0252009400e8016804b192c039920f004a00ac952921118a50096005864b0c4e00ec00c813d053a068401382b7054a484498281f9004a0792013c04b0c5600bc48a40218216002a00ec1390af206140318dd4800b005400e80050016006499f803b021604a40d08041003e0084013803f012e029c0bb811d1b8500fe0258f890ee605d2013c01d01d900860058015000a007400c8184800b005402080270016006401d815500420684662800504fa044c01f816b008e0c9c29d835f061e0e9c29885c70f321ddc0ba404780620534023403f804e002c09c80050226331413e803b03420084298801902aa042c6148867010a15241af830f03d60e9c2e487990ed206a494481e6804f002c01381c1022200fa020cd51001500fe0fa80850081009606590448017014c0308015003a002c02a802f011a37cc076400b811a009400581a0804b014c0308065097e036a005c053088e00fc03b863d001602649eb8753004900fe029800b0132018490581c9034206e46ac8020804b05ec010400b804a0e9c030803f28e617ac00a8feb010e008466280d50082071c0e481a100160a9c15581c5056e07ac40c400b81aa33140a5814d00620c94386800b1f6900960278cc5008207240d080610dda17ac04d8021135e1e3406d87db28420092027c5eb00c23fac043403f8bd6018400a8173007e500c05484df009e01f42a68071064a2e7c1d380212512036a03ec08b0b0501c60d98846809f17dc1748275009d0196295802880c305cc029807301da01e4039804b0072018431691ef0111018615b82a7026e01cc02580550c5a057400f405582e6174c010401b80aa074c00d8d8a80ab07846c7404fa51608c2020c0390082052c16340418072010416293a6808f070c9fe8012808300e4002801500420104295803b0322)) (q (ReplayFast.packedGroup 4 0x2dc8dd82b30e9e1d647ef875b0d9a11ec23e8131026613ac27a84f700b603740ce86df018a0af433f4019801a05cc00c80350072084c5404039803605cc01a85df0032003401c8037016e29fa01bc01b006d00e600d8259057201fc30891ef006f004405a4035801a00d40168a5f034a004401740358032003401a9393162d00d600680350572006c58a84bf00222c6a01ac0190c764b0a00cc00d006a00dc0088018806f0abc158801113d900d62848197007a006c15782b1198e2e5c3f789ea8067138c27380928047065c5e1400180460002004ca6714fe002459987de80632b7c0cb80288007000c0d5402f80060362002c19b000900b6001805e8057000c078402980062a5a013c003152900960018a9a8047199c002401d8006298200dc005090a002a009c00314f10036002829b0001002653385e315a5000e002829f000300140008009265a0134083801f00a2191c00a89910c6e311400185b720721ec47f784371af642a4251835f035e0e942bc800d0f9200b2004c0090002045c00986ed0036005400e92bb1666007c26e85db00422a5c06b89c8804335944e791b313a1007600280130002191c4c3800500020144001806e802700140348000801300140008015001201a405a4009800a000400a800915ee01a4568800f95be) (q (ReplayFast.packedGroup 3 0x4c8483f40058012002c00880050007003406084dd0006001e00d802715a229fc0d28acc8007006c05a800f00362ccc25f801b016a00a40188a8100062b9431e8021000e2dac1d38032801305cc00580110012006c0138025097e00a2004c01b016a003400980090c5a00642ed801d04b20abc9c4934d002d0076009800d0012006400e802f14be0694016401d94da006c2ed862d016a00340cb93890562007401e89e0803b065c15c82e103061c4200cc62d005629bc00d80b50bbe0abc9a680232711002600d80b5001a004c56881970011004e0058019003a05cc00c800d0026006c2ef80290c76009c223811d006e) (ReplayFast.packedGroup 1 0x400f8009000a0a940fa82a7198a002c00880fd00063c7483f400580360adc00289b50cfe1f5c3a8800d002a02d40048003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31387 : (runProg 6 (evenMask 217) (s31387,get4 s31387 0) p31387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31387 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4023 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,Z4981,Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R (R Z5622 u107 107) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z6995 u28 28),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4243 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1372,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1372,Z1372⟩,⟨(R u108 Z2279 108),Z5736,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7292 u55 55),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4627,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),(R (R Z5178 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2450 u107 107) u127 127),Z5838,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3550,(R Z7568 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R Z4851 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,Z5301,Z1837,Z1837⟩,⟨Z2649,Z6836,Z2649,Z2649⟩,⟨Z3778,(R (R Z7758 u28 28) u55 55),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5013,Z1114,Z1114⟩,⟨Z2047,(R Z5648 u117 117),Z2047,Z2047⟩,⟨(R u121 Z2955 121),(R Z7035 u55 55),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,Z4426,Z289,Z289⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2321 u61 61),(R (R Z5758 u107 107) u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,(R (R Z7434 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z515,(R Z4743 u76 76),Z515,Z515⟩,⟨Z1736,Z5235,Z1736,Z1736⟩,⟨(R u108 Z2485 108),(R Z5866 u120 120),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3633,Z7610,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1862 108),Z5466,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2669,Z6860,Z2669,Z2669⟩,⟨Z3827,(R Z7796 u55 55),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4147 u20 20) u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1158 71),Z5034,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),(R Z5678 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),Z7213,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1574 u29 29),(R (R Z5141 u20 20) u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2362 62),(R Z5784 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R (R Z7467 u55 55) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z629,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z629,Z629⟩,⟨Z1758,(R Z5259 u107 107),Z1758,Z1758⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3672,(R Z7690 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1925,Z5486,Z1925,Z1925⟩,⟨(R Z2716 u84 84),Z6901,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3866,Z7846,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1206,(R (R Z5060 u20 20) u84 84),Z1206,Z1206⟩,⟨(R (R Z2160 u10 10) u44 44),Z5711,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R u108 Z3114 108),Z7263,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z341 7),Z4567,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2396,(R (R Z5808 u107 107) u120 120),Z2396,Z2396⟩,⟨Z3470,Z7520,Z3470,Z3470⟩⟩,⟨⟨(R Z677 u10 10),(R Z4832 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1797,(R Z5279 u107 107),Z1797,Z1797⟩,⟨(R Z2608 u122 122),Z6801,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3733,(R Z7738 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z961,Z4922,Z961,Z961⟩,⟨Z1963,Z5596,Z1963,Z1963⟩,⟨(R u62 Z2789 62),(R Z6944 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4038 u76 76) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,Z4986,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5628 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2904 u64 64),(R (R Z7000 u28 28) u55 55),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4327,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1376,(R (R Z5097 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z5741,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨(R u126 Z3303 126),Z7335,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4658 u117 117),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u65 Z1701 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z5843 u117 117),Z2454,Z2454⟩,⟨Z3603,(R Z7588 u28 28),Z3603,Z3603⟩⟩,⟨⟨Z762,(R (R Z4856 u76 76) u120 120),Z762,Z762⟩,⟨Z1847,(R Z5308 u117 117),Z1847,Z1847⟩,⟨Z2656,(R Z6841 u28 28),Z2656,Z2656⟩,⟨Z3786,(R Z7766 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4121 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1123 u94 94),Z5019,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2055,Z5657,Z2055,Z2055⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7179,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z293,(R Z4434 u107 107),Z293,Z293⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5128 u20 20) u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2339,(R Z5764 u117 117),Z2339,Z2339⟩,⟨Z3357,(R (R Z7443 u55 55) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4749 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1741,Z5239,Z1741,Z1741⟩,⟨(R u108 Z2497 108),(R Z6409 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3642,(R Z7626 u55 55),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z827 1),(R Z4878 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z5471,Z1879,Z1879⟩,⟨Z2677,Z6864,Z2677,Z2677⟩,⟨Z3832,Z7803,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z5039 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5694 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z7227,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4499 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1584,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1584,Z1584⟩,⟨(R u62 Z2368 62),(R Z5791 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3428,(R (R Z7473 u55 55) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u93 Z637 93),(R Z4773 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1763,(R Z5264 u117 117),Z1763,Z1763⟩,⟨Z2585,Z6762,Z2585,Z2585⟩,⟨Z3690,Z7698,Z3690,Z3690⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4908 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1937,Z5492,Z1937,Z1937⟩,⟨(R (R Z2741 u55 55) u61 61),Z6906,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u74 Z2171 74),(R Z5719 u107 107),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3119 u122 122),Z7269,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4582,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1650,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1650,Z1650⟩,⟨Z2406,Z5817,Z2406,Z2406⟩,⟨Z3500,Z7531,Z3500,Z3500⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4836 u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1816 u107 107),Z5285,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2613,Z6810,Z2613,Z2613⟩,⟨Z3739,(R Z7742 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z968 u84 84),Z4927,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1972,Z5606,Z1972,Z1972⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4063,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1101,Z4992,Z1101,Z1101⟩,⟨(R u71 Z2022 71),Z5633,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2937 57),Z7010,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R Z1389 u89 89),(R (R Z5115 u20 20) u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5747 u117 117) u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3323,(R Z7343 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4683 u120 120),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1712,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1712,Z1712⟩,⟨Z2469,(R Z5850 u120 120),Z2469,Z2469⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z774,(R (R Z4864 u76 76) u117 117),Z774,Z774⟩,⟨Z1851,(R Z5450 u117 117),Z1851,Z1851⟩,⟨Z2661,(R (R Z6847 u28 28) u55 55),Z2661,Z2661⟩,⟨Z3801,Z7771,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4131 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u94 94),(R Z5024 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2061,(R Z5663 u107 107),Z2061,Z2061⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7193 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z298,Z4443,Z298,Z298⟩,⟨(R u62 Z1516 62),(R (R Z5132 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2346 u125 125),(R Z5770 u117 117),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,(R (R Z7448 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1749,(R Z5244 u120 120),Z1749,Z1749⟩,⟨(R u57 Z2512 57),(R Z6705 u55 55),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z7641,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R Z4883 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z5476 u107 107),Z1902,Z1902⟩,⟨(R Z2690 u20 20),Z6869,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3854,Z7815,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4163 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R Z5044 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5699 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7247 u55 55),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4527,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1604 u127 127),(R (R Z5150 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2382 126),(R Z5796 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,(R Z7486 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4778 u76 76),Z652,Z652⟩,⟨Z1771,Z5269,Z1771,Z1771⟩,⟨Z2590,(R (R Z6783 u28 28) u80 80),Z2590,Z2590⟩,⟨Z3708,Z7710,Z3708,Z3708⟩⟩,⟨⟨Z917,(R (R (R Z4912 u20 20) u84 84) u107 107),Z917,Z917⟩,⟨Z1950,(R (R Z5503 u117 117) u120 120),Z1950,Z1950⟩,⟨Z2772,Z6911,Z2772,Z2772⟩,Z3879⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4210,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5068 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2200,Z5726,Z2200,Z2200⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7275,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4598 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u63 Z2411 63),Z5821,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3521,Z7539,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z4842 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,(R Z5289 u120 120),Z1821,Z1821⟩,⟨Z2640,Z6816,Z2640,Z2640⟩,⟨Z3758,(R (R Z7747 u28 28) u55 55),Z3758,Z3758⟩⟩,⟨⟨Z1046,Z4932,Z1046,Z1046⟩,⟨Z1976,Z5611,Z1976,Z1976⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6976,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,Z5006,Z1106,Z1106⟩,⟨Z2038,(R Z5639 u117 117),Z2038,Z2038⟩,⟨(R u57 Z2945 57),Z7024,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R Z4358 u120 120),Z270,Z270⟩,⟨(R u90 Z1421 90),(R (R Z5119 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2316 u61 61),(R Z5754 u107 107),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3335,(R Z7409 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z497,(R Z4734 u76 76),Z497,Z497⟩,⟨Z1726,Z5214,Z1726,Z1726⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5857 u117 117) u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3618,Z7597,Z3618,Z3618⟩⟩,⟨⟨Z779,(R (R Z4869 u76 76) u107 107),Z779,Z779⟩,⟨Z1857,Z5458,Z1857,Z1857⟩,⟨Z2665,Z6854,Z2665,Z2665⟩,⟨Z3808,Z7780,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4140 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z5030,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,(R Z5672 u107 107),Z2074,Z2074⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7200 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4462,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u63 Z1560 63),(R (R Z5136 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2354 62),(R Z5776 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,(R Z7461 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1754,Z5250,Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6725,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7662,Z3663,Z3663⟩⟩,⟨⟨Z864,(R Z4887 u76 76),Z864,Z864⟩,⟨(R Z1921 u117 117),Z5481,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2706,(R Z6877 u55 55),Z2706,Z2706⟩,⟨Z3861,Z7830,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4168 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1197,(R (R Z5051 u117 117) u120 120),Z1197,Z1197⟩,⟨(R Z2131 u107 107),(R Z5705 u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3104,(R Z7252 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z337 7),(R Z4543 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1614,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1614,Z1614⟩,⟨(R u126 Z2390 126),(R Z5800 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3455,Z7501,Z3455,Z3455⟩⟩,⟨⟨Z667,(R Z4805 u76 76),Z667,Z667⟩,⟨Z1788,(R Z5274 u120 120),Z1788,Z1788⟩,⟨Z2599,(R Z6790 u80 80),Z2599,Z2599⟩,⟨Z3715,(R Z7732 u55 55),Z3715,Z3715⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z4916 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,(R Z5589 u107 107),Z1957,Z1957⟩,⟨(R u62 Z2781 62),Z6920,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4227,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,(R (R Z5089 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2210 u44 44),Z5730,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7284,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4611 u107 107) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R (R Z5173 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,(R Z5828 u117 117),Z2429,Z2429⟩,⟨Z3531,(R Z7551 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4846 u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,(R Z5295 u120 120),Z1828,Z1828⟩,⟨Z2645,Z6822,Z2645,Z2645⟩,⟨Z3763,(R Z7752 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4963 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5617 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2890,(R Z6991 u55 55),Z2890,Z2890⟩,(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4026 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1081,(R Z4982 u107 107),Z1081,Z1081⟩,⟨(R u71 Z2010 71),(R Z5623 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2900 u55 55) u64 64),(R Z6996 u28 28),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4244 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1373,(R (R Z5094 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u108 Z2280 108),Z5738,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7294 u80 80),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4635 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u127 127),(R Z5839 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R Z7578 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R Z4852 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u44 44),(R Z5303 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2651,Z6837,Z2651,Z2651⟩,⟨Z3780,(R Z7760 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4107 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z5015,Z1115,Z1115⟩,⟨Z2050,(R Z5650 u120 120),Z2050,Z2050⟩,⟨(R u121 Z2956 121),(R Z7036 u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,Z4427,Z290,Z290⟩,⟨(R u93 Z1487 93),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2332,(R Z5759 u107 107),Z2332,Z2332⟩,⟨Z3352,(R Z7437 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z518,(R Z4744 u76 76),Z518,Z518⟩,⟨Z1738,Z5236,Z1738,Z1738⟩,⟨(R u108 Z2486 108),(R (R Z5869 u117 117) u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3635,Z7613,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4874 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1864 108),Z5467,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2671,Z6861,Z2671,Z2671⟩,⟨Z3828,Z7798,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4150 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),(R Z5683 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3034 57),(R Z7217 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4490,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1580 93),(R (R Z5142 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2364 62),(R Z5786 u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3422,(R Z7469 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1759,Z5260,Z1759,Z1759⟩,⟨Z2576,Z6757,Z2576,Z2576⟩,⟨Z3675,(R Z7695 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z897,(R (R Z4899 u76 76) u117 117),Z897,Z897⟩,⟨Z1928,Z5488,Z1928,Z1928⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6902 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3868,(R Z7847 u55 55),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,(R (R Z5061 u20 20) u84 84),Z1210,Z1210⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5713 u117 117),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3115,Z7265,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z342 7),Z4570,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2401,(R (R (R Z5811 u107 107) u117 117) u120 120),Z2401,Z2401⟩,⟨Z3471,(R Z7522 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u74 Z683 74),(R Z4833 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1813 u107 107),(R (R Z5281 u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2610 u122 122),Z6804,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3735,(R Z7739 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z964 u84 84),Z4924,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,Z5600,Z1965,Z1965⟩,⟨(R u62 Z2790 62),(R (R Z6945 u55 55) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4042 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1093,(R Z4987 u117 117),Z1093,Z1093⟩,⟨(R u71 Z2018 71),(R Z5629 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2933 57),Z7002,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4330,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1384,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1384,Z1384⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5743 u117 117),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R u126 Z3306 126),Z7336,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4659 u117 117),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u65 Z1703 65),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2456,(R Z5844 u120 120),Z2456,Z2456⟩,⟨Z3609,(R Z7589 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z765,(R Z4857 u76 76),Z765,Z765⟩,⟨Z1848,(R Z5310 u120 120),Z1848,Z1848⟩,⟨Z2658,(R Z6843 u28 28),Z2658,Z2658⟩,⟨Z3787,(R (R Z7767 u28 28) u55 55),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4122 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u94 94),(R Z5021 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2056,(R Z5659 u117 117),Z2056,Z2056⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7189 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z294,(R Z4435 u107 107),Z294,Z294⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5765 u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,(R (R Z7444 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1743,Z5240,Z1743,Z1743⟩,⟨(R Z2504 u80 80),(R Z6493 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3644,(R Z7631 u55 55),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4879 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z5473 u107 107),Z1893,Z1893⟩,⟨Z2678,Z6866,Z2678,Z2678⟩,⟨Z3833,Z7809,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4158 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),Z5040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5695 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7238 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4502 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1585,(R (R Z5146 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2370,(R (R Z5792 u107 107) u117 117),Z2370,Z2370⟩,⟨Z3437,(R Z7480 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4775 u76 76) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1764,(R Z5265 u120 120),Z1764,Z1764⟩,⟨Z2586,Z6768,Z2586,Z2586⟩,⟨Z3691,Z7700,Z3691,Z3691⟩⟩,⟨⟨Z909,(R (R Z4909 u20 20) u84 84),Z909,Z909⟩,⟨Z1947,(R Z5495 u117 117),Z1947,Z1947⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6907 u28 28),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,Z3876⟩⟩,⟨⟨⟨Z163,(R (R Z4181 u20 20) u84 84),Z163,Z163⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5065 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 Z2173 108),(R (R Z5721 u107 107) u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3191 62),Z7270,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4590 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5165 u20 20) u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u63 Z2407 63),Z5818,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3501,Z7532,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z4838 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),Z5286,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,Z6811,Z2623,Z2623⟩,⟨Z3741,(R Z7743 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z1023,(R Z4928 u107 107),Z1023,Z1023⟩,⟨Z1973,(R Z5608 u107 107),Z1973,Z1973⟩,⟨(R u126 Z2818 126),Z6962,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4071,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R Z4999 u120 120),Z1102,Z1102⟩,⟨(R u71 Z2023 71),(R Z5634 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z7011,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,Z4343,Z267,Z267⟩,⟨(R Z1390 u89 89),(R (R Z5116 u20 20) u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2295,(R Z5748 u117 117),Z2295,Z2295⟩,⟨Z3326,(R Z7360 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4711 u117 117) u120 120),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1715,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1715,Z1715⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5853 u117 117),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z775,(R (R Z4865 u76 76) u120 120),Z775,Z775⟩,⟨(R u108 Z1852 108),Z5454,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2662,Z6848,Z2662,Z2662⟩,⟨Z3803,Z7773,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4137 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R Z5025 u107 107) u117 117),Z1129,Z1129⟩,⟨Z2067,Z5664,Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R Z7194 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4447,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 Z1520 62),(R (R Z5133 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2347 u125 125),(R Z5771 u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R (R Z7450 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1750,Z5245,Z1750,Z1750⟩,⟨(R u57 Z2518 57),(R Z6721 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z7645 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R Z4884 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,(R (R Z5477 u107 107) u117 117),Z1908,Z1908⟩,⟨Z2694,Z6871,Z2694,Z2694⟩,⟨Z3858,(R Z7817 u55 55),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4165 u20 20) u84 84),Z88,Z88⟩,⟨(R u71 Z1175 71),Z5045,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z5700,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7248 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z334,(R Z4539 u117 117),Z334,Z334⟩,⟨Z1606,(R (R Z5151 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u126 Z2384 126),(R Z5797 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,(R (R Z7488 u55 55) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z654,(R (R Z4780 u76 76) u117 117),Z654,Z654⟩,⟨Z1773,Z5270,Z1773,Z1773⟩,⟨Z2593,(R Z6785 u80 80),Z2593,Z2593⟩,⟨Z3710,(R Z7717 u55 55),Z3710,Z3710⟩⟩,⟨⟨Z935,(R (R Z4913 u20 20) u84 84),Z935,Z935⟩,⟨Z1951,(R Z5504 u117 117),Z1951,Z1951⟩,⟨(R u62 Z2774 62),Z6912,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4215,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1250 57),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z5727,Z2204,Z2204⟩,⟨(R u126 Z3201 126),Z7276,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4602 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5169 u20 20) u84 84) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u63 Z2413 63),Z5823,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3524,Z7541,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4843 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z5290,Z1822,Z1822⟩,⟨Z2642,(R Z6817 u55 55),Z2642,Z2642⟩,⟨Z3759,(R Z7748 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u93 Z1051 93),(R Z4933 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,(R Z5613 u117 117),Z1977,Z1977⟩,⟨(R (R Z2874 u117 117) u120 120),Z6980,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4087 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5008 u117 117),Z1108,Z1108⟩,⟨Z2041,(R Z5640 u120 120),Z2041,Z2041⟩,⟨(R u57 Z2946 57),(R Z7026 u55 55),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z286,(R Z4359 u120 120),Z286,Z286⟩,⟨(R u90 Z1424 90),(R (R Z5120 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u61 61),(R Z5755 u107 107),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3337,(R (R Z7413 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z500,(R Z4739 u76 76),Z500,Z500⟩,⟨Z1729,Z5215,Z1729,Z1729⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5858 u117 117),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3619,Z7605,Z3619,Z3619⟩⟩,⟨⟨Z780,(R (R Z4870 u76 76) u107 107),Z780,Z780⟩,⟨(R u108 Z1858 108),(R Z5460 u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2666,Z6856,Z2666,Z2666⟩,⟨Z3809,Z7789,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4142 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z5031,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u120 120),(R Z5675 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7203,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4471,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u63 Z1562 63),(R (R Z5138 u20 20) u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u62 Z2356 62),Z5777,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R Z7463 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z621,(R (R (R Z4761 u20 20) u76 76) u84 84),Z621,Z621⟩,⟨Z1755,Z5252,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6726,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R Z7677 u55 55),Z3665,Z3665⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4890 u76 76) u117 117),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1922 u117 117),Z5482,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2713 u120 120),Z6881,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3862,(R Z7831 u55 55),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4170 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1198,(R Z5052 u117 117),Z1198,Z1198⟩,⟨Z2136,(R Z5708 u107 107),Z2136,Z2136⟩,⟨(R u108 Z3105 108),(R Z7254 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z338 7),Z4546,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5155 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R (R Z5803 u107 107) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,Z7503,Z3456,Z3456⟩⟩,⟨⟨(R Z673 u10 10),(R Z4826 u76 76),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1791,Z5275,Z1791,Z1791⟩,⟨Z2602,(R Z6791 u80 80),Z2602,Z2602⟩,⟨Z3716,(R Z7733 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z943,(R (R (R Z4917 u20 20) u84 84) u117 117),Z943,Z943⟩,⟨Z1960,Z5590,Z1960,Z1960⟩,⟨(R u62 Z2783 62),(R Z6922 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4231,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1353,(R (R Z5090 u20 20) u84 84),Z1353,Z1353⟩,⟨(R Z2212 u44 44),Z5732,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3230 63),(R Z7286 u55 55),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4614 u107 107),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u1 Z1672 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,(R Z5829 u120 120),Z2431,Z2431⟩,⟨Z3534,Z7558,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R Z4847 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,Z5296,Z1830,Z1830⟩,⟨Z2646,Z6826,Z2646,Z2646⟩,⟨Z3764,(R (R Z7753 u28 28) u55 55),Z3764,Z3764⟩⟩,⟨⟨Z1076,Z4964,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5618 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2891,(R Z6992 u28 28),Z2891,Z2891⟩,(R (R Z4013 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4030 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z4983,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z5625,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2901 u55 55),(R Z6998 u28 28),(R Z2901 u55 55),(R Z2901 u55 55)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4318,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1374,(R (R Z5095 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u108 Z2282 108),(R Z5739 u117 117),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),(R Z7298 u80 80),(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4639 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5840 u120 120),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3575,Z7579,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R Z4853 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1845,(R Z5304 u120 120),Z1845,Z1845⟩,⟨Z2652,(R Z6839 u28 28),Z2652,Z2652⟩,⟨Z3782,(R Z7761 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4111 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R Z5017 u117 117),Z1118,Z1118⟩,⟨Z2052,Z5653,Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R Z7173 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,Z4430,Z291,Z291⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5125 u20 20) u84 84),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2334,Z5761,Z2334,Z2334⟩,⟨Z3353,(R Z7441 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z519,(R Z4745 u76 76),Z519,Z519⟩,⟨Z1739,Z5237,Z1739,Z1739⟩,⟨Z2488,Z6201,Z2488,Z2488⟩,⟨Z3639,Z7616,Z3639,Z3639⟩⟩,⟨⟨(R u1 Z823 1),(R Z4876 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1867,(R Z5469 u117 117),Z1867,Z1867⟩,⟨Z2672,(R Z6862 u55 55),Z2672,Z2672⟩,⟨Z3829,Z7800,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4151 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),Z5037,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z5684 u120 120),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7219,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4491,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1581 93),(R (R Z5143 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2365 62),(R Z5789 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R Z7471 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z632,(R (R (R Z4766 u20 20) u76 76) u84 84),Z632,Z632⟩,⟨Z1760,Z5261,Z1760,Z1760⟩,⟨Z2581,Z6759,Z2581,Z2581⟩,⟨Z3677,(R (R Z7696 u28 28) u55 55),Z3677,Z3677⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4904 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,(R Z5490 u117 117),Z1931,Z1931⟩,⟨(R (R Z2718 u84 84) u120 120),Z6903,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3873,(R Z7848 u55 55),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4178 u20 20) u84 84) u120 120),Z141,Z141⟩,⟨Z1222,(R (R Z5062 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u108 Z2163 108),(R Z5714 u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3116 108),Z7266,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4575 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1637,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1637,Z1637⟩,⟨Z2402,(R (R Z5812 u107 107) u117 117),Z2402,Z2402⟩,⟨Z3472,(R Z7524 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u74 Z685 74),(R (R Z4834 u76 76) u117 117),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1814,(R (R Z5282 u107 107) u120 120),Z1814,Z1814⟩,⟨(R Z2611 u122 122),(R Z6805 u55 55),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3737,(R (R Z7740 u28 28) u55 55),Z3737,Z3737⟩⟩,⟨⟨(R Z966 u84 84),Z4925,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z5604 u117 117),Z1966,Z1966⟩,⟨(R u62 Z2792 62),Z6950,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4050 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1098,Z4989,Z1098,Z1098⟩,⟨(R u71 Z2019 71),Z5630,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2935 57),Z7004,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1387,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1387,Z1387⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5744 u120 120),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7337,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4663 u120 120),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u65 Z1704 65),(R (R Z5185 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2458,(R (R Z5847 u117 117) u120 120),Z2458,Z2458⟩,⟨Z3611,(R Z7590 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z770,(R Z4861 u76 76),Z770,Z770⟩,⟨(R u108 Z1849 108),(R Z5440 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2659,(R Z6845 u28 28),Z2659,Z2659⟩,⟨Z3789,(R (R Z7768 u28 28) u55 55),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4123 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),(R Z5022 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2057,(R Z5660 u120 120),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7191 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z295,Z4437,Z295,Z295⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5130 u20 20) u84 84),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2344 u125 125),Z5766,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,(R (R Z7445 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1744,Z5242,Z1744,Z1744⟩,⟨Z2507,(R Z6557 u28 28),Z2507,Z2507⟩,⟨Z3645,(R Z7632 u55 55),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4880 u76 76) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z5474 u107 107),Z1894,Z1894⟩,⟨Z2680,Z6867,Z2680,Z2680⟩,⟨Z3835,Z7810,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4160 u20 20) u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1171 71),Z5042,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z5696,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z7239,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R Z4518 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1590 93),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2377 126),(R (R Z5793 u107 107) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,(R Z7481 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u93 Z644 93),(R Z4776 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨Z2587,(R Z6769 u28 28),Z2587,Z2587⟩,⟨Z3696,Z7703,Z3696,Z3696⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4910 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1948,(R Z5496 u120 120),Z1948,Z1948⟩,⟨(R Z2744 u61 61),Z6908,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3877⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4182 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1232 u120 120),(R (R Z5066 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u74 Z2175 74) 108),(R Z5723 u107 107),(R u108 (R u74 Z2175 74) 108),(R u108 (R u74 Z2175 74) 108)⟩,⟨(R u62 Z3192 62),(R Z7271 u55 55),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4594 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1654 u94 94),(R (R Z5166 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2408,(R Z5819 u117 117),Z2408,Z2408⟩,⟨Z3505,Z7534,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z4839 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z5287,Z1818,Z1818⟩,⟨(R Z2634 u55 55),Z6813,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3742,(R Z7745 u28 28),Z3742,Z3742⟩⟩,⟨⟨Z1027,Z4930,Z1027,Z1027⟩,⟨Z1974,Z5609,Z1974,Z1974⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6972 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨Z2024,Z5636,Z2024,Z2024⟩,⟨(R u57 Z2940 57),Z7014,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,Z4350,Z268,Z268⟩,⟨(R Z1391 u89 89),(R (R Z5117 u20 20) u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2297,(R Z5750 u120 120),Z2297,Z2297⟩,⟨Z3327,Z7378,Z3327,Z3327⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4712 u117 117) u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5854 u120 120),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3616,(R Z7595 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z776,(R Z4866 u76 76),Z776,Z776⟩,⟨(R u108 Z1853 108),Z5456,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2663,Z6849,Z2663,Z2663⟩,⟨Z3805,Z7774,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4138 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z5027 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z5666,Z2069,Z2069⟩,⟨(R u57 Z3021 57),(R Z7195 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4455 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1521 u26 26) u29 29),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2348,Z5772,Z2348,Z2348⟩,⟨Z3380,(R (R Z7451 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1751,Z5248,Z1751,Z1751⟩,⟨(R u121 Z2535 121),Z6723,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R Z7650 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4885 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R (R Z5478 u107 107) u120 120),Z1919,Z1919⟩,⟨Z2695,Z6875,Z2695,Z2695⟩,⟨Z3859,Z7825,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4166 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R Z5047 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R Z5702 u117 117) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3102,(R Z7249 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z335 7),(R Z4540 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1608,(R (R Z5152 u20 20) u84 84),Z1608,Z1608⟩,⟨(R u126 Z2386 126),(R (R Z5798 u107 107) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,(R Z7491 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z655,(R (R Z4781 u76 76) u120 120),Z655,Z655⟩,⟨Z1779,Z5271,Z1779,Z1779⟩,⟨Z2596,(R Z6786 u80 80),Z2596,Z2596⟩,⟨Z3712,Z7725,Z3712,Z3712⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4914 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1953,(R Z5506 u120 120),Z1953,Z1953⟩,⟨(R u62 Z2777 62),Z6914,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3881⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4218 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2206,(R Z5728 u117 117),Z2206,Z2206⟩,⟨(R u126 Z3202 126),Z7278,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4607 u107 107) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1659,(R (R Z5170 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u63 Z2418 63),(R Z5824 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3527,Z7547,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),(R Z4844 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,Z5292,Z1824,Z1824⟩,⟨Z2643,(R Z6819 u28 28),Z2643,Z2643⟩,⟨Z3760,(R Z7749 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u93 Z1054 93),Z4935,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),(R Z5614 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6983,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4003 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,(R Z5009 u120 120),Z1109,Z1109⟩,⟨Z2042,(R Z5644 u120 120),Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7029,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,Z4362,Z287,Z287⟩,⟨Z1427,(R (R Z5121 u20 20) u84 84),Z1427,Z1427⟩,⟨(R Z2319 u61 61),(R Z5756 u107 107),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3339,(R Z7420 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z503,(R Z4741 u76 76),Z503,Z503⟩,⟨Z1734,(R Z5219 u120 120),Z1734,Z1734⟩,⟨(R u108 Z2481 108),(R Z5860 u120 120),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3620,Z7607,Z3620,Z3620⟩⟩,⟨⟨Z782,(R (R Z4871 u76 76) u107 107),Z782,Z782⟩,⟨(R u108 Z1859 108),Z5462,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2667,Z6857,Z2667,Z2667⟩,⟨Z3823,(R Z7790 u55 55),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4144 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),(R Z5032 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),(R (R Z5676 u107 107) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7204,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4475,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 Z1571 63),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2358 62),(R Z5779 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,(R Z7465 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1756,(R Z5254 u117 117),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6728,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7680,Z3670,Z3670⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4891 u76 76) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1923 u117 117),(R Z5484 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6882 u55 55),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3863,(R Z7832 u55 55),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4171 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5054 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2157 u44 44),Z5709,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3106,(R Z7255 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z339 7),(R Z4554 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R (R Z5804 u107 107) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,Z7510,Z3458,Z3458⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4829 u76 76) u107 107),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1792,(R Z5277 u107 107),Z1792,Z1792⟩,⟨Z2605,(R (R Z6792 u55 55) u80 80),Z2605,Z2605⟩,⟨Z3719,(R Z7734 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z954,(R (R (R Z4918 u20 20) u84 84) u120 120),Z954,Z954⟩,⟨Z1961,(R Z5594 u117 117),Z1961,Z1961⟩,⟨(R u62 Z2786 62),Z6926,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4239 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1358,(R (R Z5091 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2213 u44 44),(R Z5734 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z7290,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4623,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u65 Z1689 65),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5832 u117 117) u120 120),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3545,(R Z7560 u55 55),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z4849 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R Z5299 u117 117),Z1831,Z1831⟩,⟨Z2647,(R Z6829 u28 28),Z2647,Z2647⟩,⟨Z3775,(R Z7754 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z1077,Z4979,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5619 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2894,(R Z6993 u28 28),Z2894,Z2894⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4035 u76 76) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1087,Z4985,Z1087,Z1087⟩,⟨(R u71 Z2013 71),Z5626,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2902 u55 55) u64 64),(R Z6999 u28 28),(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4322,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,(R (R Z5096 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 Z2285 108),(R Z5740 u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3302 126),(R Z7322 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4654,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u65 Z1700 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2453 u107 107) u127 127),Z5841,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3579,(R Z7587 u55 55),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4855 u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1846 108),(R (R Z5307 u117 117) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2655,(R Z6840 u28 28),Z2655,Z2655⟩,⟨Z3784,(R (R Z7762 u28 28) u55 55),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4114,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,(R Z5018 u120 120),Z1121,Z1121⟩,⟨Z2053,Z5655,Z2053,Z2053⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7175,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z292,Z4431,Z292,Z292⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5127 u20 20) u84 84),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2336,Z5762,Z2336,Z2336⟩,⟨Z3355,(R Z7442 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4746 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1740,(R Z5238 u107 107),Z1740,Z1740⟩,⟨(R u108 Z2491 108),(R Z6305 u80 80),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3641,Z7625,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z825 1),(R Z4877 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z5470 u120 120),Z1871,Z1871⟩,⟨Z2674,Z6863,Z2674,Z2674⟩,⟨Z3830,Z7801,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1165 71),(R Z5038 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z5693,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z7224,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4494,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1582 93),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 Z2367 62),(R Z5790 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,(R Z7472 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u93 Z635 93),(R Z4771 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1762,Z5262,Z1762,Z1762⟩,⟨Z2582,Z6761,Z2582,Z2582⟩,⟨Z3689,Z7697,Z3689,Z3689⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4906 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1936,(R Z5491 u120 120),Z1936,Z1936⟩,⟨(R (R Z2740 u55 55) u61 61),Z6905,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3874,(R Z7852 u55 55),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4179 u20 20) u84 84) u120 120),Z156,Z156⟩,⟨(R Z1229 u84 84),(R (R Z5063 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u74 Z2166 74) 108),Z5715,(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,⟨(R u108 Z3117 108),Z7267,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4579 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1639,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),Z1639,Z1639⟩,⟨(R u63 Z2404 63),(R (R Z5814 u107 107) u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3489,(R Z7526 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4835 u76 76) u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1815 u107 107),(R Z5283 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2612 u122 122),(R Z6808 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3738,(R Z7741 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R Z967 u84 84),Z4926,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1971,(R Z5605 u120 120),Z1971,Z1971⟩,⟨(R u126 Z2815 126),Z6957,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4051 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1100,Z4991,Z1100,Z1100⟩,⟨(R u71 Z2021 71),Z5632,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2936 57),Z7007,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4339,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1388 u89 89),(R (R Z5100 u20 20) u84 84),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5745,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3317,Z7338,Z3317,Z3317⟩⟩,⟨⟨(R u74 Z484 74),(R Z4679 u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1706,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1706,Z1706⟩,⟨Z2463,(R Z5848 u117 117),Z2463,Z2463⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z771,(R Z4862 u76 76),Z771,Z771⟩,⟨Z1850,Z5446,Z1850,Z1850⟩,⟨Z2660,(R Z6846 u28 28),Z2660,Z2660⟩,⟨Z3795,Z7769,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4130 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R Z5023 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,Z5661,Z2058,Z2058⟩,⟨Z3018,(R (R Z7192 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z296,Z4439,Z296,Z296⟩,⟨(R u62 Z1515 62),(R (R Z5131 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2345 u125 125),Z5768,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,(R (R Z7446 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z551,(R (R (R Z4755 u20 20) u76 76) u84 84),Z551,Z551⟩,⟨Z1746,(R Z5243 u117 117),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6617,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z7634,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R Z4881 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z5475 u107 107),Z1899,Z1899⟩,⟨Z2683,(R Z6868 u55 55),Z2683,Z2683⟩,⟨Z3840,(R Z7811 u55 55),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4162 u20 20) u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1172 71),(R Z5043 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5698 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7246,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4523,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1591 93),(R (R Z5149 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2380 126),(R Z5794 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,(R (R Z7482 u55 55) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z647,(R Z4777 u76 76),Z647,Z647⟩,⟨Z1770,(R Z5268 u107 107),Z1770,Z1770⟩,⟨Z2589,Z6771,Z2589,Z2589⟩,⟨Z3707,Z7709,Z3707,Z3707⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4911 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1949,(R Z5500 u120 120),Z1949,Z1949⟩,⟨(R (R Z2745 u55 55) u61 61),Z6909,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4183 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5067 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u74 Z2177 74) 108),Z5725,(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,⟨(R u62 Z3193 62),Z7273,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4595 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5167 u20 20) u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u63 Z2409 63),(R Z5820 u120 120),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3519,Z7537,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4840 u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5288 u117 117),Z1819,Z1819⟩,⟨(R Z2635 u55 55),Z6815,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3756,(R Z7746 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z1044 u29 29),Z4931,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1975,Z5610,Z1975,Z1975⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6973,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4079,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,Z5004,Z1105,Z1105⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z7017,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R Z4355 u117 117),Z269,Z269⟩,⟨(R Z1393 u89 89),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2310,(R Z5753 u107 107),Z2310,Z2310⟩,⟨Z3333,(R Z7397 u55 55),Z3333,Z3333⟩⟩,⟨⟨Z493,(R (R (R Z4733 u20 20) u76 76) u84 84),Z493,Z493⟩,⟨Z1724,(R Z5213 u107 107),Z1724,Z1724⟩,⟨(R Z2478 u64 64),Z5855,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3617,(R (R Z7596 u28 28) u55 55),Z3617,Z3617⟩⟩,⟨⟨Z777,(R (R Z4868 u76 76) u107 107),Z777,Z777⟩,⟨(R u108 Z1855 108),Z5457,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2664,Z6851,Z2664,Z2664⟩,⟨Z3806,Z7777,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4139 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z5029,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z5670,Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z7199 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4459 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1553,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2351 62),(R Z5775 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,(R (R (R Z7452 u28 28) u55 55) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z599,Z599⟩,⟨Z1752,(R Z5249 u107 107),Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6724,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z7659 u55 55),Z3661,Z3661⟩⟩,⟨⟨(R Z859 u89 89),(R (R Z4886 u76 76) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1920 u117 117),(R Z5479 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2700,Z6876,Z2700,Z2700⟩,⟨Z3860,(R Z7826 u55 55),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4167 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1191,(R Z5048 u120 120),Z1191,Z1191⟩,⟨(R u121 Z2128 121),(R Z5703 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3103 108),(R Z7250 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4542 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1609,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1609,Z1609⟩,⟨(R u126 Z2388 126),(R (R Z5799 u107 107) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,Z7492,Z3454,Z3454⟩⟩,⟨⟨Z666,(R Z4782 u76 76),Z666,Z666⟩,⟨Z1787,(R Z5273 u117 117),Z1787,Z1787⟩,⟨Z2598,(R Z6788 u80 80),Z2598,Z2598⟩,⟨Z3713,(R Z7731 u55 55),Z3713,Z3713⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4915 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,Z5588,Z1954,Z1954⟩,⟨(R u62 Z2780 62),(R Z6916 u55 55),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3882⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4219 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5071 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2207,(R Z5729 u120 120),Z2207,Z2207⟩,⟨(R u126 Z3207 126),Z7280,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R (R Z4610 u107 107) u120 120),Z387,Z387⟩,⟨(R u1 Z1663 1),(R (R Z5172 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2420 63),(R Z5825 u120 120),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3528,Z7549,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4845 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z5294 u117 117),Z1825,Z1825⟩,⟨Z2644,Z6821,Z2644,Z2644⟩,⟨Z3762,(R Z7751 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u93 Z1060 93),Z4960,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1984 7),Z5615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6990,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z5010,Z1112,Z1112⟩,⟨Z2044,(R (R Z5647 u117 117) u120 120),Z2044,Z2044⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7030 u55 55),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z288,Z4422,Z288,Z288⟩,⟨(R u90 Z1433 90),(R (R Z5122 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2320 u61 61),(R (R Z5757 u107 107) u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3341,(R Z7421 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z514,(R (R Z4742 u76 76) u107 107),Z514,Z514⟩,⟨Z1735,Z5220,Z1735,Z1735⟩,⟨Z2482,(R (R Z5863 u117 117) u120 120),Z2482,Z2482⟩,⟨Z3632,Z7609,Z3632,Z3632⟩⟩,⟨⟨Z783,(R (R (R Z4872 u76 76) u107 107) u117 117),Z783,Z783⟩,⟨(R u108 Z1861 108),Z5465,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2668,Z6858,Z2668,Z2668⟩,⟨Z3826,(R Z7795 u55 55),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4146 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z5033 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R (R Z5677 u107 107) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3032 57),Z7206,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4478 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 Z1572 63),(R (R Z5140 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2360 62),(R (R Z5783 u117 117) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z7466 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1757,(R Z5255 u120 120),Z1757,Z1757⟩,⟨(R Z2556 u117 117),(R Z6754 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3671,(R Z7688 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R (R Z890 u20 20) u26 26),(R (R Z4895 u76 76) u120 120),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1924,(R Z5485 u120 120),Z1924,Z1924⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6883 u55 55),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3864,(R Z7841 u55 55),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5058 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2159 u10 10) u44 44),Z5710,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u108 Z3107 108),(R (R Z7256 u28 28) u55 55),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z340 7),Z4562,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1630 u64 64),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2394 126),(R Z5805 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,Z7513,Z3469,Z3469⟩⟩,⟨⟨Z676,(R Z4830 u76 76),Z676,Z676⟩,⟨Z1794,(R Z5278 u107 107),Z1794,Z1794⟩,⟨(R Z2607 u122 122),Z6798,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3722,(R Z7736 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z958,(R (R Z4919 u20 20) u84 84),Z958,Z958⟩,⟨Z1962,(R Z5595 u120 120),Z1962,Z1962⟩,⟨(R u62 Z2787 62),(R Z6940 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3886⟩⟩,⟨⟨⟨Z194,(R Z4240 u117 117),Z194,Z194⟩,⟨(R Z1364 u28 28),(R (R Z5092 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2214 u44 44),(R Z5735 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7291 u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4625,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u65 Z1692 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2449 u107 107),(R Z5833 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3548,(R Z7566 u55 55),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4850 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,(R Z5300 u120 120),Z1834,Z1834⟩,⟨Z2648,Z6832,Z2648,Z2648⟩,⟨Z3776,(R Z7757 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z1078,Z4980,Z1078,Z1078⟩,⟨(R u7 Z1995 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,(R Z6994 u28 28),Z2897,Z2897⟩,(R Z4018 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31387 ok31387)
