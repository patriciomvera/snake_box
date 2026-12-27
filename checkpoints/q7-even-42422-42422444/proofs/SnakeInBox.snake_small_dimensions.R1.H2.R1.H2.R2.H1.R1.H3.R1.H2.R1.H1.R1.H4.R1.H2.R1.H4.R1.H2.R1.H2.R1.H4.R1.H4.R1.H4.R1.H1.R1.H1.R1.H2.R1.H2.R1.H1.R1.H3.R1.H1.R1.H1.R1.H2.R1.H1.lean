import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 7453367402570055188518) (lf 57349)) (node (lf 2885984291) (lf 1035937872303685656) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 131953610063926) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497435301) (lf 7305703361494888349704) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695816810634) (lf 7379535384781250838556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898083468) (lf 136352327729216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 1044926382410612748) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 128654404313194) (lf 12013707411) (lf 12013707411)) (node (lf 12349489300) (lf 1035927976698888232) (lf 12349489300) (lf 12349489300)) (node (lf 6376054855) (lf 125359358771296) (lf 6376054855) (lf 6376054855)) (node (lf 679987) (lf 6051252714582900473878) (lf 679987) (lf 679987))) (node (node (lf 8043618171440365453450) (lf 837755296490422296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033730115) (lf 1035930180420157498) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 1044912088490803208) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 6125057710773940551712) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3473755) (lf 7674755355251759988778) (lf 1597573)) (node (lf 55528088969221) (lf 16643981336) (lf 55528088969221) (lf 55528088969221)) (node (lf 1044945627757707400) (lf 8412580091001303466042) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407277777095) (lf 8781532959386884407304) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887580933094851559428) (lf 9060024344) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719403) (lf 9150449837458353291292) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 8043699260418551283784) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929871) (lf 8781559983183671934988) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1237015) (lf 1026922978950807610) (lf 1237015) (lf 1237015)) (node (lf 12282388631) (lf 1116998268757737512) (lf 12282388631) (lf 12282388631)) (node (lf 8120967255) (lf 9150593986731289870426) (lf 8120967255) (lf 8120967255)) (node (lf 2040040) (lf 7674593214670058078230) (lf 2040040) (lf 2040040))) (node (node (lf 121506572230805) (lf 119852807553048) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505150531) (lf 1035940076024807500) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967070879) (lf 5903633718300100444168) (lf 14967070879) (lf 14967070879)) (node (lf 3211553) (lf 7674638256163890004000) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 8191264192615101841456) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 1080989262411497496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 8265123232001670463546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803301) (lf 6051198665889813790732) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 385035) (lf 128651921014808) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 136349911810076) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 8855473093253559795784) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 7453178241490100633620) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551422750854) (lf 1026932874555457612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550758555) (lf 15301640232) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357961242) (lf 9150666053121420951658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 1044942875756363798) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 136350985551896) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 1117015864433901664) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958095056) (lf 6125039683181291503624) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244331) (lf 1044949473497317408) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 7453376426261984362564) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1080949679992406044) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 7896107289032050409536) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407546245323) (lf 7674521151578461880332) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1140957193) (lf 123154362794024) (lf 1140957193) (lf 1140957193)) (node (lf 131954281685166) (lf 102266124582952) (lf 131954281685166) (lf 131954281685166)) (node (lf 1080978823360118984) (lf 9150611993433217990732) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057856689) (lf 7453250299084138692628) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673615379) (lf 1117010364392734806) (lf 32437673615379) (lf 32437673615379)) (node (lf 864793395251757214) (lf 1080990361923141672) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 6510321741) (lf 909818392448942118) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 7674566195271317061658) (lf 3293449) (lf 3293449))) (node (node (lf 35736342700049) (lf 1116994970222805016) (lf 35736342700049) (lf 35736342700049)) (node (lf 127008023060679) (lf 105565330604086) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442819) (lf 1044925282630533128) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 7674755351953225105444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3490125) (lf 1044943976341749798) (lf 548869)) (node (lf 6644129827) (lf 963882476215304216) (lf 6644129827) (lf 6644129827)) (node (lf 128106595147973) (lf 9150548930943806783542) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062975421309026468) (lf 8781442887394336833544) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 109960357789828) (lf 3187075) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125925) (lf 8264979100320919928860) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 8412724209487914467392) (lf 6376005711) (lf 6376005711)) (node (lf 15906726117) (lf 1044931879968833548) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 837769595577647158) (lf 14161207443) (lf 14161207443)) (node (lf 1396146124410372118) (lf 918836583665713192) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 52232641372183) (lf 136354475212896) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7231844335302459260950) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 963856087935844376) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 900825490133680192) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 6051198663690790535176) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 1044925284241145888) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3277151) (lf 1044949474168406058) (lf 1204363)) (node (lf 11611185315) (lf 1053959967663112216) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 112162668904506) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 1044943974328483848) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 102263641554968) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 112160655638556) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 123158724870216) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143666798638) (lf 6124994653782087483412) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84022336846697872777953286) (lf 900825487650652224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 1008916274136809512) (lf 16711622839) (lf 16711622839)) (node (lf 8120885273) (lf 9150639022727563657306) (lf 8120885273) (lf 8120885273)) (node (lf 1007707) (lf 7231916392896497319958) (lf 1007707) (lf 1007707))) (node (node (lf 121506840682637) (lf 136347495235608) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 14631141466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 828744803935240200) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 127555698163744) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 936856486981271620) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1117019159478976536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 9150566947541339553850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063176) (lf 828743704692031500) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 647215) (lf 900805696441352220) (lf 647215) (lf 647215)) (node (lf 62126769446929) (lf 8412724189696705167388) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 125358016593996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 6493974571253223391252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768329) (lf 15033491552) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575901) (lf 16643981352) (lf 4362575901) (lf 4362575901)) (node (lf 122610245066955) (lf 909801899774525448) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 7674755344256643710998) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 12214255640) (lf 1319071) (lf 1319071)) (node (lf 56630687883331) (lf 1080990365949755494) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709823778976) (lf 7305631303900850290696) (lf 123709823778976) (lf 123709823778976)) (node (lf 3178801) (lf 7674593222366639472676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3482023) (lf 8781541999571487998020) (lf 319495)) (node (lf 10994736874783047434250) (lf 864785696924631068) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301381) (lf 8855337980866691924032) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411962027) (lf 7305604284502109274124) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 128651921014824) (lf 2214731785) (lf 2214731785)) (node (lf 1532083) (lf 1409064) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 9150639015030982262860) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 7305793440084505690132) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85232590831888008332066826) (lf 1035953267949748324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223011888) (lf 837769597792239670) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832853197) (lf 127555160989744) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 7453232287984164061210) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919787536) (lf 963875879145439256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486430125394151096454) (lf 109963377180726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418382426180) (lf 7305658325498614562824) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473729) (lf 7453250308979743342630) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 8781559997477323096102) (lf 286739)) (node (lf 15235063971) (lf 1080976068271767576) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 9150611981338590085174) (lf 128106595147913) (lf 128106595147913)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 7379562406379015110684) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 8855464081656258527296) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 7305793435686459179020) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 1008906381149601846) (lf 1220629) (lf 1220629)) (node (lf 1396180759362191382) (lf 1035930175722176552) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 118211661586583) (lf 136354877866086) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 1044923084546768918) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237069837) (lf 1080949679992307736) (lf 51129237069837) (lf 51129237069837)) (node (lf 13624729795) (lf 1035933478955040832) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 7231790284410349322248) (lf 15101321431) (lf 15101321431)) (node (lf 3162395) (lf 7453232291282698944544) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1071957878195994672) (lf 1597587)) (node (lf 15369347237) (lf 1117012562409111576) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 117660227125306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071984270166769830) (lf 8781559980984648679432) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 774704907278172292) (lf 112159246352408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450159) (lf 9150503880653881835548) (lf 1450159) (lf 1450159)) (node (lf 44535523156041) (lf 131954818023496) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194347) (lf 7453160227091591118868) (lf 16175194347) (lf 16175194347))) (node (node (lf 84023517546408279781031942) (lf 13422878792) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1008918473160097832) (lf 1531963) (lf 1531963)) (node (lf 8120770585) (lf 9150666047623862812768) (lf 8120770585) (lf 8120770585)) (node (lf 893021) (lf 1044931880639922198) (lf 893021) (lf 893021))) (node (node (lf 990879889489084556) (lf 109962706092056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026932878649893058) (lf 15704883306) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6510321745) (lf 7674521149379438624776) (lf 6510321745) (lf 6510321745)) (node (lf 3260711) (lf 1044942876427452448) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 999907981276201030) (lf 11074084997)) (node (lf 26940786663461) (lf 819740897712603164) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 9150611983537613340730) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465800) (lf 7674512144379207122956) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1695883) (lf 11543830568) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491159056) (lf 8486529180390187106332) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085573321) (lf 136353133035596) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792527724592) (lf 7674566191972782178324) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2214797333) (lf 16107233392) (lf 2214797333) (lf 2214797333)) (node (lf 1581239) (lf 1053962166686400552) (lf 1581239) (lf 1581239)) (node (lf 999920078253867162) (lf 738672810515529750) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 1044949472826228758) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 1080963973643681816) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 1117024660526923888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181492323) (lf 6125057697579801018376) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 7305703376888051138596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1044946177512521798) (lf 1368199)) (node (lf 129204361732267) (lf 1053936881274535964) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 8855355995265201438784) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458690218) (lf 6125039685380314759180) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5436088337) (lf 136348770959400) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 125355869110312) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 126458199326806) (lf 14698602707) (lf 14698602707)) (node (lf 1007735) (lf 7453376399873705295892) (lf 1007735) (lf 1007735))) (node (node (lf 120407194837147) (lf 1080990363466727526) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187618913386528) (lf 12215222326) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832738461) (lf 5460866824533992112136) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 909828290133966874) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 1053947873035026456) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 130307766132963) (lf 1044926382142177288) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227973) (lf 7453277330577507614758) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 7453277332776530870314) (lf 1106053)) (node (lf 12013887651) (lf 15301640216) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035209) (lf 9150666024534118629430) (lf 128107132035209) (lf 128107132035209)) (node (lf 13208400242012120989734) (lf 7453367386077380771848) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1269899) (lf 3539325) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 8265006121918684200988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644900102929465414) (lf 9150639008433912496192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 1044943974596919308) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243008891927830532) (lf 1080963975456096310) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12416639143) (lf 900825483422728232) (lf 12416639143) (lf 12416639143)) (node (lf 118211594469526) (lf 9150611998930776129622) (lf 118211594469526) (lf 118211594469526)) (node (lf 7986798647) (lf 7453223278585886048278) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 105557411561496) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 1080973873275338824) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099727) (lf 8191020976244990836744) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326235) (lf 7453250305681208459296) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3391845) (lf 7453376415266868084784) (lf 872488965)) (node (lf 30239724216359) (lf 1080987063388209176) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243971) (lf 128655343566906) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608659657) (lf 1044957168468213768) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046286980775231620) (lf 119855827861528) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 125354795368476) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 8634040106774604464200) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943847) (lf 6051225691885624573972) (lf 16040943847) (lf 16040943847))) (node (node (lf 819742003734659206) (lf 1008916276754251848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104750433446281258) (lf 1117004865827602472) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 52232909905947) (lf 9150639028225121796196) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941725) (lf 127555698081814) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 125355869110296) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 1008926174841929818) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212113) (lf 6125012661583527231496) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 7674755349754201849888) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 127556906319946) (lf 13221601413)) (node (lf 1333091880732508196) (lf 10469310492) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344827939109294114947084) (lf 9150639005135377612858) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030076604459) (lf 6493929530858903093260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 112159246352424) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 9150620974244193681436) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 9150593979034708475980) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 7453223277486374420500) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 32437673631771) (lf 1008923973335646294) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532079) (lf 1117015860944044072) (lf 1532079) (lf 1532079)) (node (lf 1810525) (lf 792721503602212896) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 6493974574551758274586) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 981886979388424216) (lf 1318945) (lf 1318945)) (node (lf 118210990497987) (lf 8486340043499488362550) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369789603) (lf 7305649318299359805448) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 909828290805055524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926016521) (lf 3539315) (lf 1044949476315889738) (lf 40134926016521)) (node (lf 129204361715875) (lf 7084369465202851627036) (lf 129204361715875) (lf 129204361715875)) (node (lf 8117504253868195217548) (lf 125357211287616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 7453205258689818394636) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 109962706640968) (lf 1812111379) (lf 1812111379)) (node (lf 12416606357) (lf 837769590141796392) (lf 12416606357) (lf 12416606357)) (node (lf 14698569875) (lf 123159932829786) (lf 14698569875) (lf 14698569875)) (node (lf 1007715) (lf 8781559987581718446100) (lf 1007715) (lf 1007715))) (node (node (lf 120409073868947) (lf 1117024658312331376) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 864793394579767354) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034767) (lf 6493884492663606050824) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 8191264180520473935898) (lf 3293455) (lf 3293455))) (node (node (lf 123158188531870) (lf 13422362648) (lf 123158188531870) (lf 123158188531870)) (node (lf 5436416071) (lf 123157516910646) (lf 5436416071) (lf 5436416071)) (node (lf 125909316706469) (lf 7453250292487068925960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 909828290939273254) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 7674728331454972461094) (lf 90117)) (node (lf 2886000675) (lf 1053952271081603096) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 136351656640566) (lf 4899512329) (lf 4899512329)) (node (lf 1062977070778040516) (lf 7453277314084833198088) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 102265050841116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 9150548936441364922432) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 7453250294686092181516) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 131952939163760) (lf 14161191059) (lf 14161191059)) (node (lf 11946721428) (lf 1080963973643681832) (lf 11946721428) (lf 11946721428)) (node (lf 6376054807) (lf 126458870415456) (lf 6376054807) (lf 6376054807)) (node (lf 111830139851395718072385586) (lf 6125039690877872898070) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 864776894657298456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5570601027) (lf 1053944578929672250) (lf 5570601027) (lf 5570601027)) (node (lf 12913153249393756454942) (lf 5534689829625983565832) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326229) (lf 6493992592248802672672) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3490139) (lf 8191264189316566958122) (lf 1204359)) (node (lf 1315073083908046852) (lf 1008923970718318616) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1044949476249747592) (lf 8855301948771138011194) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407277777063) (lf 7453376393276635529224) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000833945388945089052676) (lf 11543830552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 7527172387765978988572) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8486421118188385828936) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897103) (lf 1044949472155140108) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 30238650343447) (lf 1053944576715079738) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282290327) (lf 918844280247222312) (lf 12282290327) (lf 12282290327)) (node (lf 6510272537) (lf 9150612001129799385178) (lf 6510272537) (lf 6510272537)) (node (lf 16712007864) (lf 8191102048734865047574) (lf 16712007864) (lf 16712007864))) (node (node (lf 121506572230797) (lf 123151745089560) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 1080976072298594380) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038159) (lf 6051207670890045292552) (lf 14967038159) (lf 14967038159)) (node (lf 3244321) (lf 1044931881311010848) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 1044946176036126768) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1117018059967332376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 8486484160886587736122) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 6124985642184786214924) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 385031) (lf 131950455947288) (lf 385031) (lf 385031)) (node (lf 35737416622121) (lf 8634040082585348653084) (lf 35737416622121) (lf 35737416622121)) (node (lf 101553310987325458780586000) (lf 8855491107652069310536) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8855513644349823500462) (lf 7674539170375017906196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768341) (lf 1053954472319729740) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 15435874344) (lf 102816283967642) (lf 102816283967642)) (node (lf 104576584825608357357895706) (lf 675614719150833672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 7453376400973216923670) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 864791188308672536) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 1053967668673855588) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958095008) (lf 6493974564656153624584) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260715) (lf 7231871364596804927524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3408241) (lf 7674737355146901635140) (lf 1105927)) (node (lf 58827831894059) (lf 1116978477548240924) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849541) (lf 8265042170506912530496) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407546245291) (lf 6051225687487578062860) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 2214731789) (lf 123154631229480) (lf 2214731789) (lf 2214731789)) (node (lf 131954281685164) (lf 105564659515432) (lf 131954281685164) (lf 131954281685164)) (node (lf 1080987069898670284) (lf 8855473095452583051340) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057660081) (lf 7453277320681902964756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738740763) (lf 1035951068658057312) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 1117019159478976552) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 127554489901094) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 6125057707475405668378) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293657) (lf 900825483422728216) (lf 53330676293657) (lf 53330676293657)) (node (lf 118211393151171) (lf 8855301946572114755638) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442787) (lf 8781388844198808289288) (lf 15772442787) (lf 15772442787)) (node (lf 3375425) (lf 1044946175230820388) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 7674755353052736733222) (lf 155659)) (node (lf 11208532131) (lf 1026932871938015256) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 9150593966940080570422) (lf 110514274869385) (lf 110514274869385)) (node (lf 1062977070777794724) (lf 882806691161735176) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125901) (lf 8412553052910864777244) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 8634085138372831739968) (lf 7449747535) (lf 7449747535)) (node (lf 15906726093) (lf 882806691430170636) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 918834388870463542) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289702) (lf 12482723880) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 65426780905495) (lf 131956697071716) (lf 65426780905495) (lf 65426780905495)) (node (lf 15168323762) (lf 7305631311597431685142) (lf 15168323762) (lf 15168323762))) (node (node (lf 15944730714125) (lf 1026906483658555416) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 12886310976) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 6124985639985762959368) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 6494001599448057430048) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3318163) (lf 891813893100847152) (lf 1335435)) (node (lf 125905692565667) (lf 1080981565829988376) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 8412634134196832010298) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071984270166999238) (lf 7674755336560062316552) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112710479093893) (lf 105562176487448) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 8412634117704157593628) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 125357748158536) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143398363182) (lf 6493929535256949604372) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84023517438318590189256710) (lf 12886007872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 1053952271081603112) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967241) (lf 9150666044325327929434) (lf 8120967241) (lf 8120967241)) (node (lf 1007675) (lf 7305703369191469744150) (lf 1007675) (lf 1007675))) (node (node (lf 121506572181645) (lf 100067101294616) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571876035) (lf 15033794656) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510338129) (lf 7231799291609604079624) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 7305793446681575456800) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3539303) (lf 127556503666756) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1080992560946429976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 8412724206189379584058) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 7231790286609372577804) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81605370723245044590002182) (lf 10470121500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 8634085118581622439964) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912858317001) (lf 126457528238156) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722499121) (lf 7231844334202947633172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2214797335) (lf 15033524320) (lf 2214797335) (lf 2214797335)) (node (lf 12953542831) (lf 1117010363385823272) (lf 12953542831) (lf 12953542831)) (node (lf 122610245066907) (lf 666609718516678668) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 8191264178321450680342) (lf 3260675) (lf 3260675))) (node (node (lf 14966595743) (lf 963870381587218456) (lf 14966595743) (lf 14966595743)) (node (lf 56630687948871) (lf 1117019162968784998) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859683) (lf 7453205256490795139080) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 1044926384021225508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3506545) (lf 7674755369545411149892) (lf 581639)) (node (lf 10994736881380318601226) (lf 11544002588) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 130306155323589) (lf 9150485886046581620800) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411765419) (lf 7453178237092054122508) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 128652189450280) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 117659287601192) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 9150666036628746534988) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 7453367392674450538516) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590957989897410068490) (lf 1053967666190827620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223011872) (lf 864791195556511798) (lf 175926223011872) (lf 175926223011872)) (node (lf 14832853149) (lf 111063023394890) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 1044926383350136858) (lf 3260685) (lf 3260685))) (node (node (lf 106113677910173) (lf 1008911876090232856) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134604257418382426148) (lf 7453232278088559411208) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522881) (lf 828759099599880230) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 8191291208715307974694) (lf 548883)) (node (lf 11476983971) (lf 14362001432) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035269) (lf 8855473083357955145782) (lf 128107132035269) (lf 128107132035269)) (node (lf 65427854647335) (lf 127555697967112) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 352267) (lf 3441021) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 105563585773596) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 9150611986836148224064) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 7453367388276404027404) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182728842672787832836) (lf 1026920779927552054) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639155) (lf 1053944574500093992) (lf 12416639155) (lf 12416639155)) (node (lf 122609976533143) (lf 131957099724906) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 6125057705276382412822) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 11543052312) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1116998272247857216) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 7305577260705321746440) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 7674593220167616217120) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7305793455477668479024) (lf 1597603)) (node (lf 15369281669) (lf 1026943867054456856) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 119859250413626) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071983720075411622) (lf 8191291192222633558024) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918820095354028164) (lf 1105944) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040468655) (lf 117658213859356) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412365) (lf 136352864600136) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 7674521155976508391444) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532435) (lf 13422362635) (lf 118208171532435) (lf 118208171532435)) (node (lf 33539064487963) (lf 1026932871938015272) (lf 33539064487963) (lf 33539064487963)) (node (lf 12691900407449786056728) (lf 8855473108646722584676) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 892989) (lf 8781442895090918227990) (lf 892989) (lf 892989))) (node (node (lf 990878240020267148) (lf 1409048) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 918844288368394372) (lf 16107536496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510321697) (lf 1044917586049024008) (lf 6510321697) (lf 6510321697)) (node (lf 3309863) (lf 7453376406470775062560) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 127556637884486) (lf 13221568645)) (node (lf 22542605918217) (lf 837755296490520604) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 8855473085556978401338) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621449416) (lf 8191020978444014092300) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1302663) (lf 11543863336) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 8634103132980131954716) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595529) (lf 8412697194487219961932) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 1044923084412551188) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677893641) (lf 16107266160) (lf 1677893641) (lf 1677893641)) (node (lf 1581231) (lf 1080983764853276712) (lf 1581231) (lf 1581231)) (node (lf 999920078253801626) (lf 792716006044074006) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 1044957169407737878) (lf 3482023) (lf 3482023))) (node (node (lf 1302679) (lf 864793387331960856) (lf 1302679) (lf 1302679)) (node (lf 98531217821735768226848774) (lf 7084387493895012302902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 6272631650169745866760) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 7453277329477995986980) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3424627) (lf 8191291226307494019142) (lf 1630343)) (node (lf 102815948431523) (lf 1080958479038808092) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793800333) (lf 9150503900445091135552) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458493610) (lf 6493974566855176880140) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5436219409) (lf 102266125246522) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 126455380754472) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 128657222615126) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7674755343157132083220) (lf 974947) (lf 974947))) (node (node (lf 102814874558611) (lf 1080990363735162982) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526449) (lf 1035927981396901942) (lf 12953526449) (lf 12953526449)) (node (lf 1008927827197264028) (lf 5682227753418909384712) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3211535) (lf 1044942876024799258) (lf 3211535) (lf 3211535))) (node (node (lf 105563922088092) (lf 1080969471201902616) (lf 105563922088092) (lf 105563922088092)) (node (lf 44535120453701) (lf 8412634131997808754742) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425541) (lf 6494019600652427411464) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162439) (lf 7674638259462424887334) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 909828291207708714) (lf 1138821)) (node (lf 15235113123) (lf 15435874328) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747652) (lf 105565599039546) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407277777123) (lf 7674728314962298044424) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 8412580074508629049372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 9150666030031676768320) (lf 14027448523) (lf 14027448523)) (node (lf 8855504637150434525356) (lf 7674755338759085572108) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10537312403) (lf 1116992772206690358) (lf 10537312403) (lf 10537312403)) (node (lf 12416639127) (lf 12885426216) (lf 12416639127) (lf 12416639127)) (node (lf 122060220711062) (lf 8855473100950141190230) (lf 122060220711062) (lf 122060220711062)) (node (lf 7986667575) (lf 6494001593950499291158) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397517) (lf 109955994943512) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 13691617356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070935) (lf 1044916486537379848) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 7231916398394055458848) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 7674737344151785357360) (lf 1409359877)) (node (lf 56628540153895) (lf 1117015860944044056) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 131953878499386) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 5534689831825006821388) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 253969) (lf 123154362794008) (lf 253969) (lf 253969)) (node (lf 1433767) (lf 126454307012636) (lf 1433767) (lf 1433767)) (node (lf 62127843418185) (lf 8486484168583169130568) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943823) (lf 6125012668180596998164) (lf 16040943823) (lf 16040943823))) (node (node (lf 963857191810515078) (lf 1053952273296474184) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11585104750433446281242) (lf 14362001448) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 52232909840411) (lf 9150666049822886068324) (lf 52232909840411) (lf 52232909840411)) (node (lf 1933532) (lf 7305793441184017317910) (lf 1933532) (lf 1933532))) (node (node (lf 2214846487) (lf 126455380754456) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878649892996) (lf 1117012565899018330) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025212065) (lf 6493947543058389352456) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522857) (lf 8191264183819008819232) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1071967774337515594) (lf 11074183301)) (node (lf 1333088032240467976) (lf 1008892084880736284) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939107644646129676) (lf 9150666026733141884986) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261609034) (lf 7231799293808627335180) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695903) (lf 1105960) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 9150638988642703196188) (lf 105564995961004) (lf 105564995961004)) (node (lf 132506252353741) (lf 8486529206778466173004) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 6494001592850987663380) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437539397651) (lf 1035945571099918422) (lf 32437539397651) (lf 32437539397651)) (node (lf 1532063) (lf 1035953265466703912) (lf 1532063) (lf 1532063)) (node (lf 6510321755) (lf 909815093511405600) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 7231844337501482516506) (lf 3211529) (lf 3211529))) (node (node (lf 35736342732825) (lf 1026922976333217816) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007083520195) (lf 8855274924974350483510) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772475619) (lf 7453223270889304653832) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 127555698196516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 1071984268622544976) (lf 40134926082057)) (node (lf 129205167022243) (lf 100066027552796) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707800064226900869260) (lf 126456722931776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194667) (lf 7674566187574735667212) (lf 7584194667) (lf 7584194667))) (node (node (lf 1812127763) (lf 1409159) (lf 1812127763) (lf 1812127763)) (node (lf 12013838485) (lf 900819985864507432) (lf 12013838485) (lf 12013838485)) (node (lf 981902380672499858) (lf 125358956118106) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007667) (lf 1044949472692011028) (lf 1007667) (lf 1007667))) (node (node (lf 6862900449933387776138) (lf 85764591550488) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115221553312) (lf 900822191598796858) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690001951) (lf 7231754255613330292744) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326223) (lf 1044946174559731738) (lf 3326223) (lf 3326223))) (node (node (lf 123158188531868) (lf 963880277192015896) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535120453641) (lf 125356540198966) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132933) (lf 7674611221371986198536) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293511) (lf 127555698212902) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 7453376409769309945894) (lf 155653)) (node (lf 3422871587) (lf 1080973869248479256) (lf 3422871587) (lf 3422871587)) (node (lf 5436416009) (lf 8486466144289054965814) (lf 5436416009) (lf 5436416009)) (node (lf 1062977070778040484) (lf 7674638242969750470664) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 79791760605869320014209030) (lf 3473785) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8633913991695749628042) (lf 7896044218846057807900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 8265123235300205346880) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 7453277316283856453644) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 131952939196528) (lf 10403111059) (lf 10403111059)) (node (lf 12349374612) (lf 1116992771199516712) (lf 12349374612) (lf 12349374612)) (node (lf 5839052823) (lf 128657893703776) (lf 5839052823) (lf 5839052823)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 900805692213133336) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1080966176693944378) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393488019486) (lf 5682263782215928414216) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162391) (lf 7305649331493499338784) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3162463) (lf 1044946175633473578) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1026938369496236056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1044949476249731208) (lf 9150449853951027707962) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608413863) (lf 7674737322161552801800) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797105876965343236) (lf 11543863320) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 109961632350236) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 117661166649416) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143666995246) (lf 5903633724897170210836) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447000599) (lf 1116994970222804999) (lf 47832447000599) (lf 47832447000599)) (node (lf 828762948696850582) (lf 13422362664) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8120885321) (lf 8855473103149164445786) (lf 8120885321) (lf 8120885321)) (node (lf 2039992) (lf 6494019608349008805910) (lf 2039992) (lf 2039992))) (node (node (lf 88521223348365) (lf 126450682626072) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505150469) (lf 1117004869317623884) (lf 55530505150469) (lf 55530505150469)) (node (lf 14967038111) (lf 6124994647185017716744) (lf 14967038111) (lf 14967038111)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 8781560002974881234992) (lf 4630618117)) (node (lf 127005875298467) (lf 1053968763756265496) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 8634058113476532584506) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136904835899593) (lf 6272559594774731063308) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385055) (lf 136348502523928) (lf 385055) (lf 385055)) (node (lf 35737416572945) (lf 8412697168098940895260) (lf 35737416572945) (lf 35737416572945)) (node (lf 101553901283135817486237712) (lf 119860458373196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 6051252713483388846100) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 14362402902) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575931) (lf 15704342568) (lf 4362575931) (lf 4362575931)) (node (lf 104576584816600607743361050) (lf 792708309060026376) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 7674737329858134196246) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 900819985864507416) (lf 10805829787) (lf 10805829787)) (node (lf 47834057990211) (lf 1080989266438127716) (lf 47834057990211) (lf 47834057990211)) (node (lf 1013431976714698912) (lf 828750301493461000) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309867) (lf 7305658340891777351716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3441009) (lf 8191246189211708604484) (lf 73735)) (node (lf 58827831861283) (lf 819749700650844188) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871749) (lf 8486403099391829803072) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900334283) (lf 6125012663782550487052) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 3288473613) (lf 125353654517800) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 109962706092072) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898670280) (lf 9150621000632472748108) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 1044931880505704468) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738707987) (lf 1053965467436007520) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738221944865) (lf 1117021358502264872) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241755165) (lf 936845487368699952) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 6493992588950267789338) (lf 3178765) (lf 3178765))) (node (node (lf 87045020344130017658339344) (lf 918839882200645656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023044291) (lf 9150449851752004452406) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 6494001586253917896712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408193) (lf 8781559996377811468324) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 8191264187117543702566) (lf 286731)) (node (lf 11476967587) (lf 1035940071326973976) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 8486529194683838267446) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455))) (node (node (lf 13422895238) (lf 3375485) (lf 13422895238) (lf 13422895238)) (node (lf 97318390243469) (lf 8855274910680699322396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8855446067257749012544) (lf 5302214727) (lf 5302214727)) (node (lf 15906726061) (lf 909828289194442764) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161240211) (lf 12214951990) (lf 14161240211) (lf 14161240211)) (node (lf 1396180759362289686) (lf 981886979388424232) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122609976631495) (lf 136354743648356) (lf 122609976631495) (lf 122609976631495)) (node (lf 991349) (lf 7453205264187376533526) (lf 991349) (lf 991349))) (node (node (lf 51129237069845) (lf 1035913683047514136) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161584323) (lf 963875884916981824) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 6493920521460625080328) (lf 15101321435) (lf 15101321435)) (node (lf 3293463) (lf 7231871362397781671968) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3342687) (lf 909828291610361904) (lf 1597579)) (node (lf 15369281699) (lf 1026940568519524376) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 8855355991966666555450) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071984270166999206) (lf 8191264170624869285896) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552835717) (lf 105562444922904) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 8633995046589074866204) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 126457259802696) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 828744804740546580) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546404981246148614) (lf 12886040640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711688377) (lf 1080973869248479272) (lf 16711688377) (lf 16711688377)) (node (lf 6510157849) (lf 9150612004428334268512) (lf 6510157849) (lf 6510157849)) (node (lf 1007725) (lf 7453277321781414592534) (lf 1007725) (lf 1007725))) (node (node (lf 720662262378037388) (lf 102266124582936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840344261) (lf 15302230116) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338081) (lf 7305586267904576503816) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 7453367399271520305184) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 909835988728627270) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1117024657037197336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 9150593969139103825978) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461640) (lf 7305577262904345001996) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1302667) (lf 1026906486276390940) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795094032) (lf 8855446047466539712540) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 128656551526476) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792662171728) (lf 7305631310497920057364) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1677910025) (lf 15301959780) (lf 1677910025) (lf 1677910025)) (node (lf 12953542815) (lf 1008926169741606952) (lf 12953542815) (lf 12953542815)) (node (lf 122610245001371) (lf 666609718919331852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 1044946174291296278) (lf 3293443) (lf 3293443))) (node (node (lf 10671579287) (lf 1008906378532012056) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 1080992564973011050) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913040483) (lf 7674566185375712411656) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7453250307880231714852) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3539313) (lf 1044949475913236548) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1008900885000749084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 112163071557696) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 7674539165976971395084) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 131950724382760) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 119858310889512) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 123159664394326) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367650955440) (lf 7674728321559367811092) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 87421711769747) (lf 1080989263955099748) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187618913386528) (lf 900819992575541302) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305037) (lf 111063023444042) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 7453250302382673575962) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954589) (lf 1026926274868150296) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489772093574) (lf 8633977046484216512566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13134604253569890156580) (lf 7674593206973476683784) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3547567) (lf 7231916401692590342182) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3195219) (lf 1044949473899970598) (lf 548899)) (node (lf 12013854883) (lf 14630469656) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 9150620988537844842550) (lf 114912455598217) (lf 114912455598217)) (node (lf 13208400242012121219110) (lf 1071957875511640072) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 614411) (lf 3473789) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 7896071240443822080028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 8855473088855513284672) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 7453376395475658784780) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182728842672787832836) (lf 1035927979182309430) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 1080966172666970152) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060220809414) (lf 136355146301546) (lf 122060220809414) (lf 122060220809414)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 100059182333976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235342531) (lf 13423181896) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 7453151213295266594824) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 1044926383752790048) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7453367408067613327408) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1035951066443415576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509478091) (lf 123157785346106) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789404901) (lf 1044949471886704648) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918828891447050372) (lf 1138712) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452199) (lf 119857237147676) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 8265105225299742343240) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 1044917586854330388) (lf 16175194319) (lf 16175194319))) (node (node (lf 118209782145171) (lf 13422911560) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064422427) (lf 1053954470104891432) (lf 33539064422427) (lf 33539064422427)) (node (lf 1549304248956157976) (lf 9150621013826612281444) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 761917) (lf 891813891356016662) (lf 761917) (lf 761917))) (node (node (lf 990879889489035404) (lf 117659287601176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412634141899923931268) (lf 16644407416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510223393) (lf 5903651732698609958920) (lf 6510223393) (lf 6510223393)) (node (lf 3326247) (lf 7674737335355692335136) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 936859785516154954) (lf 10000375941)) (node (lf 26940786663433) (lf 864776894657396764) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 9150620990736868098106) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1044916486805815308) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 109960223064104) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 9150611967044938924060) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353743) (lf 9150566957436944203852) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 6125057704176870785044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214797321) (lf 16644104312) (lf 2214797321) (lf 2214797321)) (node (lf 1581215) (lf 1117012562409111592) (lf 1581215) (lf 1581215)) (node (lf 990912328639266970) (lf 909809595953266710) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 900822184887795736) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 102266795671606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772459235) (lf 6493992579054663139336) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 7674638258362913259556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3473779) (lf 1044949476047454278) (lf 1122313)) (node (lf 129204227498147) (lf 1116987276057837596) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886822541) (lf 117660629778496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1062978719843958954) (lf 7231844329804901122060) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 105564660129856) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 131952938975272) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 131955757547606) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 8191264177221939052564) (lf 974931) (lf 974931))) (node (node (lf 120407060603027) (lf 1117019160754192486) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526433) (lf 1080963977670688822) (lf 12953526433) (lf 12953526433)) (node (lf 1826911) (lf 5903588682303826657288) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7453376403172240179226) (lf 3244303) (lf 3244303))) (node (node (lf 123156108132508) (lf 1116998268757737496) (lf 123156108132508) (lf 123156108132508)) (node (lf 4899528773) (lf 8855355989767643299894) (lf 4899528773) (lf 4899528773)) (node (lf 128108474425509) (lf 828755799051681800) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 1044931881713664038) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 127555698245674) (lf 1204357)) (node (lf 8338730055520019054755) (lf 15704342552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936859236700815496) (lf 7896071256936496496698) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108608643271) (lf 8191237149027105013768) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1663115) (lf 9060024331) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 8633941003393546321948) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 112163608428616) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 8191264172823892541452) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 1116992772475125814) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 1008911876090232872) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 9150621006130030886998) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 7305658333195195957270) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 327704) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 1008918478260535372) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 8781316786604770230280) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391773) (lf 7305703374689027883040) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 1044943977012838448) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 1035953265466703896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439491) (lf 136351925076026) (lf 120410416439491) (lf 120410416439491)) (node (lf 132506789404873) (lf 5682263784414951669772) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 385041) (lf 123154631229464) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 128653330300956) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 8634085142770878251080) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 7231817312605183361044) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870385950048390) (lf 1080973870792310856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824107) (lf 14630469672) (lf 12550824107) (lf 12550824107)) (node (lf 50033349713947) (lf 9150639029324633423974) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958111) (lf 7453367393773962166294) (lf 1958111) (lf 1958111))) (node (node (lf 6375612447) (lf 128654404042776) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1053965469650600032) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 7453178234893030866952) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 1044946174962384928) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 127557308973136) (lf 13221666949)) (node (lf 1333091880732508168) (lf 1026906483658653724) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912724082885) (lf 7527172407557188288576) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261609002) (lf 7305586270103599759372) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695919) (lf 1138728) (lf 1695919) (lf 1695919)) (node (lf 131953275027628) (lf 9150666010240467468316) (lf 131953275027628) (lf 131953275027628)) (node (lf 132506252353737) (lf 8634103159368411021388) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 7453232284685629177876) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50029725442067) (lf 1080981567373705302) (lf 50029725442067) (lf 50029725442067)) (node (lf 1499311) (lf 1080989262411497512) (lf 1499311) (lf 1499311)) (node (lf 6241869901) (lf 909815093914058784) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 7305631313796454940698) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777241) (lf 1053944574500093976) (lf 53328528777241) (lf 53328528777241)) (node (lf 118211393167559) (lf 9150422830154240180278) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007363) (lf 7674584199774221926408) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 7305793448880598712356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 8412535038512355262492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 128655746220096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742821) (lf 7453223273088327909388) (lf 7315742821) (lf 7315742821))) (node (node (lf 10134659219) (lf 1409163) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 12214255656) (lf 12416491669) (lf 12416491669)) (node (lf 1761367) (lf 131956025983066) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 6493947550754970746902) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 94568469200920) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 918836590108311610) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 7453115184498247565320) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178773) (lf 8781559990880253329434) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 981894675969933336) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 126456051843126) (lf 4899528713) (lf 4899528713)) (node (lf 130307766132901) (lf 828759097586614280) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 1071957877524906022) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 7674737338654227218470) (lf 286725)) (node (lf 6644097059) (lf 13690830872) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614661) (lf 8855401025763917086774) (lf 114912455614661) (lf 114912455614661)) (node (lf 1044961022799544484) (lf 1044931879700398088) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9195012228) (lf 3539321) (lf 9195012228) (lf 9195012228)) (node (lf 97318390292645) (lf 8043618171436002656284) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 9150566950839874437184) (lf 5436465223) (lf 5436465223)) (node (lf 16175177963) (lf 7674638245168773726220) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013723795) (lf 136350985707640) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 900822184887795752) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 131956428636256) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 10469212184) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 1116994973712973882) (lf 6644359235) (lf 6644359235)) (node (lf 12913148743045081579550) (lf 5903624711100845686792) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211543) (lf 7453223284083444187168) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3211615) (lf 8781559999676346351658) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1035945568885194776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 109963645616186) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887797112474236461066) (lf 100064618266648) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3154468903) (lf 8043681221830785957916) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 119860189937736) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 6051207677487115059220) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 1116994971498381370) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 963880277192015912) (lf 12953526455) (lf 12953526455)) (node (lf 5839069209) (lf 9150621008329054142554) (lf 5839069209) (lf 5839069209)) (node (lf 1007723) (lf 7453250300183650320406) (lf 1007723) (lf 1007723))) (node (node (lf 121506840682645) (lf 128649974317080) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953832472922519257092) (lf 14362706006) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8265145767599913156766) (lf 6493929528659879837704) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195173) (lf 909828290536620064) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 909834889216999492) (lf 2483200005)) (node (lf 819750800901554310) (lf 1080990361923141656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 8855419042361449857082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803273) (lf 6493920523659648335884) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 647199) (lf 819740903416971292) (lf 647199) (lf 647199)) (node (lf 62126769446953) (lf 9150566931048665137180) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901350691461298487312) (lf 123158993305676) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856946225) (lf 6125039689778361270292) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677910037) (lf 14630871130) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 16107044904) (lf 4094124061) (lf 4094124061)) (node (lf 122610379350219) (lf 909801899371872264) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 1044943975268007958) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 918834384642424856) (lf 10805829783) (lf 10805829783)) (node (lf 56630151012419) (lf 1117018063457157220) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709957996704) (lf 7231844327605877866504) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326251) (lf 7453232293481722200100) (lf 3326251) (lf 3326251)))) (node (node (node (lf 188423) (lf 3457393) (lf 1044943978355015748) (lf 188423)) (node (lf 10994520702000933650442) (lf 837764099160358940) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 8633977051981774651456) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 7231817308207136849932) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 126453166161960) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 112161729380392) (lf 1499315) (lf 1499315)) (node (lf 1080987069898653896) (lf 8855491109851092566092) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587536) (lf 909828289731313684) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 1117024657037197352) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305051) (lf 936845487771353136) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 7453223280784909303834) (lf 3195149) (lf 3195149))) (node (node (lf 87046200935750735069642768) (lf 12885426200) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7896134315035445444742) (lf 7527172402059630149686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 828755801064947750) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 1044946175365038118) (lf 548875)) (node (lf 12013838499) (lf 1053954470104891416) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 8855464076158700388406) (lf 114912455614601) (lf 114912455614601)) (node (lf 56631493189671) (lf 909828288926007304) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 106507) (lf 3391869) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 9150422815860589019164) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 9150593972437638709312) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 936849886958714892) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 963870384875814966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1008908577555300392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631447) (lf 131956831289446) (lf 122609976631447) (lf 122609976631447)) (node (lf 958565) (lf 7674566193072293806102) (lf 958565) (lf 958565))) (node (node (lf 33537051025421) (lf 1053928081825431576) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235326147) (lf 1008911881190768704) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 828743704423596040) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 7305658338692754096160) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3408225) (lf 127555698294832) (lf 1335443)) (node (lf 11611185285) (lf 1080983764853276696) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 9150503897146556252218) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1044962122311188646) (lf 1044946173351772168) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 112711552966797) (lf 109960223064088) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 8855355975473992138780) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 128656283091016) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 7305586274501646270484) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517546408279848181766) (lf 13422362631) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 13690830888) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967193) (lf 9150621011627589025888) (lf 8120967193) (lf 8120967193)) (node (lf 1007677) (lf 7674638250666331865110) (lf 1007677) (lf 1007677))) (node (node (lf 990879889489084564) (lf 105564659515416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 15436447846) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332689952801) (lf 7453160220494521352200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 7674728328156437577760) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 936857586492899398) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 94568469299228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 8855464078357723643962) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425608) (lf 7453151215494289850380) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433739) (lf 1053928084040663068) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 9150593952646429409308) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595533) (lf 131955086458956) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662171696) (lf 7453205263087864905748) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143619751945) (lf 15704612970) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581243) (lf 1035947767908483112) (lf 1581243) (lf 1581243)) (node (lf 999920078253867210) (lf 675621316220600340) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 8781559988681230073878) (lf 3318163) (lf 3318163))) (node (node (lf 1302683) (lf 1026920777309929496) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 1117021361992040554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181475939) (lf 1044923083607244808) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7231916400593078714404) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3359091) (lf 7674755370644922777670) (lf 1237127)) (node (lf 102816082665643) (lf 1035922482765021212) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301325) (lf 8412634137495366893632) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469458690250) (lf 6051252709085342334988) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288604689) (lf 136348502523944) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 123156845821992) (lf 12282388643) (lf 12282388643)) (node (lf 12470404365078690807826) (lf 125358687682646) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1085497268139327664) (lf 1044942875622146068) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 102815008792731) (lf 1053968765970890854) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926222913568) (lf 918834391085056054) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101304989) (lf 15570763893) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 7453277323980437848090) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454623) (lf 1035933474257109016) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489704943750) (lf 8855337975369133785142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418382180388) (lf 8191102041038283653128) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195205) (lf 7305703377987562766374) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 828759099868315690) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 15033171992) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 9150639002936354357302) (lf 128106595131529) (lf 128106595131529)) (node (lf 13208400238163494748198) (lf 7305793433487435923464) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155211) (lf 3506557) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 8043645193033766928412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 9150620994035402981440) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 7674737324360576057356) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243006692703223812) (lf 1053942377691824182) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107957911) (lf 1116994970222805032) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060220809366) (lf 136355548954736) (lf 122060220809366) (lf 122060220809366)) (node (lf 7986798679) (lf 7305649325995941199894) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736230924) (lf 102258474024984) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161633475) (lf 1008916279237279816) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 7674512142180183867400) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 7305676353091263610912) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3375461) (lf 7674728336952530599984) (lf 1089541)) (node (lf 1368103) (lf 1053965465221333016) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 125356808634426) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 8781587002582412951560) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828892453707914) (lf 117656804573208) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433771) (lf 123155772080156) (lf 1433771) (lf 1433771)) (node (lf 62127843434569) (lf 8486466154184659615816) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194287) (lf 5903651739295679725588) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782210711) (lf 963880280480464968) (lf 118209782210711) (lf 118209782210711)) (node (lf 32439015923739) (lf 1080976068271767592) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 8855491123045232099428) (lf 1794139) (lf 1794139)) (node (lf 14020074998952721350716) (lf 909828289865531414) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1302559) (lf 123156845821976) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 1080981569856733270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12986944728738600452128) (lf 6051225685288554807304) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375401) (lf 1044943975939096608) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 999910180299456586) (lf 11074117765)) (node (lf 26940786647049) (lf 918820090991149084) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 8855491099955487916090) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930564976683) (lf 8781316788803793485836) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695879) (lf 109960491499560) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 8855473069064303984668) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556937) (lf 8855446073854818779212) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 6493992585651732906004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 16644137080) (lf 1269787) (lf 1269787)) (node (lf 1532087) (lf 1080987063388209192) (lf 1532087) (lf 1532087)) (node (lf 999919527894007962) (lf 127553416159254) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707))) (node (node (lf 1826975) (lf 12482723864) (lf 1826975) (lf 1826975)) (node (lf 113812943986883) (lf 8043618185729653817398) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789635) (lf 7231862342004387381256) (lf 15369789635) (lf 15369789635)) (node (lf 3473719) (lf 1044931881579446308) (lf 3473719) (lf 3473719)))) (node (node (node (lf 22541129293829) (lf 3506547) (lf 1044957172628963398) (lf 22541129293829)) (node (lf 129205167038635) (lf 6863008536317934354460) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 123158187999296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071985919098699946) (lf 7305631306099873546252) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 109962706608200) (lf 1543675923) (lf 1543675923)) (node (lf 12416606373) (lf 136350985551912) (lf 12416606373) (lf 12416606373)) (node (lf 14698569923) (lf 136353804124246) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1044946174157078548) (lf 974899) (lf 974899))) (node (node (lf 120409073885339) (lf 1080992562489983082) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953460897) (lf 1116992774689718326) (lf 12953460897) (lf 12953460897)) (node (lf 53332690034775) (lf 6124949611188743929864) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 7674755346455666966554) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880453079196) (lf 918844280247222296) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 40136939708425) (lf 117659958689846) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497681061) (lf 7231889363602151653384) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227975) (lf 891813892429758502) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 7453376411968333201450) (lf 1335429)) (node (lf 1351717) (lf 16107044888) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 8043645209526441345082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608643239) (lf 1044942874816839688) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155085) (lf 85770966892568) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 7896125307828606435400) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 1044946173620207628) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85771907383428) (lf 12483387450) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388647) (lf 1080969471201902632) (lf 12282388647) (lf 12282388647)) (node (lf 6510272585) (lf 9150666042126304673878) (lf 6510272585) (lf 6510272585)) (node (lf 206716307161204) (lf 7453232285785140805654) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86322065875085) (lf 117653515862040) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336097181763) (lf 1026932876770050124) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967070927) (lf 5682272789415183171592) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 7453277327278972731424) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 7674755358550294872112) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1053967664244621336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 8043744288718243676218) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835915977) (lf 5903624713299868942348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647185) (lf 126452897726488) (lf 647185) (lf 647185)) (node (lf 1958063) (lf 131951865233436) (lf 1958063) (lf 1958063)) (node (lf 62127843418129) (lf 8855464086054305038408) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 7305604288900155785236) (lf 16040911055) (lf 16040911055))) (node (node (lf 963870386419851398) (lf 13691347020) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550824091) (lf 15033172008) (lf 12550824091) (lf 12550824091)) (node (lf 104576584825608357357961290) (lf 9150666050922397696102) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1949918) (lf 7674728322658879438870) (lf 1949918) (lf 1949918))) (node (node (lf 2080595991) (lf 131952938975256) (lf 2080595991) (lf 2080595991)) (node (lf 43435608825923) (lf 1080987067414872160) (lf 43435608825923) (lf 43435608825923)) (node (lf 123709890896033) (lf 6051252706886319079432) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 8781559994178788212768) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 130857454469230) (lf 13221798021)) (node (lf 1333091880732491784) (lf 1053928081825529884) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510062301387) (lf 109964048269376) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288167125515646877738) (lf 7453160222693544607756) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 927837191354269830) (lf 117656804573224) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1080969475564880044) (lf 100067101294632) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1008921229322191048) (lf 8855464088253328293964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057856721) (lf 1044926382947483668) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50031738724379) (lf 1080981567642140758) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499295) (lf 1117018059967332392) (lf 1499295) (lf 1499295)) (node (lf 6241869853) (lf 909818392046288934) (lf 6241869853) (lf 6241869853)) (node (lf 3260681) (lf 7453205266386399789082) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293661) (lf 1080966172666970136) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 7379562420672666271798) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 8191093033839028895752) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 7674737337554715590692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 8855256896282189807644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 131954281152576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742797) (lf 7453232280287582666764) (lf 7315742797) (lf 7315742797))) (node (node (lf 10403094675) (lf 117659288002646) (lf 10403094675) (lf 10403094675)) (node (lf 12349489316) (lf 1008906378532012072) (lf 12349489316) (lf 12349489316)) (node (lf 5839151127) (lf 136354072559706) (lf 5839151127) (lf 5839151127)) (node (lf 811059) (lf 7453178242589612261398) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 819740897712504856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 12483657786) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756520526) (lf 7674476113383164837896) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3195157) (lf 1044949473094664218) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1008916274136809496) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 128655075131446) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 7231916385199915925512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 7305793449980110340134) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p35145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45da8f9c051219147c6208808aa3df127406f51ed89d6426a8f5c49f01bd47a63d580a4a3cb479409c51e780de04ec8f2c01d010d478e36484c4a3c31fcc3ac51df90da1fb43f58370a3bb1e4c3fa51db830a07ca8a9d1530195449e1539126a3b3159484b51d78fea1ffe44587fea3ab026c15680de888b027422251d380ca032c3b888890eb20204003912aa2ab032c8aa812a8893027422450b5a16a13228e8c071055e037a8e7c4010985473601c80a4a3971d743e051c7890a01941c291c6a39301948e3c3fb079d1dd63ba80caa38b203426247758eea1d74040519780ca00f4100919704d91dee3bd80caa38701940a4812aa383196421851bf8eba20423a4c0650e9146f63b880caa25744ac11f4871912221c438151bb8dca0b828dcc06504a600f403e51b78b5e13228a9d153048146d637282dca367455c3ca51b186fe121c89ec017019644f43a251af90561f123f8c87b0fe146b636d90b6a35703f48c147fd8fc21ff28d4c3730db60b823d5c7ab0195469e3b980caa167032c26190b30ee1469601d806501d2061c03f877f8efe044a8d1c3ab21411e8e3d181e4a293082c8a451a180ca0384050807f0eba1da22a0c55b09d615dc2a0511f80e2447a133c09304cd1f7644887dca33f216c3e1476f90261f843b7519d8f8a20ac3b6519b851a0b6a8b7c097051a45ba8ccc8810fcd1d3e3a78812a32f1f1400b882b0e9946561578246a3271c7c39b887f1122223a8c8c0d322b5447e157911e903b224440e518f881a13823f1c2c706d11f6e3ed889b0fc5220644188808ef31de406550eb8f7a43ac165475786d21d5c3ed518da2460dea8c5c02f003a462611a83028eff1dfc445875aa30f128406f518380de074c8c1518585fa06ba8c1c31b027146061ba81f2a2ff09a4065913d0f7d45f644487bca2f7080c30882428f5f21ec3d747a38f461d7643d875ca2e301a412a9170a2f3019c0659155026145de07980caa2eb226c3ed515d8f7e45741665173809e42ea8b8c03b00f91d9e44587668f931f2416650978e061cdc84b886ea2df015c0585165812601a4101916504d21eb48b6c88b0f7d454e8a987aea2d707c41bd514f80d245923d9c1b90312032c05187ab8ee222243b24751812e0134058474f81961d443bd47438f561ecc3a1874f0eb21fec8a747f78eea032a3a4c0cb0ee21dd43a187490eb21fdc8a7d14f010145a643d87f6a2cf1ecc41587faa2cb080c11f5163870a14241ea516180a2430a167c2cf0195457e05082cb0ece457644587caa2b7013c0435159813a126c06f5151a2a2032a8abc87b0f1145563c4915390f61dd28a8c77721c604a2167c779059e1f3e3a787cea29f00241e75123812e0694891478591121e128a6c067007a03a40a4914b80fa449606591250eb1452615d80710632091a8a3c85b0f2d451618c82fea2871fcc3cf5135a26a1eaa8a0c1bf025144fe44487aa8f27222c3c947f391121fca89ec88b0ee544ee3a1879f03cd05fe04c817ea27303f409c478b8f16216c3d851378f0a44d64448758a267079408987a12263222c3bf5129813644a2897c74f0f6544b60268086909f2244427512b8f66032c3a78778a2530adc14041838132060a893c2030479060e08281828f93032c3e4912591121dc2891c0550161448603882bb223f082c123511d80e20aec105824890cf1b3c3a9c75310cd022602980888fb302640c147558eaa1f6288dc215042e1c2a88cc63f0e411f8e3f1836a832b057c0ca511785ce0c02886c7370b6e4434447511586521c92889c32b0e49444610880348eaf1d5c3f1510f8fc61f4644d87d0a21b2244417510b8ad21cea884c125061921ce43987029037226c40d51078c761c82882c6470e41440e2a091018e06207c4418872a1ff43f438542d785ae037a87ec02f0062179287dc21b057209fa87cc2b704f943de15a827ea1eb007401883b2841f083c1068342a1e70d0c04d820d056e09fa878c56d039207d2858c391216143be04e84a307221122876c7ab21d722243e450e98952075428985a6a1cf0fe4714400180120014000848707f214141e6812b21cb1fe4871c85b0f1543861f490df8c3a1c2a86ec2e905fd436e06880d700694366340870f0bde435e39b883b1106224a108c20f04221c2a86ac07309460f9a869c1c703e5434625680dea19f040c27d50cd8e0a145a865c49f0396169a864c06d010d20964448824a18f03f408f50c58ada1202861c06d0832022a860c6990e7542fe2de849f09c942f617080d903ed42ee036808aa17301b420b808aa16f0de417050b58fe642ce444880ca16302742518440a15f16fc39d50ad8b721cea855c1cb03ea16ec39d50a9813a0e2c8544415893a01cc203838907d102260368415011142a622e849b0881429e24e840f07cd429627984f50e12428417f50a38e6e0da444788910fc94286119822d0069427e34c909d8ae21cea84dc55d0e5210a433f90998a7e1cdc40d909791362232331c66305720a0284ac21304f9424e386871f0bd6424643f8839912220e2847c699211b15b439d45458e5215742148544a117134406f5089821a05f2843c7050c5e18ac15e8246a10b341c2908cf4a107420c1a283491519420e54f83471845420639582e5068a0ce2127c213056a093a83fc6830ac2115a83ec23b04b1) (ReplayFast.packedGroup 6 0x39fc0c48ff91f2247c48d58f1f029648ee4d3919f132548ce0218201233b02848ce8268a3e306b452f919f149d46de15091f11cfe03948db92331bd6095c7e38ff905fa48e61ba81c903e648de0fc856f036548d6183831b1e3e05148a05233a3863b740c5804101421d948be8269040247a68f98fc6a36f39fc07291e91f8e48cc76e818b008202843b4875d23e646dc6f552339ff239fc3b991e98542010c8f4522d8e6e1fac1b551f1839247c491691671dba3fe49198fc700ae0c1c18d831323ea3c7c6f5814501d600ec8a0900f21c61d7c03f83f108061014800900b071e17fc23683b4a467095c8fa8deaa45b47c49168ff8a46315b40fb438f871e0e34385522f80ae0a4c05a868b137948b618381c90636459c78f8edd23ea37ac0758145007648ae03e9137228147c68fa8deb23e2095c7e38ff9245606a439d8057052602d43458bb0a4570dd402b81c9245547c67fc91f51bd603ac0e491f122ce3b72915c0b1016607dc149908ca3e30dd40e481f303f206148f88f1f2453460c09f8107068648961b082bf2403164439f51f1807603e40a291ef8efe01f28f4c20104d2473e3e091cd8f52088a8e4c2532449470e02790c8a2bf0a8c12880e50086457a8e0c2fd1f0d44968929210a37b202444651b782a601f28d2c2fd1dc1468627e83eca32f05248a0517b89ca483c270516780aa06949065165a2da09a28b1d167079d032e0e180caa1d70a84875515f811e457a8adc08f23d144ae034912aa2a701a48a947b381c61eca870c07321c1453604991968e8701ac3a150f183764532873c0ed239d41fe24491b6913702548e0489980d645ea44bc48f22c5225607c91a49127023c8d048918ae243c2447c1bb2401222e03991f0911301cc8f748838376470a43dc487239121e604791cc90e70a9c8b24869880a439a040c065010101f6032807c81070194041407f80ca01fa042c0650109197e393865e8cbb1c9c32e465b8e4e196a2a1c7290a8514fe394853e8bdb1c3c2f641678122059a11ec0690479029604780a484d3024c1344169812205a20b5c09102d50f4603583d0879f01ac1e740a1811e0282216c09508590f3603583cc87ab01ac1ea43d380d60f4a121c069048508fe034823e848301a4120413180ce04c2095c067025504b6033812c825f019c097412980ce04a2215c095085510be04a842e8147023c05140a7811e029a42fc4bd20fd09b6049826c88630254218471f8e1a1c7a19cc72b06710cee395833a8bdf1c3c2f745e98e1e17a22f5c70f0bd52176037915a90b7220c43948479106211a3eac8830fa920ee441883a90af224443c479d91221e723a3c87b0e8d1ea643d87a88f0321ec3c04835911246f23a0c8890e811fb644488568fd71fb43f547df8fda1f7a3ddc7ed0f7520ce41a8832904720d44114809906a202224cc8690931214e4348852909321a4424480790d2201a41ec86910791d3644d874c909b226c42648439136210a3f0c7e110bd20b63f0882c90331f8440c48138fc2204a415c82b10b920a642d8828902f216c40b47a590b61e92277c88b09dd1d1644587448fdf222c3f747a791161e9a39bc8990e6d223644b873690f3223c39b4877911a1cda43ac8950e6d21be44987368e0721e4381481590ee1c0a405c8750e051d36437870289df205427744999016126200bc74d002d1d2e3a580168e8f1d1c00b47458e8a005a3a0c741002d1e8e07480650f45449e0349126a28303ec0339140a43b06e490e519580e246522a0c7290a8146060e49180a1f7026c87d50f7813643da87cc09b21f1429e03990a68883027422040b9812e02e205ac0970169091e0388246888702742214447813a111a125c071049509260388248849b01c4126428581360a1213ec09b04f909fe04d827e8503026c140509581364252141c09b0505198e04d866287d301cc1f4413980de04e209fc06f027d05060378140811b01b404640b3812e02ca058c097016102de04b80b6827b01bc09e413b80de04ea844c099211105f604c817c82f702640bd4181813206021f5c07307d50fb603983ec87cf01cc1f350d587224352127c071049d489e15f9186a1d743ac13447bd81de080c04882a30f79489617e8fd28f471e8c03e522385fa39f28b8c0eb007603e48b852219b2a062c6be521f838e44e60379138a43b024407c818702cd486e2f08034a4330bf47e6521781d645c63bf9170a42b0bf47b3521385fa1f123dec14f22e21d6444487bd04d148460759170a41f11c4857520d812e02cc058908f03e91f2e03781c702711f1634c82968f7f1efc0c481871c9d1efe73c818b1d9d0b2e13487bf0f8a222c41587cb0eda0b2c050836323b5482e026808780de021a8f2c06f038e4792904d1f31f99432e2de90caa40717fc1da47898122480a3b9c2fd1f8d09ae049826a81971f043df887b11161e243b980cb0255481e17e8edca40b0bf477143c786fa0f1c27e860d090615f681c83ef80e60fba065c57d0195480e0b5879704d9467e34682988f2f467c3cb5177a05a095470748038fc2200a3c8c8890f2144ee04780e5008602823b8c0ef012a45dc2da913b0ee1480607b8143025147fe01883b8a3fb02640e891eaa3f7071c06f51f9841608d28fbc3e10a31022e0368051011547d602690c88eef1ddc0655177890a)) (q (ReplayFast.packedGroup 6 0x410277cc50902613bd6241848b01be0afc8224d61891235840eb90229c6320d48e24d618906122c06f82bf204d1ea6104818f0f5246ac6b08daf029608240c787a9235635846d780fb01de080c03482a1012638c40c285798af209a2718c209031e484c3d44e2389061224243848b1c5a388c71881d700e61b1a6b0c055219115e60dc87c10f8645b48ab91470f4a469c0b481e7090614dc2bc85a91c5a075c39e85a71c6213f424a812b1c46144c6d749a789063bcc244848b1dea3be40eb86c68f531ea48fa81511b291ea610182a104d203bc0dc80690542024c3e1916d228e1e948d391f51b2a061c07c81e702d235842bc8ddb1c5a48bc39e8673134d063e10482030542005c128818f0f5239e47c38fa701ca09a48d7876d05fa06323d4c25504a2080c3d491c31bb60bf48bb51c187120fba3d4c2a10f523a3477380e5031643ae020919c8f530a8413491af0eda1ea407980e521d635f473e91611d3d1ea63d490c923e6460401b91c11cf943ae71591f31fc1063e12a920704aa07248758375031e47d40f981f9034a48a46ca51b7828e36ba875d1f522ed35760d281f2831f0954128818e9ab707241b0819185d20d0a0c7c375039247d40f98ddb035246da00bc20904060a84049801701d6064491c8d5b1aba39e401c826921d645748d7876d10f202843418565031e48b292ec4890916497474e526780fa00e47465265840644fc8be9263847a09b4183925f86620d8291cc191002e082491c81c904060b2c92f8e8d24c346ac0a68e5ea4bf080c0e482cb1a8e39f417e8e8ca4bb1cf4750525b8a260fba6a4c203054221cc134860d0f821d746a452398412080c00b81c90596064491c8e8c859703ac150809300720b2a8e0c185014106460c891c11f4d496629b9258a383064400b91c102a63b3c8d5814d1e1949660c28168a42701540589213016547060c8801724b23e9c6a391c08f2f059c3cb826ca4b3064400b820904060a847679241a42248fe3ac920da2fa09a28e7cfb9091612247df873d1f75064600b80eb0412080c04981c90322473c91f8ee7028a3cdc0e48d5f06420c028e7c1c906ea07e40f981a509fe35ae0a98d6aa2e31d740404d6b829a3ac26a4c0eb242202148b8840507fa3bcc20a8ef0832307240c88d6b1a9145c6075921100fa00fc7754d5f9abe04e26b5c05722ce4834773818522e135260c88fd91a8f03ac15091ca832307241ba81f903e615bc0d291b701d6080c15091cb04d23b643e0875d2421005e10482030542024c00b81911ab6357473c80e5248106460c880f301ca35f474d80891d26080c15091f31cfa09a402591ce8323080c15080931ad635f46a38d4904d243ac8ae91af0eda1ea40c892439c1e35b617e8dda9ad749648f982030542490c8ae8d6b1ada3a340c88fd8a4b3080c15091f32302061413491af0eda432401b804f0142393c6b08e7c802f005c903525786c2495615f873e802f072400b91f522ce365470781c906ea07e4914c1471b5e13fe18d9228802f005c07284ff1cf235f48f980e501e63a6c14a8e8d03920dd48c081f9135e4914164917309ba26fa27fc017240e08248fa84ff01e638ac92a8e0ea41f02cc90781f6a4ab07241ba922f24a742bc0fc44ff8392080c27f91671b2913fe1508ddb09fe09a2928c49d07dd493e19880dd06c1493623880b4a3df1a3414b40178412080c150809323de005c6ad8d5d1cf2490613490eb22ba46bc3b681911f0e063417e8fa68797074c89c418d9cf21efc9208ece802f080c03482a1012606346be887304d218343e091af22ae1ebc3b6823d060e1ea490f8daf037e03ec095877909fa0f2c2418e2307de0df41c48017008a38623d4cd7d244249046ca419184d21f043d492330086063c0c882250d0248b2925c7eb0e6d06368e1818ca493137437752478956037a0c6c20324860d8c0c69245839248da0c6c20322ba490c1b1918121a6080c9218069054209a43e0916d235e455c3b6818ca487024c875418d9dce3a340c69241808202828f7c20923de481c1018093039248fe0d290eb06c607ca8f7d1ef240f47d46e5515d854245741344d6184060a846b08268a3df08248fa8e0f23de36528f8c68b0e7547be1ba8203054209a40e481f3035235846ed91b7a45e1cea6b0c20309ff1f043d484fe9abf041c18047738d2a4272365d1270f164502363c2bf01bd13fe0238222831b0d24150809306d635ac6b68ee71e6e1f943f480f9031a06fc0958857234e140c28286c70d961262104d1b71f221dcc91f8deb1ff208240a791ee841348fc6f58ff901de35846af82a109fe39fc8f88189007246ac0508f1f04121d9227fd23f1bd6403c12b84fea32f17fc1db44ff9ff23f1c90384ff1f8d40063be811289ff015c44a83f108060ff420284ff200108263c28209232d48fe15080ef23ea39fc0c4923323d148f607d81b90ed21d943b591570f221e94094816703ca0c1c198836306c147c60778e7f03123b7407c804101421da43c081128ee746dc7c891f10ee637aa8f7cedd029246ac78f47739ff247bc76e91ab0ee63c7a27fd00b200a17fc23683890769082607d878522fa220c13582690e3613fc19b820906161d543814773854203bc0a487732397080401e8269239601f28f7c0ef030e053c07c803b23dd47c68db8f9123ea) (q (ReplayFast.packedGroup 6 0x3a4e01c818904aa03bc03e878b8eb61d9c050457d8546080c2be8039077d15f612a87bd1c9e46ac72f81491a8e488a24cc6c50c990006000849902963c9c8d584b782a23b82043d183003a021a24cc0011bf248ec12892088003000425b8037029615f424c8041008a42ec3c591ab1e9a105c79e478b9dee105c775474ba356393a25bc20305460efc0a584999cbe46ac0a88e4e8003080c0dc809101de0a8c034923b04a21d2c01b80010afa12640c48041008a09a43e1916d235e1e948d3876d03ce029c25984b723563cf40448f48896f3bcc8618ef6893300dc74f8e5f235642ec727841700923a4a000c0690546080c128874b000a06e404880ef096e00040c482690f821f0c3e3916d235e455c8a387a50fc2469c3b69141025605a40f381e5014e08ec06584eb0aba14fc16384b310421a942828498800300dc0dc8e9f1cfa458474d90bb0822000474a474b8372024407783bf1afa3a7c73e805122c23a6c3c58e5f230642ec07a874a8f17458474d80510372024407d90bb0e97105c2088e9323623a522becd7d1b5e01048d58d94896f03ec04880ef1afa0f260c48578877f03bc0c4919c859708241518017077e3db47358f5f040603940e483c91b7a095416543c9a3e646047b383c1830a48ca1dfc209002e063c7418f99077e37e41e0814d1e4e46ac1e2c1531dc10f061df8df90072095407282a300fa1d6c89883c51e4e0c6c8d587cb1dc203d41e043c5807201f43ac878506ea07240488069037e03ec0958835224a40840fc85bd0a06408a1e0c18b02250efe07291f323023f340c281ff04a2010c05091cd0ed108267b482091fd1005e04b91f5002e3fc47b790191c0601a410182a701220f247cf81b901d215f425b903f0782094c7e990430f160efc796806f03a646ac77180f9030e400441a874109060df406f82bf208a125c24a90412072103428983e6877f03ec2be80e9037202443a583bf00fe1d643c288350e8204ac241837d09fa0f141f39038877f02440dc80fb0afa1d2c7e980e905fa3b8c0c390010f0a20d43a0812b06fa13f444a83bf2071225624e83e6878315f407481b901220f0403e875b22620f1c79691ab1dc603e40c38114878f024407d83c687830a9c1018069007e40d413488730f8245b4306875d234e105404283c120710f1e153820300d201f43ac8785227e20d43a0812b078e453a2bec14f02923b8c8d58f2c896f03a40dc84b71e5a46ac7718405112912de04882a7040601a407d84b704a63f4c82184050afa1e2e01d92048afb01fc3ac8785106a1d040958483090e122c1be84fd2072411431083ee896f03ec04884b7007a00ec9028fd2896f0a9c101806900fa1d643c2913f106a1d04095914f0906121c1be84fd0af90f267b7809120320a9c101806903920dd48bb90271e5a3b8c0df80fb028a00ec25b83c904a63f4c8218057241e06140d487971dea0cc43a59167217e037424e84a120820d8481c90450a120c1c308812b0f16090a3a5c40d082640e481a850506fe04ac871874a879302440df84b701f60dd40e482a7040601a436583072086432c04187590f0a44fc93287410256453c06e837d09fa0f242bec60d0af9432e1ba81c907e2432c0c281a90f2e493c8b350cba1e2016486551679dea45ea878c0b308da432e2019034a03f127426f4ef58dbe1cea25bc2a700d2025c81f80ed096e01fc3ac88351dea121c0399038896f101481f4017a3ea005c7f48f6d1bf20a8c048825501d612dc77091ab1e4e06fc07d90271f3248640a4806903fe46e401e90f10eb21d6c3a284830f0a44fc1be812b047e13f41e4860d07de407a813c1c922cd12de7b680f9007612dc7cc8187029e485a25bc4b720423db407c80eb01220a8c034809703920dd48bb8f27037e051490887590f0a1e4441a812b09fa46848138497204616f4865925903ed468624182bf01be01cc39e901f0926408a25bc0eb1eda02441518069096e3e640dc814f24221d6441a912589161224813873d204512de0758f6d01220a8c0348097096e45dc79381bf028a44928bbc3750392358627f81f8896f35842438073203d005e8fa917700d2080c00b825104aa376c6de818f05fa12da6a4c2930e751ea60d5846f016512de6ca8151054236f46ca818701f203bc0498578802f45dc8fa8017238a12dc00b91770f5235240aa91ab037203bc10180690542024c134887322ba1f048b6860d0d8a1d748ab91a700fa02142418005007e0fc41e084e108da3cf483091a1110535260aa8d48a4830e241d95207906a1dec3ac87fd240d12de8bb820300d20a8404991f5012e12dc12a8dbd1c56063c0dc80f3245f388c8bf5215842208d225bd17723ea005c25b91c59b7a471476091ab1dfe05246a39214a38b080c150814f248112de00b91770f5206e4077820300d247148d5922f02923d2425b923985fa3c6225bc2a1012600f4134915d0f8245b43ae91a7096e0202917c20300d20bf46a381b901de484c7f05229880a0212909c2a1012609a48ae87c122da1d748d384b7010947160aa91c4a40f020400483cca38b06e407782030542024c04b88a104d201a43e0916d0eba469c90889a6802f45dc8fa80171b7a3d7c0e4837503f207cc8b381851d8213fc01d8eff028a03dc90b477d8f0a1df28bbc2091ed13bd62448ef503ae) (ReplayFast.packedGroup 6 0x45bc1468057016a15c48c2916f00ae0a3405a857106f243c417150cb83aa04e280cc055023d3df634586749ef30a9c8e54e23a21e0da242ec68b2139029e0088001014e36f442e8eff010e3dc2447c6bb0e7d2176158901900da0ac41538203012601a442e82db05c21a4c13487c122da455c8d384831c463df47bc81d723863d7c76090cb060e223a7bec49709123df436e8f76a1973b047af80df06c2025c1a18e6b035a1c1c0c98675119d388e03682b10392388a80cc1bb1ebe0ddc7b8918121923fa405482da9c47037c00d90c890bb0dcc7b840cb9b5e383c8d591e91b2a0cc407c8796814f0a9c10180a701961f0e6d783c91c1d1d468b6848b234d0f260e98373235647a46ca833104da1f0c8a3921d1ac2372a065ce0f01f60a9c101809300d2032c6be85790792372a2bcc3730392476c7c840cb86e603ec1538203012601a40658dcb0af20dcc0658dcb012e06fc1538203012601a43a8818705223654134805522da469c7118e2b0f3f1ea439d40cb837e0a9c101809300d23e440c2917f0392025c15884831c46037c7158019241d029e15880cb013e432c05381d3010e481442e81ad0f3e06e47d3479f854e48cc0368203012601a47ec8fa7241a1e7c0f2836305b6406413488cf22da037c24191a6a40b021c25940a7a19601a410182a722ca029a8fdc5d50c0512ce0c48fa6814f027c04991c30f7e09a43e1916d235e1e948d3876d031a028405381e7008201142598eeb01123bca865c09f1fd30ddc86540cb854e080c7f480cb23ea39e40dc885d0f7e393c07c879706623a348f4c1d305620dcc18d8360a33b1a1c74ec6b10ce5032e153820300d245948fa8e5f1d1a03ec158809306e609a43e0915722820c1c8e187bf0f2e032c198915d1d39032e3e1914701f6032c0b45165837206fc7864fe99fd2482c0438e8ca0230a9c101809300d21fdc3bc87af235e498a806c1c120ad3fa67f481851f2240168fa8e5e9f2307241bb82b1054e080c0df80fb0f2e0cc41b083071f2245027f4c1c90562460479b82a7040601a40df8e8d00da024c04b80df090645fa023c069111e011c07b81129f8f0de47b84f91a2ca1e1a73fc2b30db60b726a3c06f23f51d460c287510162372c02a81871b291e2e06c81f2802300047f482b10f164814008426b8896028a008cfe900023da48758deb1a8e39fc1358f910f1606e48f482b101c200e40328091233a40442be80a100221d943b58791106a1e940b48497092a079c29b900d200a16a40eb90e9247a3c7a3c5c3731ff109ae0008fe905620ddc90280011fd243ac6a38e7f04d60ddc7b48deb23d20ac407092330f163f1c0d39208a4271b8c39d520985b60a3c39d426b86ee0ac41359205855240448cec2e10db6403a135cf691bd63b748f480e103920ddc158803901421da43b2915722fa09ac1988361246a3fe23c5c1c906ee07dc8f482b101c200e49198fc70f1601fc16d828f215e46728f4c18503123e448e6c377239307240f951c589be138437190aea36342bc26f50bd8b7a07da6a3d0eb1bd63da40488fe90002351c7c881b901d20ac485e8fc71fe345bc02b8ff0a17b0ac403282011ff242f48074d478002351c0d482b106ee46868d082daa17b0dcc17086db0dca404480582a9091645fa6a3d0eb1bd600048b78fc7201e3fe47f48201012e3da40488379217a402c07682b1039245dc85b82db03ee3c7c34986db037e03ec808873b055215b46a38019016542f637290bd05c616fc8d0c2910e754676202900aa2bb075c1b0512586ee0ac48b78057051a06a405a82df21e31a4439d50eb800247d47fc837305620b6c17091e90d26087c14d50cba3e60ac4822c2db05c24106349829aa0730d3406f5019851e19d43838300a0030ac40eb91ea9fe30a3416e80b51def1a4484e4ee383ae063a6a3c06704d21f048b69157234e04ac24185031a8e037a749c11f02020bfa742c5b50985351e0eb900c802f1a3414d40018002005c81647bd8fc21ed23d1c1d300de489a1e3c1e701460efe3b387a0802f000400b901a85970e3c1db42098952496a0c7c2bf21a103962ea8674802f00047b8820904060a8c00b8269235e039404980690002063c0dc8189077e1de42be8037008a383c823808920aa121c826840b2175005e0008f7100023a340c78209000247d4707815503720b2c00b8f3703a609546a38fd900aa03bc1018093054601a41e390550f52352405880b5030a11b4823803f0f4601f41b187590ebe20d493287a509060afc0f3905920b616a477a849509ca103482643c781de484a00bc25501f606e4077801685971ef477340178406024c151806904d2457443987c122da455c8d3812b0d46140c82d873d20ad000600b80011fe2406416583c68efb06242be43c79d0a3fc41538f6f1f3e062407192331fa60bf47428f6f1f3e0624771804102a23fc4153820301f2483480042cba0323dbc74282cb1c06038401c877d1dc646ac79681bf239205341e3477d854e080c0c5857c82271df4089457d807203848ce42cb86ea07248c081f90ade470c0d94001802e082415182cb01de00047b68e6b040609a43e0875d0afa3b048d58eff1d2636f412a8039029201f2749c2a31eda39ac101857d23863b022bec0ef032643aa000c0010afa3a0c749814f02923b8474ad1ab1e4d)))) (q (q (ReplayFast.packedGroup 6 0x1e5e2c885c087830004051801107821e467078001239a47d41bb924487830a9c3cb8dbd23e647d43c88f67078239aa3cbc2a70406020c6ca83c9236d1e468fa91f306f207cc06c90448f03020c715474b862e0c4e1ca83930e1506a6891805505221e7a051cff9002243ac6f581531dba46ac0a68f1e810747d47f440118002028c00880831bf203a40768f9920420ac41bb91bb204902f689a823e8107028c00891f51d06039c810808d08324092023c46f035202ca008c0a3017a0044000804701d203b407080831ebe3ddc73583131d82045602a81150f3d0c4e189809700760ac41bb81c9111249947ba87590e950c4e1298f6723023dc2041c0a3008e038407680e90002020c73c83131d351d46414858486270ddc15891bb1d3d020e051804701da03a4000808306260ddc1e346cb86f242bc0fd40838146011c07680e90022000404182530d963e1c8c08fa68d970ac41bb8fe1233646ec7f1408381da03a404183139f7207de7d382b106e646ec7de408381da02ec05e81f71dce415415881c9012e222405e837724ca1d6401d808307e203e410180bb239a06147c887971e6e0cc4826836107ee0c843c0904683ef0ddc15881c924ca1d6404b917723361d4407c803b01061b2c189818503ed0c4e15881c9012e22241f880f906ee080c7c887971e860cc41fb83611e7a0c4c3c0c05908da1dae1c783b283ef0ac40e4837703ee0b8436e86e309aa19cc47480de8d970fc48bb81c906ee0ac41018fe11e921b2c1838361066209b48a687c106fa0ff48ab87af20de04ac8a784fd0c1a0faa3a8c1c905623bcc76c8889007a3bc43a5c3fd01051d0624e83e8808f028c02385799b7a47d473580e71eee023420c8f7a808f028c0088001008e1d048e18d7d01c6372c70791ab0af236ba3a0c04723ea383c1588373078e372c07882391c550f1e0e48d5c822b0a449264047840602f40238115244235f40718dcb1f221f0a11cd1bb1c5d045608a8239078d12ce25980e301e23a6a259ce7901ce3ee21e3ce8d01c63e9a11cc11506ee072411c923721a508e60e4837723b63e4479b41158562080c05f80bd06e6021c7f482e105b61efc0c781ad0d8a1a4c07c82690f821f1c3c091570fc208e408a80e301e2397c74d91410dba08ec3538ea0822b39e4020811484733a7452f4047817602f48fa8d95078e029c70780bd01760f1c6e580f904061e5c19882b106e60f248cd8daf1bb6011c183836103ae38b42599157047112ce05e87c104d10f1e70781c906ee03e4158820322ee36bc7c8818503ee0b6c14882690e761f042dd91571c5a08e6281812a8413216c40f853e83cf470c707418f9d9e038c72740a79b2a061c6e540a380220004053818f0146406a089c6b50e7d028e10482531f9a46941b982b10412094c7e6919b1d0600e481291bb20423db40c581131e4e0c6c25987410f2a1e4c8a38f990eba1e843b581b900fe079c25c80a2822708241298fcd204a0dcc158919b1d0646ec8108f6d031603e4089809100d206fc8a0830704721d041e38f988e830ac46ad42099eda0824741803900fa1d6c3b380a106e606140c491c91f3108261b982b123360822259c0f906e6074c18d91e9066248740b38f990382408c0fc8591027d12c603980de878f00e444980a1078e1eaa089c039022508267e681ff007a46e43ad87a70445063e0538f6d000237e480d82b1010e470c8fa8f271dc23a0c7f481bf01f601040c58f9901421da43b2876b247a455c3c887a503ae04ac0b481e70aee408a0b0c2e705fd029e008800104060a9c05382b102c2063c73580391ef63dc41b991bb2395063e0b082b1031e094c7b38f7106e6466a0c7c1611ee20ac41b9919b1ef23d9a0b0c2b1054e080c25881b7037207040df816104a6063c1048fd91f4e415c746837705b60a3c2be873b030a16ec0fb4209896206e40df816104a6063c1538203041239e4259857c84130dcc25881b9037e0584129818f036e358410182a71cbe46142be818b1d61063e3a88fd9224a3e9a0b0c4b1038206e41538203012601a40c7874b22ca39e47dd803900fa1d6489f917d229e09b430681610e821cf41be8fbf0c2208247d9477d89520fba3a5c18f0e9612c40db82b1054e0ddc905418f8e9612c43be8fe5031d3f868928fe0831f025c0e081b9018e06dc15882a722ca3eec0378ff1031e40042548fbf1f723ecc30883fb0e86453a3bec1b9036e0ac415391b90eb249941bb8fa68e9712c40df81b9036e0ac4153837324ca1d648dc807d007200ec3a8874b1cbd1d461b982b123363c648bb8f8689630a9c10180690ea2483474684b120b112d620483e88963024c8bf82b109620b8437286db20aa122c82d44b186ee1df47d343c7896a12c41e3520fa4ba3a6a906c3730562024c17082690f8245b48d7875d234e1db4906803910f215f403f84b1030a483c0c48fb90dca3ef2907c3732391483674f86e50db63a6c2458ea0a41749943ac92668ea30a9c3a88759040648327f8c06f03a6037a3a8c2b123721d441b98ff11fb1482612987509fcb44947ec4751854e080c049806923360b847f186e50db609a47f087511fc948162de81f8a397472c2028f76a39748fc03f44b389661efa73ec76310261322259ce7d05fa12cc7464e7d9cfa06247c3518584a63c6417e8f36a303) (ReplayFast.packedGroup 6 0x4ba85cc5ab0b0942460e7834102f541be0e480dea0b71b941bc82e2a0af072c06f504d89560fb2819c6e5093a1382812c2ad050e408e106827ca04300c408f501b8d023b62808d0910e3d40361ec80349f9b01bc7e6500589e2356a7f4c05f05953f967d980df01320d0a7f1c44f089a392a7dfc6cf0def1d4c44244b19f7e0ba437b8fbf039207e40f9856f068602640b987cb0961079e0f383cc9fc3053471d4fd98cee1a2c22044b186b2164439f85c10a36128425846f7839207e40f9856f0136164439f85c10f461bdc7e6c0730a351bde0e481f91f66164428d831189561cfa184c3090dee0c427e3c375060e0ba47df47c78fc21f1a7dfc1c9244a07e20b3c1bf01f6059a7dec2b106c13eee15882da84d7038401c90bd0b7a137c0c2826a9f67026c15b80de9f5b43bc8588fa78d1619c27ccc2bb048d1dfe201877f00fd3e46085833f0b361f627c3c0f701f638f27bdc7091ef3164428b4f7782161f627bac06722a93dc60df8167236604aa7b6c05f00693d3e2ee870a9e970a8410082689e4f0374124801f21753bc625483ec9d3f128c74f4ee7839e0d0415b83609dc30a4405a4edd8ae202bc0da4c1b95060d2460d4ed98b9a17aa767c843106d3b0627885509d6303fc0bd4ea18d0e1cea74fc39107d13a6e41d885087771a3c37743b1876200841dd4e9590ea1d4c3684e878e0e1822371c67d0dc53a0e11883029cf3190c3014e2f85d20c0a716c4dd0b9137e643a88530cbd36f638286050c06017c1c683b29adb09dc1a14d6b8baa19ba6b0c5690876153a6aec56b1ab705dc2a84ad38fde203a561c5d90bae00d2556c69d0e7d297e2b3873a934f15b48f848e985aa037a449c6b70f7f1ad406f47aba3320daa3d2c1ed01bd1e7e15f86c28f3745d43cd479184ee19c23c0c2d90dd51b8e04a80930d97173c32f4599894e1b0a2bcc0690ff645a489787f7001a08fa25bc5690aa90efe30a8849101507960f283bf014112ce02c80b2879303b407080eb1d0d0f1e1e791e101010f160e591ea8783019c284889721ca04c2190c5db0cdd08e62b781b483ef00fc1fb83cf03cf478403f41e187fa100c81941a985620dcc8dd418f820a1f2a08ac59909e2153a072c1cd020a05ea065c69908fd029e02990b88147073409c409f8bfe0ee2044c4f10ace16242a740838d120392008c17b02fe04342a7400180020044044901b013e3a54041814d1bf1027e04183c51bf1020e0418f99238612da044c0110002032c04480e901da038404f8fb91cf204540a98ece813f027c05180a703523a320c6c1c706ee07e2053c0a302a63b9a051c0a324c2448c0d282910d95028e8bb8d6a813f41548bb814d1e910226065809f011236f47af806d01c644b47354089813e032c05180110002063404481e723861e7a044c2a7040601a405387ab011247cc0368093225a1efc0c781ad2192023407c803708320ac41b982e10dba1b8c26c82690ce6182c3e08ad3155a2a743a383a103c23eb20c6c09f019612cc0c691f501e238aa04fc1f7013e079a0fbc791013f032c2bc800101460a9c101809f010e0f2204fc321002200041bc809f23860ac411c409f813e020c6d7409f813e3fa40a38d94813f027c0a381f68643032c19081d901e212cc8fa8e2a8643032c0088001064206340f391c306f238ac07383c71af90c860c6878101ce07dc0a390051b5d07de6ca91f51c9d06366e591f50965032e00880cb064206340aa8f5e831b0c8406580a3002200041e0818d11260ac40fb81491e6e0dcc8dd8f4c8afb178c90d418d87821e9444982a7040601a404991650afa05240c6917e8afb0a9c1018069012615f48bf47a587821e94449d1ab02aa3e9a3d2c2a7040601a4049916522fe473c0a4873d0f491b5e313870a8783054c1e0457d9f7212247dd43c182aa3b3a190c0cb01460a9c00880010642054c7608fc70782071c0a68efe87833dc40f98185034a0bf473592331ecd0c86000832106ee0ac40e481f90b7a1cfc36e82e08643000400880a301960f041588377039207cc0fc81a70afa053479b80fd243e04ec19085910dae1cfa3e1c5e50e151b5e17f873b051e1b5c16f457d87820ddc0e481f3034a0614153820300d2024c8d587c3037e45fc0e4837703e60f040d28185054e080c2be920e8f87397c91992388f4b3d242458f4e8f43025c0d943c187820ddc0e481f303f215bc0d987a10562025c7f884830b2a4034158920920211e8679b81451dcd0f061bc81c903e607e42b781b306f207240fc82b103e615bc8d0418d9e9212247a540cb81460a9c101801100020f040c68dbd1b96029c7078dbd01961e7e15883730471032e7078e2b054e06e40658d7d031248cc6b640cb854e080c0348093012e48ba053cdcb0372365405381430195063605182a7002200040c6879f23861e823cfd1c323e60a9c3d2879e8f573b9c0a88fa68f4b01b489690c9011a1efc0d6801b081e0ac41b9808720020b8428d86dd0dc613743398acb0a462b0a0c6c0110146470c153818d0f4347cc7af8ec11ece47d47358193246506368f982a7040601a40c6879fa3ea1efc3cf418d80da024c89690c90f7e006c01b808722ca09a48b691af234e1db44d3818d0142050c72f43c18002028c15383c1238607241bb81f3030a06946be923324851e7e74692331fb1)) (q (ReplayFast.packedGroup 6 0x22ae46d92831156244412a928b080a4a4c257807300da24a493d814d115e4a4493b5293865249c293dc0d303f203540378f0505c244144b149298b6a055445d491191564a2c25780d300e601bc0368725065207e493d8dad1b420fe42da892912224a4631f8422a4f722ac94580d300da07e494888bb0b6a3714194927712c618fc93d529181a607e4455928b095e0354039806d0e4a051c0a58d8705fa36fc4b182510846191c1708dc291574a2c25780d300e601c4037806d03f2258c211864711564a3c6d2814b1b814a3e038806f029a055478148ab81aa0b8406981f900e222ac45d88c30b6a0b1c7c54fef858e0dc2789c5051e2507de1bf81f69f8b3f1412b8feea51b01cc038806d07f210146f44fc980e201b46f68fc904ae3fca945c8b301a64a0c0fc872500e201bc46d928b029a054c0aa8ea51e060bf41298f00a5170354038806f00da4a2c0a581511b4a36c46c182fd1b4609446d991bb1b4d4a2e06a807100de01b46e08dcd1b42051c6c382fd1b7e09446e791bb1b854a266c481471b454a1e12a81531dad4a166d381471b194a0e19687249ba301c4037806d1ba236940a98ea89ba301c4036814d028e362a4acc07100de01b46e8814d1e2524e6941893912b214b449b49398a46149c49c5283917622bc28f88b692c722cc4a4852d12612446488823b12c549de4509277114d4a060a688b6a4ff052c6d4489181ae139426f88911de949f61288e06a4f701b46e74eb58292053c75a4929927222bc0f18928a4f301cc03886b30c6149de11d88be9f473e8c6e75275850e0b6a939c56b0e753a1e34b82311d0e0bfa938c07100de0b9c192526f8ba618ba815c07300da383412a902aa4db432400f8246a4d71d7c3fc83fb079a002403f5269854644aa3a1c743047d499e887836aa4c71c14384821ca4c30dfc1fa83cca4bb07fc92cc2ab047d49462619171a2e220423f8c7f1100148fe86d83e8a46712ac1f452238bb619da910c62522993e8e7d182551f29119e23391ff871611028e6c54b0fb146f688d824682d714ec0b551a5837e03ec098510380ce070c3bc505989e6346e1cc870a92bf153485841158ad210cc08a495d92ba4804388871512bd301e25386670732110a4afc2bf1802254c4a88d0f06be440a4aec7110e26346c38a8c0706ba0d7c82c895f12ba1cfc881c6bf01bd425e3d28972a0bf21d4429865a9043214c41050598b2a257c4ae80dea03b01c4124802b01bd3ff643f88390bd13f9e2af872905ca057c8814e9d8d661cfa730c42124a210924bac5cf0bd125ce2b785c492df07247d949698e7206c40d78055016911fe21d847e907f174c73044578b9a1a142f48457101220fa42fc561237a217a48cc69f0ba2196a48ac3ab075e00d2489c01d23fd23c602c80b891cb1bcc39288fd24b62394463864a91db3f9c7fc86591ff92396067802b048e23f492d86f311ca24644768f3f12e5239647e925b0de6027404b809b11e2244c48a80830d1a19d44728299053619cc2e586810582087c34e86cf123a17aa48ac8e701a2033c47586c30d3e417a489c91511fa496c37980d1019e027404d8913203a416438f887f107225a4361896f0cb2417a4b4c09d012e026c041868d0cea25a414d85cb0d02245e10f85ea9227033c015824711fa496c37980d1013a026c79f89170d86020c4ba86811225245e067802b048e3cfc48b905e92eb245c04e80970136020c346891305320a6c160821f0d9e406c48ec83b10c9245e04e809b0d3a1a7c74e891691e3033c01582470de625d448e88f11e7f08ec7fd4e9d8d1a19ca05ec0bd0101398631c86029cb7181438382fe92871734387909692831b0c39f4921924239842268e5a9243113c2288f3e9217135c2e449098d0e3a72479c68f0e75233e2d49232919b176c35c86768de70cb44ab88f311fa0dcc37948c7812e026c34b91cc8de7025c04d8299052a19e439c86990d1a1a5c10f872b0e1a488446686f30e2a242c48988c70bd60d1c2b290d6919b1cac38f887f1072233c8d2894112122332467c72b119e250c484c347247d23ce196895712121c548e588f3012e026c41c9259043e2484911525b812e026c16c9208924319e43468697124646944905259812e026c1b98294a49f1ce414c5235812e026491a52458e2a1c7a91cc5672471490e76281891c81245638a8711122948fe2b2923aa47b1c5491dc70d232548e604e80990b1a154a8ebc15f23ad48de440871ea46b15bc0f881b0a46722d4297894aa45f10a429f51098e364422913c0290036047a911c3730531488604b809905fa06ca90ec7390361486606680290271485e32087208c37186c385520f895e483643a87530d99482e346873aa4131a4c14c486790ce21d28edc875107a17a28ebc23b1ed5473e14c80cf05c14736118829aa39721fc38f51b7813a02648c04e9d813a026c74e4901920219ec48251a58b9e17aa8d0c7dd0fa5466e3aa8886a33316442e1447d89ca11f28c2c09d013213c42aa4e6d8326061c736518189e2166c2ab517f856a084c1245177855e45328b2cb41165e0e8c59242198432086c385515581260a843bc514d841609228a0c48d070a0f548eb8430a26b0e341dc8639076512d61c484b4a25b12441c2861107a9449630883d2a1d703ec7ba50d3812a123c41a50bd829a) (q (ReplayFast.packedGroup 6 0x1cc1f8807100de3c7412a840502a63d1403e8f470eb61d843b387cf008e39743b4844b01491da6037807300e23c7415180d709c21b14166404781ae0064023916681c324e40398fdf011e24e403980e107e2035c3b486df09c21a6447d476987e2035c069873b215e137c2b881f4816302c406a875105210e7e833840120e90a461f880730f6636647ef40b180e60fc406b80b1052247143d9429186f203548dd83f100e6009c00c83b301c31014201906281630de439d80d30ae248c2050c7b308da3f7a047c939040e01cc0388d911f4a3e3c6d68f9d011e028414880b1051a3e141298019016601cc1f880d70e7623642b784df11c212e47da40b181420a44039873b08de11cc1cf40a180e6035400c80b1016a15c47db873b0dc20b72047c073007639dc070808f0eda1da4050476d80e639dc07080711f1e044494983f10eba46e47c28fb71eba06a41cfcfab08023ed2047c0731cee01bc78580f702224a4c01d81851cd2008c069817b066201cc8488f9700e201cc7c78203054e038404783f100c6009c00c82670f8246bc3ae87470eda46e443c8f8508960e7c7db92031f5536b610389391b2201cc08880711f1e095494988a09b27094c7e84d91840e24e40a788b2927324e410347458126080c3a2493980da01cc0378dad11ff051c45948d19b8e37341f98dc88ea31b8485b474f8ea21fe2263c74f098d081e46883f1004e0064103856d0ade0ecc0118019023e01cc03688ff1b26100c77448ff87fa0fd46c842079d22081a468c20711a215d47e683f10b8224e2468c8ff07fa23fc1f8807300e223442018e391ffd234610388d111fe383474883f101ae01cc03780631c163abc795840301d609541518f3b1e8e366477a82fd215e138478b8f0b08ba00f40aa81bd1e8601f486987589c17234447f83f100e6382c71c81e09c1723fc12a82070aea3f347054ff781d6095415188351eea1d64002807c9c1b23fc4688073040e15d47e6807100de0ff479a8ff72056382e28188de91ff081c1f888ff1c724a2a47fcef50aea3f341f880d700e601bc03684e11c1636b428188fe9c170fc406b84e10aea14047e688ff8e761a6447f4d9d8a0622da468c2070aea3f341f880d700e601bc03688d11b3a41847068da907ea484c70584e51b3242bc9538dc4a0c315d47e6807300de0ff479a8503250136760398d9d209f0ff4202904e91a323441034fdf8806419a468c57507e223442e18e9187e215d47e6893891a31cec06b80d501a60de40fc85c1238a484c34c82de840f23441fe82069aeb080c8954207840e2344039806f1aea259c202904f1e8a0bf40a692911fbd3656153914e9aeb234420188bb1aea16e41f880731b2a419c71cc73b1b33035c235927b09c1365646888bb1aea16e477a88d1080622ec6ba85bd0b720fc406b80d500e613846cc8fab1b2a078486082dc9b2b01cc0378f3b037603a403980711ffe0a8c06b84e10896018c39e90690e76365423890611d22124401c915a9b330fc406b84e1117623446ba85b908d61cea6bac3f101ae01cc201840520ca41dc8398e391b31234610383f100e601b446891a91c4a0ffc6ba8e16a35301b41f883f907ea386c6bac027003235d2708c027003215b41d94d9d80e601b470683f91c21234645d8d9d00e601bc03685bd11a238346d48dc50b224a9a468c8bb1b3a23441f880d709c246a41f880d709c249ec85651a9a3524a2e039806d24d338a41fa8e1ea35316e477a4e1d8d261cea468c8bb040e367470e88d09c671ebc11f48d185fa136c2de85b91c6642b403680731bb201c46f480d50d320b74700825111a138ce1f880d500e201bc03683f51bce36ac6e38dd71c3e07fc0dd873b1b2a1a5434c84711c32193416e8d7b012a12343068dff01c6389e128926883d3052c0dd81e89c3b11ac45d90ad1b3b0fc4039806d1c4e0fe41fa8e331c3a367471cc027003211a41d94d9d80da01cc71383f51c3a38e41fc8e3307e2035c6cccef50e7611ac2704d9781aa0b826bfce2b08a235fa6cac0d70dbe11842704d859f560fec7d74d75876e0ecc34a929a91774a2c45588ba92cf01cc038928d200d24462028fde8f67101483a420780da01cc1038d9300de3abc0a688b2840f0ff40368d8f1b32367448888ab0e420fe41fa82071b2e1ecc6c84911a51601b46cc8d9d00da363c1fc83f51b2e366c6c882070f6622ee45d853112cd1ece03683f100c6009c00c8589254a42a47ae89110766361c6ca8d89089611b46ba8095091a35c43d98d849b3b01b46cc83f1127201b40378d83254a4a9c6c3420780da01c46c580d505560a8c6ce91a91b19081610382050e994a9e0a58505116d4a962de83f91b2d4a8e3fc916921c61fdc005812aa51716a494552a18b9e19f42f5529f8ba618123d9c0430f654a763828518a4fb49f46f8529b8046006484e811ea533194c32885d30c114a5e04887b2a52b3bd427245e98b9a17a28cbce3f037638ea829c3fd20a53d760138019232d39a67348f5d031639da734c193030e39a2949c07300de3c2c0a28ecca523094c450528b915614ac29688c4a4f7009c00c86910d1e0ed2875c1bf21d535d60698023213a05f26b9c9291b0e35c40c48d84925324a46ba818b1b6924a60c981871ae50f1e00a8007078d244601380190bf60eda457c6970e75) (ReplayFast.packedGroup 6 0x418413f92fb803e00cc1d952f9a5f215842ad8cc4a5f3331c2ae8cf8a5e34bc48798604a5ef174c38552f5993a158465452e78bb2175c9734f478b363d1a978c7070bb22a62976cc770a56317a23ec097013a034423e5091a5e2424497652f38ab633fa978cced1a12149465452ef813200ac54c52ed99ee147c65952eb888a4ace25292b2a5d34b740e481aea5cf4b8c01a92e582e62a62971c2f305ea00d23d0c0990f414b862ec821ca5bf07e40d852dd83f206ba96dc7290e4e34a296cc2c717c94b5e06e85a6a5ab21dc40d8544a5a70e2c22152d18c8a1c82967cbcf0cfe2e92956c603255a182a41fc695107d4b363f28370979b1a743674bc3979a1a045e152cb82721472964c4eb0a7d3366964855d0ab63362964cd210ac23352963c5df0e154b169628d210abe2b3a962c55b0ac62b1a961c88125352a661a182b704fd2a5e54b855b15314b0634785d30c6a180a95fd2bf1562158456752bf8aca158c66c52bd81de0a4295dc56514b54ae633f867d19914186830827ea56f2ea42ad8baa8f031a4c3c052b5a56a156c2af8ab6a56b33e42b18ab4a02319f48088974a557091c31950618bb241821dbc05f076d3c762b692aa8ddb13743764d5b8e723c746ad92b3894e1cfa958c84310f94abe2e6871121254ab638390f2a557136c2e052a987c21452953c4d90c7a1b9a8c9c7190e1e464a952c73f0d3a196a94dc7110e3d4a5602b80b89e2f15ac78b4d1b872e346a949c6090c0a190c1d95291a5222aa42b08ab6a523158c2b28cc6a51b015c059528b95821594668528183be48b293dc2c1052d49ae1288368a4b319fc33e8ce0a4a30e642f252378ba618d4302523189f205e42a844578972115a908c3910946110a901c7270b9e19f48e6d0d70bd5417e39385cf0cfa417a8e2c1df03b628ca804d0091535263e0ef898ea36320ec4ba51ad855a0a128d4d23710a1456e013915aa2cf13cc01a46cb8cfa1b2a8adc0d70891453e25786cca24b174c31950fb894e0ae41428033089143de3828514907f0eb441f50d3839a04140be50b9a0b2112284ac84f10c61b32848c5210a56329283fd0cf0e1541ce01a82f520e313d4385506989ea04d428e506787c234da832d24b06d941861068608a0a718cc316863f07cd414626b85c0a09f0eb4304503d8cf634ea81dc2c71d2940ae15682e0a01307744f65005808e2322498c047126125de38789769fff084c15a82849ffb077c64d4df98a42284a4bbc7270cfa173c6fc496d9a821a0469c496b92d619ec33e896c92d725ac34089769fbf03b4928409f80be027a08bc049022d3f66076926a88af0e8c22b4fd3891242e27e2c1d71f210f060e183c0873f12bc1cf4195868e0652448c68d11211d1603487449f6f0abc9364fab87fa3f7a0b5c1c102d511fe2b4847e9f4b12548924f97856241ba7b8c0fb1ee13e16078907e9137124444d48998552226244bc06b112d3cd62b58f349d2f085474b4dad80be36b2135c1d104d53d7615991ac923319ec48c4f478ad64012051c105014535ae3448d6a9c17074470547ef8c3e1fba7a2c04d21751ea602a87a89e8719a487d4f3b856a42526adc445088600cc1cb8d5b05050f1e30883c69e6b05dc2a94f1d8e723c5e0bb8f0b8aa21c241a14e039c06376c12a8fd29c0709441298e029dd307c44b94eaf855e093274cc8390f713a5e18a824a9d23082c1254e778baa1a243024e5d9fb219c271cc7090649389e89b807e89630dd42584e1186f223621e8c37f07a11d0e25382b90cd61b0a1e3c3c70e8534de278859b0a29339e2cd8ec09837306c1a283471525337e1a283471529337666f8ce70d061a0466e4ce799be34dc3428ce699bf19ec33f867d19bd383650a855f130d0e7e1fd839e90d30d0c14390f28f671ecc4348e348f670ff43d94e0b821a47326d6c2870bfe367610682349b33074475841958abe06526c9c5df006936461c4889495a718849194967842643da49ccfc504aa364a488c105230523fe34585e1087219ba470c2db0d260b8246cc1f303f20b6c17088bb8ade3872448c277052d1fbe382911b055e09221d3c3ff08aa0114243837f112249843fa87ef074d22461ff8455008a039c29183a715a6130a43cc09101f606fc89e476d8a4614a468447698e2217347fe871e8163138c20e40a18c224962023c04701620ff4037806d07e20fe41fa8db11b56366405088ba8ecf15c40da44698d2a4232148c1ff1c4d09ae2a6817c844f099c8d7915483cb038c0f242258fc21aaa103c4fb0e1503862c8851a816323fc10340a19c221cea047c1c30a1204aa023c939040e01bc03980471e6a051404783f1209e414c44885bd1f9a36748284047811e24e41f88073004e006405880e1008e101481d84692079011e1f880e1011e081c49c803b00e6009c00c8769028a0894050804712ce0954908875b0f4e3d7448881ff076e179c11340a180e60fc406b80a10f660a448d842258ed2051407583f101ae034c039807100c608943d98e9910f2402483882a324221d643ad876706ea09ac3b6907690f3009c00c845d076508963b4814501d600ec1f8807310f2259c12a92110eb61d9c3d38f5d122208942028e96844b07fc0138019014a112c11285e7076921e6013801908d30ecc6cc80d708d242bc94a476d8386434a3b4c0eb0076))))) (q (q (q (ReplayFast.packedGroup 6 0x13d4178870aa6b708c414e52eda5da320209bc1370a39040608081030e154d6606d81f8a6af072c0d753558ae2032a9a9c56b0a9d4d460fc81aca69f041c28c4d659aca3a529a6c4f90aa140e615982e09e17175434682770ce240e40bb856b0e7a3c2a81cc7730baa1a3413b86710cea129c220838b046218221a5c34b207131d663a8c5f0a4e279a9a5c019004e01b403983b908393cd66ae8f35269313dc22153418032009c0368073077210820b7c34f06ae05ba99ec529143d0bce63a852913cd05be179816ea63b2e5429889b2a5e32e9c29489b2a5df33cc2948a1c85e7069c2b782e925de0d6c978871d05e62e9c2928b94a5e316443cb83591f9a356a8c4c53114250bce174835b034e15bc26b85c10b92165497882f2a2bf118439d42f395324d041a1416f85d24bbc0d3835b02de16441ac8fcd267905be0d3856f0e760ba498e82f30b9211c40b781b086cb33dc5108527196505be8af934502dd0bce174915f05e60d940b78199004a00648c4531d834e135c17492ef0ade1e5c8af8bb505d20d6c1ac91190e164cf401280270bc9457e179915f25de069c98e8364a19714648658514a68f31845ef812513c54d1602388f6a67f098499f534382ee15529a0c0251f654cfe213865ea67b15bc6ad933b8b8217242ca87a4a6730e241f5533789aa3f9299ac5cf0cb54cce26e8422a6630f84210532f8b223a72994c59126514cb62c68d5ca6571b4c90053298ade1c9425885c2a64f4c8c0d35325865e0bfa991c56f0e754c8667f855d19a14bc60cc92f0a63f224c39f419b89d633da0b7c16f05e64bbc0d38359263e0c0c10882350042017c0cd92b308914c7e6ad856f0332172298ec16f09f6009c1c7839706b2066e2b78d5b08f2066c4b9859501bd356e26680de85e7069c977856f02ee163454c835b1e6a1cec1ac80251ab60bcc06f4821904215122a1c65b1042150a96ac7270aba4b5298dc70b1b2717746c95319a58e00d28efc63d23bd4c5e2798f4ea62b148467741a7834e2eaa985c6b31d3a1ba480086e69773168c39f41a79772069a113c2a1044d069e0d38bb4a5e30cbc18052e5865e4372923c8410f7641f212fc07b04bd480e1d18ca890531ddc4148580a3bf0f8431851b19082468e3f58368a2bf00bc97250d789521cfa7b8c83b2035069e0d38baa9ed317344384f6780b647e27afc2c70d9d2f0e5e1867b0cfa2f1232ec5cf0cb93c7e39390d712e9069e1a781a69d33477c368491d9d32097a47dc8fb06d122ae48e86d0834f069c5ca881f8a5a26ca0d3c1a7176118562e887190d3e150611d86148997169c4a042f38b3e10cc2a941a785e62eb41ab8f1f02de05cc09c835905d24bbc0d390c31ecd069e78f816f02ee055c1ac82e925de069c84e867909960e745d48ba70a8246c440f44cb91561cfc2d384cb095212947b448aba0d63dc4455903e9e3f0d6417492ef034e42742b88a99068643cc974835b004a43748d5915f06ca3c7c34885711ebd457e1748a99004a0d6c1ac92ef01be430e2d183dd0a3541ae2538d1b089140fe26580de9f73208432d4f719ed201cc9234f6f806613ea7b4c57108f247d420e4f679156037a7afc73f0aa644643a14f1f8b3e037a0d3c34f034d115e50e8caf0a4e33ca0d3c457034e2ea47a389b3172a3c662938ba692cf05dc9744457976214dc97581a705e6156c5cd842908ae28642968caa88af259c8838b9508ae2eba4b3c3b109ce0b8c25c906b207e0e8c8b28cb1058e317a0d3c2f3220a069a1b2ca99068600bc1b2486186260fba1b2c03309f608620d3c69b19ba1cec2ac856b034e055c5cd8ba917620d9443087210c7e259c5d94e6b8e1e480a4b3c4bd0d9a1a7c5d743659036213437e41a78d361cec2b592eb0ab20ba41ab818506620d3c54c90f306860d6c00f802f00660864181826112ce04e486781a7035613f439082e317362ea45d884291e3239ac1b24f1992ee2eb2735cbb31e3212f40a5814d1f72430c6e543659e323dc47b48f5f1ede3d9c1b28e6a9e333c7c78c8f0d1cbe3cb41b2c36522bd418615e91bc85e72eac17482f302ee43cc86e856b06ae0d3c67390610a3f147c652852313f14186968832e85e71dcc1794b978a5a32ca47dc7530fd10bce5d58b9705e62ed447d852b23462e52179c8fb0c820ba4830817325de0bcc98550618d1e418432192f0a3531a747cfc5750e7d2e5e5cb8baa977f1c448d48918977b13cc8504b97972e2ee629789b2973b14bc50f4b97869e3e7c5e08bbd17724bac5ce8429177e0b8c5c78aef058e4b442738b97097640fa7cfcba917620d3c5d98b8b17364bac21489b305c62ba40f182c71f3e4c540fc80db09c54c5621484bd207d4b9e31b87208def1bdc36851a38c860bce17492ef261a4b9c34782f305ea468c3025313894a11128d1c17323454c46279870aa61f0ca488b451f8a3e14b4509530d823a08cc181530b91e61a3c0d08dbd06061c2c2eb90a0897312f425c8cb08dfb10a42a285430dfa4a962ba92a4a6130ebc303530790862182980c20b0c5d4ab62528442a0c30d0c15b90609cf3174c98042f58d1e39e2179c6430d1e4bc495682f305ea2452982c6b509a61b9a880d1010a891f0615e824684cf08043a387c104cd4c0e2e98606a6030f8431552378d1e48da97fc68f0c154bf605a81b2a0c3) (ReplayFast.packedGroup 6 0x16b41b754a78b361cfa433c70d10cd09ee86e93a900b609eaa52d25b11f9528e3aa884aa94307c42e1446d88da12ca8edc5cd23b5527e07687b0a93b19f478f47ab8e2a1eaaa4dc5a302255266681852f1435150e33f84290aba150aa4bc62d0c660f8432954958d1a176c338427b84ee09ec11a45418e321502a49d4331d5e1ba2a48c5db291f1ae4338527b868a42041b4826124f552360eb85a6a9170b1ca44c72b068a428a32ec2c10cb9521e9a790caa90b0a6c815829ca907155c072851ca903040401a4d99896e36642a7547f8b363fd218fc70b0c66446c18f547d84e60d0aa3dc6b90c550c7e15d831f048d51e602a80b8a8ef0bac17f53df8d2e08c494f53d1a7a200d293ec6b30c6a1a3c9ef86e69feb1ae439f48ab915617ba7ebc4ad094a0c827e5c6b90c5937867e5927d1bc13f2e7e5825504a63f5a7e5cfcb04ae3fd2a3acae9058e2ecaa39c2f906854006800873e8fe3159c2b7817c87530e0421687f10751013602680b4a45f13ac91753c18bb64f02a38c6950c15154607f81030aa11abe3578320a30f026c15c91869ccb064c0c38e64878f12541e3546f85720a12a36c71928d708ec9f54f5b893a0fb23abc757210139d681782511ff5399e733818b030e39d2733ce6703263d6a75fcebf1c993aee75d8e42a8d33af40c48eca9d7f3b340c48ebe9d773aec0c48ec6a8cf392c7218e4d092a07fc1bf83f51fb151961fa837f040612547ec493b8cb224ea740c2551d0149fe0aa927ea8c705540a58da6a8c305540a58da2a8bf09540f3545da2360922a2dc21904f9516625291fea8af084c3118248a8ab160407a853702f9514e10c90f8a8a3187c3854d9f82aa052c6cf544f81b61382969c49b25a55136172833aa89707440bd540383aa04fa9e7d403279e3632a24c1431c91511e3469322a88b174c31b8604856b084c15a8246a8870abc170544189460e441f7543f85ce0c9c02d8300a87b003c00a912a952b2a540f181df13112a564f481dd15293a161fc8e84a8031a24a00543b8d260a5aa1cc43b096d50de2b3858d0aa150d607e813ca8670af4126543183a604faa17c4850989155638285510aaa0e64956542d8e7e50ae2cd9429894a1102a13c9b3284b14bc5d55423a5e22ed2a10c43f0a9d507e27a8518a83b0c9c88b541b868e215aa0cc32702c119762e7883d10a619742f55095a12a196a9b6c59b26d92cd63418b34a82f19ec33f8b36a82b34e4674c68519d1504e0e2817aa8231a4434c82e2a3c703cc8f1540f8a1a08623bac0650ee9234e04d8097052a234aa06c6250969502e2499260a813121c2829260a80f026c15a80dea80b12341c283cc85030a0413e821b0cdd1dfe01d877e9df3070c77c5403829e052475554018baa19c29ffc6b10dd14ff63588670a7f703ac04053f98ebe01fa9fbc5db0f21217e341885ea7eb01cc037851b121d259e2b5896681af035c06a868d0d261b0a9f9c4af08394fc61fb906ca7df13c42cd851ca7db05140a18dcea7d70b9418553e98cfa20e44278ed90cbb197410f8261052d4f3634982d90dd14f0e37f830a8f231a343c850518ada41429e0c68727814d560579354921715b448553358cfa4cd29a1c56b2685197633e865ca1f719ac87d49758cfa25d223fc68b08fd40ce2069032a547159c9e141758ad605d2943c69727994546033915089ff074c27f5265854e49928b1c067254511ee129928688f311ec39c84789fb318448b180a08f63100401f807e83cf1ec43af807d000e08fa002c1491fb20fec8718883002600140f353e7812243aa169c2d301bd4f962ae886ea1eb017487a811ea7c7128439f46f78dee1c7a9f0c2c721454f7e74e86b30c6a400437443b380ba0eca9eec1c9057e461c2e047ab8f561c7a9edc35506a6037a9ecd3d91a821a0c67453d98cf619fc675405380a642ea9ebc05900ba06b29eacf3b0c654ee604c809727714f4e09a929ca7a30bbc83853cf829e050c6d3538da71a300a9e6c5d9045618129e5c1c50fb14f260e481aca77f0a6c14e82d505094e061199380836306d40d8811b277d4f1e1738f4ea78b14bc66353c38b123b029e0c6af0ce14efe04c8034a77b026404d8342a77734242b08cd0a773033496f53a3813a4e8a9dbc173023606ca9dac56118d94d3606782da82eb05d49a653b389e21c2a9d8c0dd05b54ebe15682b30ce14eb606c82daa757083414153a985d20c029d3c4df0dd54e960e787d8a7470e2c01a53a1888e175c1c58608a73f2cfc11d8d02801704ac0058834a73b0b6414e539b856e0a129ccc65904d14e5e1cb8440a72b01bc0e9810922ce05029c9c3252723074c09d538f8e0a18229c6cbf90a562fa25ded38520e22ef29c5c2bb04914e2625483e8a70f1424875538585ce1c2a9a9c56b09f205d49a992ad0aa94d4e2b593530aa2110c0ba90da8337066c67f538382e215429c0d0a126d64dea9bfc2ef0e154df69b5870aa6f7046c180537987124daa9bbc32526eb042438553738c0a1c1c2eb85d906064dc608d8034a6d70bac176803485df0bbc9b5536f81b60fa29b6c4f126a54dae1788034a6d3127c26f48d5808e23529b3c9f90a5e32a27fbc0691fed4d5e9ab92dca6cb0c1418182e7065d2e5e5108b971a114d8e4cb852f161d0bce1798c80a6c3384c81782551ff54d7e0b681aca6bb)) (q (ReplayFast.packedGroup 6 0x395c1118e471eba3922111d2ad1cae088c24984871ca6394420c86d9217d088e0538e4b29da390c9568e5728ae479c93082230ff638ec89791e5060e47cc8768e40aa4b0c4c1f450ed83fe08f41288e491c8e3d7472a47ed8d9203cc14f82bb056e390c7228807113239046ca90ed0fd9548e72b80dd0916125424b84911ca239347298e4f07ca0f84a9185db278239742c484e4aa47166c8775521a1c23952a8fc1bb29f1547639e8e52aa3704e471d47a789fa14243d3418f838607040de8e3b1c7a063c71f54f5a9ea35c2a8cc6231ca9545ea7f8e50aa2b122c728551380e6075c2548fb2aa2318a4385550f88223952a86c6550509455e04684191ca9002e408880d22ae002aa85c4110119542620886251e4e0fa2a83c01b013a393c72a90bb0832394420894f31c99541603680deaa070a8c1538e4723aa3912a80c89529ff103472a54fd84a653ee724831d1c853db61c78f6ca9f3392418e8e3aa9e70fe4a7954f78d921d12a79d4f31ca6029c7f18e4b01e21214864801d1d0a20448b49405281213f471d81d5027553ce0538fe301e212142d784c3102245a4a795457853e0a8415182a51c8a390ca2b8e56a9c709440ff82a3090e01ac07984ad094e394c727809529c638fc0de87f722d20fe4a7954e3812a121c03583f929c61fec8b4912f0fee08f40e181c1060e38ec0c78e3ca9eb0fe472380f304ae00f404087610f9e1d643f994f11cae12b42538e531c9e53ce2809404a9e3391c12b80f3054a1b24166409f813e1322a77c3731c911e9e0a08e3a842b082c10a8302844753b472182a300d6029c725837f1c9247cc864808d1c8200dc20c81ff04a2394424380f3281221e43fa87fb1c7a1e9c897823d060e088c1ba8ee71c8953b69568e57057a188ca75c249003e4322956d4eb255a391aa75ce4906f20ac4a74c1c911b14ab686480a71c96479c24a806d0042014472094e91c8602341f8841924c239443fa91690d9203cc8b68811098a13242258ef30b56394c0e584a5255a501c32a8f4b1c8953a612891a50c221fec897925ca9cf3944a72c4190119538ea0291e789fa141471d81c723cd216607680808fdb0944166457b900e390c07987ed101a21648b4849507f6132404f860d2239089e18e8e48813f0fec24a887b238e0f4c1138e4f0af6027c72947c7855209a43e386a6a9c30ab416d870928b30a1c18152d3856a478e18c8e488d4b0e141c08e4d1c96102c02942df867a0adc143886905be195435d86c50d4a395a6bac0931ae945867738e3c9fb3024c04a8e451c9e126c7d94e31a2c2395244cc25104aa39547208d71100e45847284807900a47cc6b8480581e60aac12a87c987f60f1a3dec45d25a5116e2a690ee870f0a8c03487c8859f244472440bd8006003405e426ba13a09aa04fc487059e21643f69169101a0f3c8f1837d002a0dfc225809f1c950b3e15286c9090e1aaa04fce55054a1b242439459255a153432a8e3d013e06fc7208e3b059e390c30882510d4e1ef411f42cf864646cc7244227801e0a9436480f3090e01ac3bd8e3110261f8426486a90ac20e141bf8387002a003c079848700d6352c6a6867f08b62014403884d10ea197c1678345044d1d1639e8e5680ef1254308820301260aac0348fd9079e1fd43fd9169225e2264183807723661fda03bc0e900ee38fc3a280f50f9546ce0518e3d036e06e409f84b11c7d021e0438e48a34b18441bf849507a9088e100822282cf46948d98166a53318e434b9298a9bf102456949698d2225a2a6ec0df1126044c24f86ea988b1c9c6224b97972e4d9e9b385310a56285a7eacf830b6a3f52a6dc2ff222e536602d811ea9af14bc68054d5a5364ac4a694f078a1a446a6e2cdc5029a3c1aa69c5cd0c2d3a960a6815302aa3a92a68d42717694e0e2b59382988b1ca43958c449ddb3f8c7764ef3a9a23bcc2288e50a9a311542268e4ea2e303b48b8942e923b247495054cf8376141409754cd890e16d41fc84c8a997165408954c189165302a64c05f0771531e226942f0cb2531640787ff0859530e1838898a85f1134a1754c181da101426491bf00fd52fe8bf9177053552f67ba91632977004c1e64fdb9fb63fec1298e129d13073c1a14e818b7e137a6c0ce891d023602772c46f26d1295677294bb03c6077452a54bb963a076c52d4ee5934626640ef897a9dbf3b946cd82551dbd52e6085817aa96f2acc2938aa49253054c4944a8186920d1454054b5865a317aa59c3fb07e6387a96ac4630a8e5162911c5651995410633f92d48c071a3c2e986b3244618aa203c4070c05248e39587271245251e04b809b208124fe4a3855d127d52c604b809b233d3ee6214867f1f7214fa953c691254d490e06780cd06c1488e068802d0d66480437384dd07cd417e387905ea413027404d92229eb31c1c3154f55812e026c9044ec59d9239cc0c58f589d73490c75c4e6f9cde3d540c58ec4a8f7025c04c81ad019a07e42b787a0a3bb158c1a3872b03be419275fc18b1ce139a67348ebe8323026c04c8190912f225c8ee816aa897176ca3d4c8589e2155a620c7270cfe159442b4a97806213dc25b944b0a9d2a1e619855f1505156e2ad8c410ac62a1a2adc55f0ab62a222c5ca970ac6157c64244338866162c2a754af8136027404154ad84ee52ae059829aa953) (q (ReplayFast.packedGroup 6 0x4c4148503101f04ec71d4217901e3c1c72982170b56395c1098e450066007c87583e9281a0fc472591371f5a13c488d5137891612bc7278ef31df219641c094c4a1d7395c72284a307ba393c33b8659197a42d685d8d70997b16ac20292011979203e01983ef288208041f584830952393c72b8e53101e390c1098e450cb2395420884091ae2392c7f185ab07025314873480f8952394c2418e5507e210442048d711c963f8c2d58381007e439c7ef880f04a61ffc720842d041a416e32c8e44a08b103444a4ff78c9639527e9c2b311260d441704f9184aa4fea3a7c5af037a3934243874e9f0b027400984a527e60ac4a824e85905a1ff4725801700263e147268487299a50249308e850d9238ec27e85010896395c7298c070276500c17893749f0b0fc42da80171f22394c24481bd1f0a130c3648e550896395c85886210a6e510427e85809f23392c2da8e5508223e446b88e57007e055436494c09f230fc42da8017095601cc2088621096a35c472581550f621d8c4098ef9013a3b8a77cc017095e393c77984850985222e4458e548ee3140c0a58069012a06f424485b5002e004c15187710ef643ac7ba8185105a515471e487389fa14dc2c047bf857e088c71f806d00260dcca8387bf05c10f4e1288e311c810de61de869d044635c40098e430c620f4c1298e491c82416c1bc828f24a50f4e34e83bd0c621b94721860d1c9242dc82d82ad292a391443994650cb2392c3de8e4e83ab0fec24a81d5038638ec15894ef1df218341e94ef985620fec24a8ef907a7005c17086c50a0216ac85a83d29df3184472183231d5d07561fd8017092a01ac15480930eee20d43bd90e30eb21ff47c88fd30c22390c8bb8eaf1c820c1c01e808103aa38ec28494bb1df13f4e04982a9092a3e4403580170ef244bc3bd87fd07f6004c3a491e507a638ec27e81d51c86530c09f4f9180d6005c3bc912f0ef61ff41fd80130c1a21ec8f283d3002a38ec27e813f060e090ca7d4e278cb21ab23a2c2a927310cae30687451c860abc75782e105ba52fc34b864b065639223a2c6110e8936468b183cc8c5718ac72a88838042222a315d3890c561d5e7ae8e428c5712a41f385131c76143427e93890026455c728862b002e395431090e11cae0aac9f38f911c7918ae8ab8e510916395c5698e54836f088c076c14b1c7d004e0098e51036e072471f81d3039e075c71d8f871ca6052c281812b0f1e20b47e9401781da03c400b448f844638fa047ce4b096a3952009ce55002653946b840138026390c03481b71caa07240e981cf03ae479c71f8e3b1c7a3e1c72980e90122389c0478e4d091e18ac87188831c9213f40d48d911c8e392c1518255007e452a315ce5503ae394c8f381d31c76073c7c381c91c7e03a4713808f1c9a123c71e80910026390c03481b70ebe46e4720862b0eed123e24b848f1cae4114727462b8026390c06c82a705461d5a047c1cf1c7a02440e48e3f01d2075c72981d31c763e1c8f38e550026390c0db80d9092614240478ff7270e438c72382a70ebe39148dc862b1c81389e1f88413081a392c726803f1c4e023a822c39115a539fe2818e528eaf3914723862b850e46d21f9c3450ead085610c828483d3176c335862c80f303bc07580179c7e088c6b840138026089c73f4013802e450c00940179c76088c71f8e55029639fc18380171cae38ec06c82151c9a07a43068249003e00cc03c90ba842b036410a812f8c4a0922009ce3b002606dc06c8d7123ce0fcc074812f217a438c3af808500fa0ff401e8e551c9a48847204017a26e007c86483f31ae238ec0a4801687e7072471f412f9ae2004c06c91e70a0614147298e4d03a2072c71e8e3f1caa03a49109143245600f4720401381b20fcc009926d025e53e21f9c12f1c7603648f38d712192007c1138246825f0fcc0978d7123ce004a1f9c0d9048e007c1f990c923ce35c21f9c0d9048e00cc00983f32a1239521f9c0d9049a546472680d9048e007c00990bb056a39140498217049a06dc72b8495055218ac1f882231c7e1064728850501e252f2097c12f0c1a395431186251cae39340f4c0a71c960c1ca73849506fe0fcc1e787f9039e075c8718f871df2394a097c0d929d501e61118e3f014e542420c8e4b1c9a3944a6790e52811004e06c801323c60932009c01303a638ea009ce550c46395c3128e4d092a35c403c801303ae394a03ccd7101b2091c15a820b1c82095c72390451ae2392412b83731c8d004e72685091cae18340db8307025e1e3c3fe91e507aa01e4007801322a20aa40f4513781b2546412443d187a2392a00bcd71036e082c720803d002e07240e981cf03ae38fc71d8f871ca603a4281807d226e04aa00bce4104ae395400b8e468e9f14043a7940aa3cf3f840aa81c71c7d479628483d2a2870c1c73fc0d9042a091a00bc0db01b21b6c3118e7f0d8645fc00b50ed850e0b727dbc307048d3d763128e54882f141471d420189560fba0f4d2d31c8907561579177049a53f47204141844638fc07883bd07e2105c72594670b6a0504a6686c50d92391ca21836303aa38eca04914303d107561138fb68283012c1bf80f1090e01ac408881322d2502493083cf1c7613f4280860d1ca645fc0ea8e450126080415487470ef603d4a8f814084473954a858e4d255a) (ReplayFast.packedGroup 6 0x3bca120c03f002e45c42628e4f0896257a001c03102520fbc062818d1ae23f8400b84fd1c7603d4095800321c6122c3af8e570f62392ca6f8e54831b00c40948506825b005c018812907d2031471d81c30912000ca878d70800700c409483e907e20fbc27e80c51c76030407a812d02563dd4871800327f104b60628fe08253031471d80c101ea120c25484a3093a394c7278e510386025400b81291eea063471d4129818a38ec2548e7e8193031471d80c101ea032424184a9094612747298e4f1ca2070c04a80170a0645e2064c01d025242d40648e4700f200c409483e90c1a0f9c06280c11fc204b4871945f0ead03b611180ed0c5504a6062812921c61d7c1488d710482390c0648e4729fe39447f080790f62392ca068e5484830a446b8812921c61d7c3c6912f07e203041128240852304a43c7881307e2088c207840b1c7e394472585b51df23a14120c0c91c8d06de0db8080844b09547c881b7800e08f2094c0c51c7604a406381bb037e032471f8e3d1c8e088c085810d1ae206dc7218255025a0894a8b412d818a38ec07a84fd1fc204b2112c0c91c8e030401883ef0c1a1b5c1208e570f6a1b2411241b785761e52094c0c51c7603d4094818d836e3f846b840c985621e52062c0c50192041e15f8e56820b43246b840c9818a03241588e4681930324721802f020e042472a8e49063a514412540c9803a032412a88991ae2222c72640c980f2063406280dd020a38f404880310192394c24b84311ae212ec72682910c1a141ea8783e8852312ec726807905223904a87808a897701e430882911c82201c7188e508863063403481051c7a024406087f722d21de489780130862393430880a122a6005418383d509fa04fa218c18d020a38f404880c1018a037408481070062023c215c3f12a41023e8e987750c1a00fc04740c98062032424584951ca239342899500819301a403c818d018a041471e80910212041c06080310ef244bc064433787e2474a064c0dd056e391410180a1019239320c6c0c501ba041471e8109020e03040188023005202ec0e081b91ca638fc77182231f2e0aec72b8d711c8e390c12a80c91c9a05ae1fe83c68193144c06440e987f20f1c6b840c987de1c2c30e8e54818b00a4011801301be03147218069020a38f40488107018203d40148d4b1a9a120c07480c91c8a063425d8e4d0aae395c3d184ad094e39447298e4f038214ec1fc83850eee1fdc3bd914722d2200c0b581691e0e5014218842b066a0cdc30786130a0d155e44c8e471c920d0c8f444bb831a031472180e901923914101848300d2041471e8091018203d425484a30956394c7278e57038214ec32c877b0f12200c198889b0d4a35c412a8e4923d2391a0c6c0c51c8603a40648e45020a38f4084818d1c9a12a425184ab1ca6155c7278e57038214ec32c84bb16a106360c68e51018a390c07480c91c8a080c2418069020a38f404880c101ea352c6a686311cae12b42538e531c9e070429d83f9070a1ddc3fb877b2256451c8b488030c1e184c0b58169280a10c42158335066e141e283865723b118c61018483020a38f406080a10c221ed46ba87fd03823c1c729838506f31294727418d81d203247228483018a390c0828e3d018200a424e87a3093e393472b8e530c2207046ba40e9818a390c0828e3d0212005c1138e511cae127424f849b1c9a394c2ab8e4f0c2214ec87586311ae203ac0748e471c7e0ff41bc8cbb09a20632318ce3d002e394424d8e4f093e394c29d849d1cae2d3ca728630969f390c00b8e51093a39343088b4ea1d72264872ce470f3339240d48e54819303244128e488193120c0628e4300d2041471e8091020e03043bb87790fee1dec8a3912f105645a440180c91cae1e64251849b1c9a39443088f07002a028444c8e4721ca195435386c529de0b82872c02f28b209fa783c48307f20f3a3ccc1051c7a02440608483018a390c0348777228e1dec40180c91cae1fdc8b480f5003a00bc72784bb050a0cc40b58e530952127c7268e510c220e148e383cf1ae20fc485d44bb9c9e395c2418091018201a43bd88030fee45a43bc882b0caa35ac3cc853b1ca612a424f8e4d1ca218441c286a7079e12ec2164799890600c400e8431085e0e141c0844b1c9a392c1da84091ca9032624180f5005e12ac25684a71c9a394c727853b02d60e1406447958052008c00980de8b0700a401180130906037a247c6670e15089e01180290026005c06f84a11ca1031611380c4819310c4198950c818b00bc12340c181820a7c017824723c60302061c13121ca5012060c01300520a7c060802301bd030672182ab1cae129c72784ab1c9a0e142568e5300463c1c72882a71c8a0a8c72380c9018a030c060829f01ea00bc35d827f050a0a1c19883411c8238f40ff853b02d61e543cc8747105a00f42c18d710b5e123a783c2ab1cae004c2509502905319a43854825863646ca2c0c3f10b56122400b8813105a130c22590b10a6e0b3c2c0457f8946023c2bf8d70859f070c0e08e3b059e38f22bfc5ab0912005c3d887590ec6209440990e7089642c429b857e901b004c09d439180ca01cc2d58489002e004c3fb88350eba20343d890e71df23f84225809d0722128c8588537105213f41f78f07027e187400e84f926fd3c1e03285ab002e)))) (q (q (ReplayFast.packedGroup 6 0x412050c0a101ea02ec7298023002a38f40838e4723fa394406480bf1c8603040018e4d0c2200a4111905706ee0fe46b884a527620b847d282531c9e1b143fd8e4110560a1c82d86a6814303d405d8e530046005471e91fd1ca2000c72680bf1c86184405e80c9018a38ec06080a1037638fc11180e8820f000c72680bf1c86184405d8e5301ea02f406480c51c7603040118029113202840dd8e3f04460f146b888051ca103d606480bf1c86000c72680f5057e395c30882b1056e391c72288990fda365472887b50ffa44b48d28e4f2152392a07ac107002a38f405d8e530a9a393c29b80c9017e390c0018e4d0c22450432c82b71c8903260018e4d018a105a05ec0230052004c00b80df093e394205dc02f0176390c15d8fb70176390c15d80c51c76070c0018e4d0a12005471e810d0216030407a80bd22f2024c04a8e451c9e0d047ff866d0e1502f601780c90c1a092205dcf9f0176391c0628e3b0386000c7268509002a38f406080f500260acc11380bd22f204b41838e3f06ee0d840b981f2817b005471e8031005e024c04a8e45017a393a096c0bb1c8e0acc11380c51c76070c0018e4d0a12030407a8f75029251243df8d708177031471d81c30006393428480c101ea01e405d8d71044638fc0f38e57025a052c7ba412d805e024c04a8e451c9e04b4335946e83cf01e40628e3b0386000c72685090182184444c80a0825b00541a08e3c817701e40628e3b0386000c7268509002a38f40608031005e095405086111cae02ec04980951c8a393c15c80bd894e19ac1428179089102ee0628e3b0182070c0018e4d0a1203d47f08f74814315e4a1e83d4802b028400a8e57004600a400982b3044e037c00a8e57018a38ec0df80910006393403380c10906129c25684a10ef6393c7298e510ffa02ea050c0151cae031471d81bf0122000c72680670182391c03c80bd0ef61ff405084a7095a12847278e531ca202ee1c2850907f20f32050ce4700f2031471d81bf0182024403380bd0ef620b48d3916d0176392418380a1002a395c39e8e53025a391405f8e430406000c72680c51c76142400a8e57037e030401880130b0e161429b853b1c9e112422086550cc209b4198836106ea38fc39d85af08be3942096c0031c9a031471d80151cae391c39e8e530a1201e40df80c10122019c05e877b105a00c42c385370a76393c3358448817b005472b80031c9a124ca8e40bb9c8e028403c8583017902860838015817e390c0628e3b037e02440018e4d0182184424a80150142391c25d831d1ae1028615880158006393405f8e430c22031471d80f5004600a4009812d002a005c03c80df1ca2391c24f849b1c92394c727837324be225a00ac0031c9a125405f8e430c22031471d81bf0122019c06087790ef644bc3fe80bb03ce391c44c84bb014235c400a800707aa04948a541e7818a38ec05f8e431c92000c7268495037e030404880670ef220ac30883730d561b1417040bb800602ec726412d8006393424a80bf1c86184406281571c7606fc0488067018203d46a58d4d060e0bc408784e901921de43bd915122f2454c89787fd0a162264121801503fe08141e787b704bd03260018e4d018a38ec07a80230052004c00b80df1ca2127c24d8e530782393a05fc02f0576478c12340bb892a02ea05ec0031c9a02ee0628e3b012206fc07a80c10a0a45e2006c49d1ca1000e0968d71000618340648307018a38ec0608031004600a41488e431c92003405d81c3037606fc0918e531c7e38f42548375021604347738f971c8a391c1018255047e44fc3ac842b010900360628e3b01920a447218e49025a35c405f80030c1a0c1c03380c100620074011802900260c740068e4711120dcc7288361002e4b8c05e82531caa390430e86210e16395c0868e3d01221de441586ad0caa21a205ec0310052008c00e80c51c76032406080030c1a02fc0968d71063a0c1c0098e49001a391c1b9836125c62224728801700ce35d47228ee71c7a043c04884f52256474c3bc81ff07e220ac72082df07cd00360628e3b1c9204b46b880bf0006183406080f5006201e412a800d09560b441ba8e3f0292079c871812b09fa0f9c1f880bd23a50b46001800d0c4e12ac0608079017e18340968d7104aa35d472280c9063a0c1c018801d004600a4017801306c23b9c8398e3d07ce024419b400d818201e405f80030c1a04b46b882551aea3914064831d060e39541688387001a02441b1916085a3000c30e8e57006200740118029005e1b143648e51081a411427a907328a60a14900868d0e76139c22f8320801b01e41c382d1001a38cc3e6431d85620adc7238e4500f209546ba42919eba000a096d50f003a42ea05fc0bf1ae2120c0018031004600a400980df1f660afca918e57214e545205fc0c5025a3f8405f412d8006395431286211c86395c12a848b1c8e1e6472840bf825a02fc0638483000618340628e3b018203d4018808507e20f9c27e812b21c6079c3ab412d825a39440c6c48b0912547472b412d8062120c07a80c7018a38ec3ac8785025613f4a7f83e682533ecc7224003806204a41f49517006204a41f483f1018a38ec0118029095e005c0968e53031a35c47f08003018e06ec0df8e3f1c7a3e5c7238e550812392c3d88763102653dc262844b12be) (ReplayFast.packedGroup 6 0xa9c6ca912f0562032c06f848309521de47298141904a440c71d40cb9c8a02744738e4f0c3a188433b8e570cb223aa062d0e51ca2391c00280731caa002c6b8801323aa032c6d684a30d8a392c727803f080245c2002c799000901de209845d09c100160028e4d001a39540058d710026394400b83fb090e01dc72791c722d220440628e450136474472194ef02821b1436d84c51cae3f8c15582171b5a094c72040c5a9de098403b8e4f1c9a002c6b88e5107f6001472a801303ee390c3f782af203a03148e8867705c218f449d8e5683ef00340058d71238e1fd48b68e55040608143a28e5680ef01dca7781d585620b820a0c0131b2e4752065c2ad21d901de0028013013a47447218e4d1c920dcc72a86db1cae3944370873b001635c4155821704a6390405e8e4503aa394c724848707f6005c00692d51c960dfc0fb80771fc102f61569274800b39340068e55001635c406e848301961ce40a094ef040a46ec1708e571ca21b1405e8e430fde52fc109863d0c6a088c72784a51ca6075472294e1000a1c2a111c00b1ae20fec00b91c722d22044a1784c51c96112c1d840bd8906002c6b882ab042e094c72082871c8a075410180bc842f002c6b880170f91084e15a911f05350506a7793b08197037439d94ef11c102f63e38e530cb20de2043c3fb10b100360068e430c1a3954a7782051cae184472680871d3e050472886e52066105424e82e3017a032a0a0ce5529de081472b800d1c861844726860d010e3a7c727849100e6002c6b88013002e050415691d505b60b8425482870d8a394c7208253007a10142d58e7d10b1050600b8e5529de081472b800d1c861844726860d010e3a7c727800b1ae2391432c81411c960e2425a83eb2712037472988e10ce632f20a0c659095e124401f84011de60e041d494c70bce1262043c3f1001a390c72a94ef040a395c155840d0812394472580870281081636d90388283004c03991d51c8a05040f3c09d0562037a0a0ce51002644dc2d485b503f238fa043c4a90946394c7278095010d03b615882dc810f102472583f1001635c41678390801b183472a82af22ee45fc757800d1ca21b948dd82dd05361a5c8898ff6801b183472a917f1c8a004c0438e57055e40740068e4d001635c40ea8e5306561b8407694bf276103b68bb94191d5d021e157901d01a23abc0388fd2801b0abc096800c801739540058e57010e3934208888315a5021e0f38e4728ae53947288017044638fc0438e3b001f121c0dd814b07f214140a0800f2979002e0f38e4728ae53947288017044638fc0438e3b0376019c24586c901da39340a594cd0a0a002a0a0c14b07f20502076c69d01da024c72295130e7d03b620880871c7608140768e52840b539472880170916021c71d806703ce391ca2b82231c7e06ec3bd882d1c92081472184110d9216bc263844b0426393c86a88732161084e0f38e4729ca39440438e3b04461dc471f420588221894a848f271d2e0e5498883ec83cf02340538e4b29ca39441118e3f082239343a794f31ca63e1472741b7800620320a0c1bb0a0a3642082ce4d1c86041472081e71cae20146b88e5502820232082c2a300d6005c24188071cae129c2568e4f1ca602541c283f9020a1fdc8b48501079904160018013037a070c71f8e3b044614046b894050ff61ff48978763020a06da0f3c2c129c653d20c7ce57094e393c2568e5307f20e1404a806b002e120c001801304263914150812f0fee45a41e687a70a1253e2097c18f038653e2096c12d0956395410b812e825b004c80e412b80063f848c18e48820f095415180790006004c3ae87af010a08947f08105860e04e207ac38900f2132472a86c929be395a03ace4b007e1014257825500ea53dc8b88e4f01ea109474f40f58ec6204c3ac8785080a095400184a31d3e510425a84fd1c963a142c08e3f1ca6144c2868e3b1fc253dc07a90bd025639247e38f870e16257c22d866504d503d606381bf048238f2074c3fd08063934725849d096903262ea8608810300f41528079078e0204721875900e245f400982a51e960f1c72294071c8503062508e550026032472a8e490f32391c07a94e51ae20a8c03480c11c7e01e4250801302aa03a408284131c9600fc15f88a101be041c04c81b91c79041e250801301be3f6400a914a820b128400988d711aa1b1a07ac4a100260314721825507a635c2060c4a10026088c6b880c104aa032672180c5857a188c80e40c180f21b6425080c501ea39143ac917d0192390c15e80c081eb088c6b884a1000603a404280811fc200dc01f803d0f96392c7208317082617fc16540e988060ff47258e4d0c4212d2064c013227e365430682bf06ea1b0c32a9264818b088c6b886d90942004c04d82b9230e351c03980471c7639347f08505010a4784a028e4f0e8619ac30687bd07a1030600980710c46501c8a686c31c8a390432a8f4a817f0e24a6f40bd89c215b427240bb8d1a0a72050c7d91c790056001802b003600b404e8e4f1caa12347268621081a48fa002c3151c91000e01880031c9a005471e810b021a001424184950926123472b8e531c9e15342478448800b008c01480130176394c07a800521a2395a002c0bb1ca603d405e80c9002a38f40018e4d018a38ec00e802323fa39440508e3f000a)) (q (ReplayFast.packedGroup 6 0x459a0f3c58f0b8e070e24e851a838351aca518540837b0b9c9e39318836f2b0c118803e831f03fc0be418d80aa02ca0b5c31307d5050627c84f7214104de33a829b094e119a097c03304fa0a0c15c88fe825b10ec8ce412b8c764c2a094c1290256370c1298f8a8257095c1288dc082533e0c6df82551f01049e3498968824700bc00e8234820f1a3413b829a820b12f436640f58fe21cea074c6912119023e08e808e8197076c3d540c78d260b6437740c5a6d60c0a060c5d30c724c2205ed43f283102861f0926e813f23ec367408f845e38ba043c5a5026d02163b680850a5e33b2042c76d19ed01f603e8a208103020475681531b5102060a681471b1d01f66fc8a1680f303641244077a4fe371203ac2ed02363a0a032c69f0d9900fe34b8608802f10ec7be40159582158c6844013a5e63422005c2bf20dd002604b86db056647441aa82e0800f073c9e4400580b24e8a001c0071c9a00fc00184a9059e394a001c00b1ae2005c7f080071c9a002c6b880050012390c12a803f002e38ec00980731f66391400a80030eb244fc8938127133d005e00a81b6800700540018e51000e39340058d71000a0024721825500f2005c0428e4b07e20e241f34015800639440038e4d00e6002c6b880050012390c12a807900263ecc72280150c1a365489f8759025648a200ac03f000639440038e4d001635c400280091c86095403c80151c76070c7298fe1080a021472a84b500e9005627e80031ca200540038e4d0012390c0028079001635c42898e53025610142d5857f020e393c40884c301ea3f8a01fc03f1c8a001c726807300263ecc0018e51002a001c726800b1ae200140048e4304aa01e425584a31cae393c3648095070d00fe0018e51002a001c72680050012390c151800b1ae2095403c8065012635d48aa87f70c1a20ac3ae80171c960e2401f8e9f2466393c72b86590d921aa201fc00b1ae200140048e4307e2041a00bc03f08022162001c0c1000e393424e8073001635c400280091c86095403c8013010e3ecc72280030c1a1054725803f002e20043ae87af00fa0204893401780ee001c726849d000618341f4837d1eb6005c7278e57002601cc0438fb31c8a196472a8015085a112c270901f0dbe023c72981bd215e38fa047c5130b7a465a001c0171c9e395c0038e4d093a004c0398077010e3ecc72286590012390c1018015000a0a8c0058d7104aa000c6ca87ad0f6a45b43ff87e104da1a9c19886c509c2112c217853702c60282043c0071c9a127400a8073000a002472182a3001635c412a80790026021c6ba8128810f00140048e43054601e400b8e4f012a002c6b88015000e393424e8255011e395430680e880ef001c03b4017800e393424e8073001635c400280091c8609540098fb31c8a39542068e9f0c1a005c6ca8e4b227e00fc3ac84031f2100560038e4d031a394400a80871cae124472794ff1d3d021e00980071c9a01cc00a8e570922393c8ac84831f66548ca7f90d4802b021c72980071c9a01cc00a8ee2810f122424b80871ca1020618380030026048ca8d4007800e394404080878182395a040c00b1ae200140048e430546095403c816a800f0ef400280091c860a8c0058d7104aa01e40098805020a0fec2438e570102391404d82b901be01bc71d8087113a019441a87f70eea481c3ac87af000e0214092823c81030024721800b1ae2001412a88051cae0ef408282bf0102021c71d8ff1013238f40e0951c810f070ca8e40818012390c1018093090e002c6b883fb000a0a8c12a807900ca000c00988350fee481c3ac87af09fa021411e8125101d002615d800880ef53fc726401780ee4f043de400d85ee3db2004c071000a002c6b88013001239448ac8e4f002e393400682571c8245247244017801239440388013093a037c0168e550c4a10343a0400d801239440388005001635c4009800d1ca6127ca0380df1c8a030472b8659002e0fc40408e41229a48244754017801635c41fe88d6801b002c6b883fd091a02540048e51000a01e40058d710182395c152812f0e921dd4306803d229a3902004ce55000a002c6b880171c9a121c006860d0c46395c15286c9013e002412b8e410af61aaa004c079001635c4043800910f61fec3e782cc813f1b24243800b1ae20fec03c87590ec61fcc409809e801b005c72680050582002c6b88013229a390401e8257010e1d843e794f10492063c80e40059c8e395400290e51ca2003472182af002f1894096400da1ca3944723800500e6004c062800d0916121472b8e4f0566027406f400d9c92391c72a800d1cae0dcc102400d9c8e03140028073002600340f38e4e801b391c00680bd1c8a0a9c8728e51002e002c6b88065018e024c3bd87e11c4d031e06280bd1c8a080c7248e47000a01cc0068e550026031c158837301be0814170809d1cae1b1472786590f8d031605e8e4504060a9c0058d711c92439472880171c8e001403284830952128c2558e531c9e395c0628825038638ea062c0930ef246bc3a240bd801635c40628e4904a639047238373017903168728e51002e391c0028073001a004c72480cb23aa031424184a9094612ac7208e531c9e395c0ff809524ba0aac89781412255032e72490e51ca2005c723800500e6003472a800b1ae201940098e450126) (q (ReplayFast.packedGroup 6 0xbf444d8ede913b1a5c34c88db101a01c403680d505c2378417e80471256227416393411279227603680d511b60b840388edf1166226e037806d1c0e051479848998ada4d2a44bc07300e201b46f784931bd1222e29488a0911301bc0368ea5110736840a38d8690f701cc036933290f314bc4a448738c96378220bc711082d21c6163907c882f19ec34f841690d31ca49f24859815e20b634c829c90571a5c9914825843e38ba410c07300da108c321934a90232044487480d901a22ca40fc3452899204e342923a902316449fa480d901a1c944aa880f01a6200c0fc480f8a522512406c06f00da01da403d32303e5019633d8064900b01cc03790770a0a3d4a401c5911f99200603980710fff176c35c8632873f0e7c71a93f120e918be38387090c5e41847ac42b98cde19d415c945a8a3f0adc28f439f873e52cc71447fba1aa35aa3fbc10d25f91fd630a87f3a60e1b3a229c69f08a61b32105c5d9041618123f8d46b23364a6a3f7c9751d364cd23edc1d70e7d062e3ed8eb8830f061c0c581891da1061e00181871cf51fb67d88f73030e3bba3f0c65920591f6e7378193030e398a3e7c1ad034e1f623e6c2c7164915262a484a5272d1f2657b876f858e2f42261c70f1a190296242844f09861dbc05247c7858e293a042d31127a101f6042807c88bf117c8af47bf9e4a3ccc32c8f2c8f7b1c2c3dac4f909ee00d23d8c397278d010e49080431cbe11547a4406b80ce01ac79547af81fa464409d47ad85c2037427247a78d061bf20e5c5c9039617023cdc55d0ba21a7c7dc4799a7ba170a1e1c47309650a9e2b092ba84d30f0c734420384060a9c13445e38d1a178c13a86708f2b09dc8cf460f8c1e2abc2b18cd6807b00f41298fde8f1b073c19f94b88f13036c272445388a6113432d46318c6243323c2c06d009e52023bfd16520951dee27885168ef327245fb852918050a860d681b50ad64e92049c09305421fda3bbcbab055e2eca18bc4eb02be0c5a3bac68310ed1dc62ba909a8edb09d410e436b9cee0eb432842b385660daa3b1c68112851d860ef815f0e891d7e3878681042d1d76711946c8eb3499ca364757a89a4684a364181830205fc869810d0062036c1f4851c8e9f1c3ca4e474983a205fa3a2c7db28991d0e9d782e08e070e2418883e88dfb12f436846e18c7a0dfa364c6b906411b1e689867f199d1abe2c891990d5b072492b46ab9d4a0544354c14b1b051a9e53182c715b91a9613886728ccb1c1c3828135021d195e6168685189d18d63408683185518c69c4929c880f1034203462b857638e2313c1f30b85188e2b192808c3b1c44a6a4613989a158c547460f8ac21594566460385c20a522fdced30b634fb478845af999a19ec66745ab96661a0459b459d946619f451b45859a0219f468245838b123c722bfc57f148219f45254581839e495a2bfc6810cf628fa2bdca0b0d022842240c48119162b2c0ed8a368af328e44f981df1321155e6988ffd15b91536603854e8a771ac4a53451f8e120852188c5a30621119e35c8e5c8217042c0c043c18bb60f02078c85d08cd003e078800e8a170cb4a3d45078c6a180a281c437152d14062ae922e89ff072c902448f805e123a0b7c5e702dd132634c910a898f16e477244338ace10ca262c5db1f9512ee16c943a896b1a1c9fe44ad8d264e72255c1a50319128e34491fa839b1a1c3574183839a060a24dc55d0df90bc6178937689331a4c9df44978d1e4a4a24ac06710f1124648884fe891f00749a9437fa4f24c2a1b2c37f06c9122e02d9110891315b42e4448389060ff41fc83f51c35120e241840307fe3892241d063080a385a23bc56d0d2a135c1d68476890312040ee81e3153912064c789f088ff1c3c74a4467a13e069a22ec70f058e419222dd175289910c62cf8112885f10948e08422820b1a0c082442d848a0872215c2e52211105e7df871e881f15bca50440b8b9a15021fdc34927c10f561a2923a87a7163439f43d189c21702191c1d3064644e21e7c5a10e7d0f1e06f859f111d0f162ce938287831ae419086770d1a3cea1d4c70f19550e562ed85df05090e461189364870f10ec6cc84f9023e017402a847e86ff0dfc292918886ff27e42948ca486fb147c6548a170a4e33b21bcc51901fa432a1b7c64106810d8e19282bb28b90d063478604866f0ca40b0432b8bf619320cac15f068e076c0ca879b28990c76163902e862f10a4410865a862b0b9c5de42b3a21e0c2a157c2af0566207c36285a9172a191431f8bad15d22ebc38786810e4a0c5434f8bb1062e1b4425e85b10b6a2e6c345832d213a2e2c17181fb14d60dbc6ac834924950c5e43687eb065a26cc5c581e306dd0c562e686810d9e2194423854106522dc216fc56314d50b760ef8e9885a33a5442b85b52599032634480c8859f1cac1728870859b166c2788d60857b2194423854085671b14a3a8b8b25060abe2d494d08557005c3829438854b173438b87028547188ca1942918b2a09b635f873e84d70eb4a38425f8a2e145409a900c848729a41a28a66848301cc9bc40459c36113c70c404392423cf201cc039008601146eb423f86260f9a11ec01f005e047a113c2bb22b9089608e811b1b25088e02e82ca842f1caca0d4213890215a4224847881f303e43bf41ff80b6015c0d941f78206) (ReplayFast.packedGroup 6 0x35407a86b927ee2e6207acb2d02d20d5c5f7809f05d20d6c37d86f10e5e330411d82b3140a078c07a8b9881ab0ed404f816904060d5c37d86f10e5e124c4e2899b13ee0b1c1b487e70fd21f543a9830b0f4e08ec06a8ff51401124e1da816904060d5c396872f09260b1c1b487e70fd21f543a985090c322fac5e683d28c330ed437d86f106160c34884823b024214dc65a8cb70b1a3fd229bc59b0ef5142639782c706d21fa43a987e70faa05a41ab83b50df61bc43d381e317ce0acc884823b193e51fc65140f5876a05a43468d6d02f203d4654449380320ed40b4820303220ba4591849305822b944488d6d045e08a40bc921b0f79124e0b4835715f60ed437d86f10e5e0da43f387e90faa1d4c18691090f4e04845938b2909e23de2207c6b927ed027e0b48357076a0b1439386fb0e5e319c5f68cc3013e529c65c8b2b058e0da43f387d52212280a04fc72719860b14633869d013d059e0478166813f1c9c396872f16560b1c04f43b58e52329a1c8c7390b910dde39686f9058e1fcc2a0433186b6037a16dc5e128510b161a7816885871a1c9ff406f8ace01ba101c68b221506662c6840e82d31cac613416780323c5c6ae82730f6904c69e581b481f71a4486240d78c9a1c8206ac58d13fd034e2c68c6281871ca484c408186ee53a2039c019023a4dc2038c0fd027501162ed868d27aa19da012c0451af500660128019065a1c9400c406f8b1a170a036c2310d2e396a00cc06d003223bc445880311bd01b6036801910f22282036c8ef003324c44aa88b310f2006426e806d0ada2082036c01909ba03a4479934a8033009400c832724e2006600c88a7123614a440840638e5248ea011cedb1b1a094c76b40198032008c0368803118a22dc922870d0e2a21fc442887d10921d4c3e8806f0b1a22e427580810d3a01c445f8025069e018a038c02500e601c431985cb069e0b3c4544081a48a21f43e88885109221fc40e8715100622dc040880111821404458856d2182228a040c307117e49dc9e1854080df200c45b88c3060e01c403788050e7e1a7404088bf24ee3c8c282861881030094400863906ea25ac8a785c680db200c0128575081e230c462889f116e4914386871510fe221443e88490fa21cfc34e806d10020dd41a788c10b8622a433d8559042d01b618388bf24ee150430c86ff0a120c3a031d46b1151008e0118803101e2582011c52912a9006600c880300c50066012806f00da008c00c88c5010201dc0f8811e81230fdc7da4063901e22ca013c5730e75009645988db01aa034c355802511b2009c43d825504ae2562013c0d50d56236c069802511b201c4037806d004e369c023cda504a2368a013c0d50d56236c0698025072223640f981a5033206141da88b3125601cc038806d00c6009c6f28de91b7235dc4ac82c5058602440df913b0eca20d424388970b7a3f22013c0d50d56236c0698025072223640f98199030a009c16d880d00e601b406b82511c0236ec2828047060e08ec197863f0962256a023c0fb037e01b40398e0111b6011c098816701861e1c3c783311c0645b43c987fd02d23e9429b8e0922b643ec32a82031be5035e06a86ab11b6034c012839111b220340f98199076a009c16d892b00e601b46ec8dd51b6e141416382c5058602440df80fb01ae0cbc18391790926121c6ef85bd1bb9035e03680731bb2191c31f9323120625c406b86111bc50e4645988db01aa034c037806d1ba2201c46c839104a24a22403c153029a094c75340258d5622cc40680d501a601bc17e88d9004a0e440a9814d1d550e46037806d25090096012880d004e0bf400c83b501a61aac0f98391046a22ec49588db058e25421c8c8db12560b1c16d86450c860e4448146ab91662034037806d100e0bf43558888900f201c45988db00e201bc036889d8252518c0aa814b28c222661288da4900f0ed401382db01aa365c8dd8643113238b21dac02705b622cc46d892b01a601c4036894903f2078c297888911ce04a46cb864712a9009e4b188b3008e24ac06a80d3004600649a280271b2e22ec46c88c903b6047c4444027a68a22cc46d80471256034c039806f00da009c00c8807113a07cc2b788bb127a0b1c6d38e010a0a051c49b8d8d1f9a06942de8d791c0a1cec84f83a70d2e0ed46ff489d91b601b440393451166011c495806f113a22ec49e82c728c6370a44ec8b311b62034023892b00e201b446481db02520bf44444807a68a22cc46d80471256034c44e82c704aa24f49478693100d2276459814d02a62034037887b05fa3aaa44dcdc3029a3c1243dc8b311b60534038806f1e2a16c61298f1a85b722cc46d880d01aa01c403685b105b6378417e8edf1136035446d85b105b6235c023892b058e23dc43d89028b6322cc06a88d511b6034c46c889d11c2239c769806f00da16c2473c2fd10192386038806d1f12373c1298f94913b24ac45981e31292076c44e8693264621ec80248d5913a1a4c45988db008e24ac038806d11ae492437790af1f46076c99188c8913b22cc46d880d008e0354039807100da0b846f0889d11aa24f417e8edf11ae23847d190af08452386037806d0286053c6d941939f46064c6c048d79166236c49580d300e201b44a481f903c63e8a46ac92b11b60b1c038806d01aa0b846f088b3101a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98e131873a897f435431944b98ad63a8225ac345068e2a4224fc01906be4c7a24dc6b107a50b26164804509922e5222dc15719cd116618d943085930b2419dd283039900460088552859332c402282c901a64bd219cc01901b6513c84b42c999561a0461380450752027c06982c910ae218c64e8c5f19521f343d342c9868a317a0e6c04501a62e5a022c33b008a07346538c2700323bdc55282c902be1a4449a812b195a2c943ab8338876b08ec15943a58032496c16c86910d621bac26793da86772e5c0e680e900890b46345948e839b0b4494181cc867344545f44335a3f24e4a168c045039a309c6588cb319561a041a88be905a22e5216dc15f08b50b4638a82c9013e1a6439d855924750b261a38b95213e2a92132c5951dd107360228cb118be07342ac8209a1822e520e6ccab07522e5461383450d321a0404f908d164a32a416382d083771a64057829a81871d4c340865d0d9d011664e80c3008a06ec16483a9194e309c6558caf06a2006449a8be9039a006421486850aba24d404f82650ba20822164c6b10d0e242439f81e5046e1e0424f8092837706ec64e424f843e0cda11bc2b70502124ca2941bb818601141d48ca7195608dc6578c2718be093c2758ca508520d14342855d013e27e40dd85911952078c9164265995a04ac131c6931729093e1a2877108520d142ae81bb83761cfa104c2e50e32216c1048851254908de358873f03ae079415b911506c107968ce82db0969030e0618c9c8347193c0b241698d6605a2061c0450752309c0618cab03ca1acc74e835106a6068c65380191d3a15d41a8809f0aba32bc49a8cb317d210a42e782e50e2a08240e6c4eb046e32920d1c6870bb607347eb90b10346110211bd49b27b507960f28019126a1ad49ed41e58c9e4f345ca41a380664aaa061cca7184e01141d4809f0aba32ac34280c3195e32cc62f8429068a223441181a3195a3a742ba853f0dea48ea0ddc69d20bd030e65586850aba309c02283a9013e32cc62f83450e6e1f7c0d18cad1d3a07349e08575084e098406187010671068e04f8345258621ba0b4c5db039a42c4249831e82cb006434386b10dce0b0c484900082c7006480040e389261c2a022c0451939024e00c93da808b329c655804519ba309c97583a90346038c658809318be24d449984290aba027c43a8877111a417c4298753103620cc34e86a10d3e126c39f8351195a058c1a985750a7e035c27484e7195246f473584bd0f4e16dc95e900a812724bc49984290aba027c3ba887520be25dc40d884d0ea61a74350826509361cfc0b181650aea14fc96484ed194a4804654885f0f4e0e9416487470125038e07181a3196224d42148045184e4bac1a2850918be1c8c32680d709ce05a465441a38aba011466e80e3184e0ea466181bb0346027c9f08b2a83770d140d1d28318cd05a625e905481c7038c64e4143859e472a071c04519ba0ea404f8ca7184e32bc655855d0852038c43b905f10361a7439f85752592079465240e3813e0ea466e8ca7126632bc658892f195632cc21480e3195a050c62f85cf068e2a941a88be905ca1c540b484eb194a079434e87ef03760e940d141e59962329c65784290e7e480498984e7195212f43299078837710a465890950a8612bc25c85751dd232a20d1c93518be0d1c214855d0a72058c19a80d70d9632a442a84bd101220cc22c852f03ca16da0b4c5cf0852202c40a885310461b2c19a8544828710a42ae83450eea3c7c4bb905f22ea0e841d2826504c61a840a1816920821c0419d416982c6059489e4143897e0b2474a40e3977e32c206bc01905224f6a022c04501c6035c7fa85db1c1607447bb870a81c715f464e8649008a060c1d88169184e329c6588cab196632b42ae824f068a0d1c11b8aa50ade06840d1819d09ce32a425e906d1ea23bec7518fc1074a03dc0a180e3037644ca127c7110a7901161da87050e12093c24986191fea1ae436483c1119a011434690f90626503c25490528c33035c1274611805e3dba127c24f0afb194ca2584c521620f0229ec09f2475124e9cb8549111d0ed611b8739076a124a284c3452969124e06b82370e72093c1dac5db0d721b24199d0b1063d093e64e8649046e15641d4809f02d2309c6558cb3195a1c441da8c5f066642c491d8cad19620d1c552856f09ce32a425e8f7f20ea0cd4814866b06a241ec127861120290cce6598711194e156404f923b0b9a1c44658809f068e2a942b784e7195212f483c8f7f0a7a0ccc3a6887d25350ed6388855907690f561a3923a876b027c1ea430b868a2e22162c711247508de9058b94840716443cc920082d31a0c3428cbe813f1c9c65783b5013e1ac429d83d306f9034e2b380d281eb00643da94210069035600c857c81a700642c692390f320f4a04fc16906b60d5c1da82c505d2027c06a80d31c5e022c07a84f10a6e529c0518829068503d64f19347027e350c0a98d4e81a70b1406a80f513c60ed40b4809f0406317458c8c6906ae2f7c1ac86fb23560bf48b9853718c24d1c8848d431aa21f5c12b87531aa6355c3d391bb216e318c06985c681eb035416280f50e4a31aa07ac71d058a03540b4835717be027c17483b50df61bc458c871f10fa1f4418582370476319435c85db098a1c2c319865309e21fea06ac09f02d2) (ReplayFast.packedGroup 6 0x28be99e8cf494232fe429789c893ff2fe42908bf690b7216c2b2855f19891e8e26887a312e927e655e85651999216e42d8aa8931f19ec59a497789a2024a4bac79f24011e8e1f0859124021e8c28d4971999e159455f496f8b4a1cfa446c7150e22303225dc693111a12ea4b5cb91068a2e024b4cebb1cca3afc7ab49638e561c9c58943c5878a166c92b4961841a1e92389c7110e25257e38382eb05da0bd632482f4901f203c680495ba4462aea4acca6f068e2e024aad4d7143125462788ec10a9e0394908851a92931e340e78eb1060125165fc856117e1250e1e284f102ea4b2a49ec03109e6432a49dc1f706f124de3849486926b0bfc182811d0d6924ce0398302926301cc35a8300925f075c0e9851a854f0a9c598856314ad24ae17f8301024653623d2c2eb0f492486980837092372fc42b28a7a8e271c4c38a8c048a9b159c2a64915911a0a5a488d3df0089243e5088869145d240e6388565153d23fe562855d155523ee2af8cd291ef4e940b8858d24ad23be34a910a87a313d41e848eb80ba047a474c72b0e4e315a473c347149d23862928cee91bf16341e985670f2216642a748db8ff6171a2a6c7050b1a15341e9404d83f201340da48d9816a487246bc2010efa1cfa46ac18d05352326a008083118b1aec22048c38202047a363c42106c916be2d786830d8d230602b805b036922fe2ca878e91730c6410e48b78d062e82435c86b1a0522ce6838561199d11de5ce8d0688370eb426b8477094643bc20d48b1965e159452c48a981fe43ca453c69726b503f6383870506c603f49c848a3826a222a450c0dd09c5113e2278b22913f14ac68348978ba20c5a449c52f1339223e618852118692236946829891170f442eb83149113175c31844cf899e037a43dd0fd020120464088cee90f333c42948a1a90d7158466546efa1fa4d72150c53f0ddd090e12182a1068e2de242fc033004208d21e2c4f10789216e2ae8ab490ab0d7c1ae84d290a70c64180485182be4102269c4d301bd20d698a8d0090672cec2908b3e90531e141814553824613ea27cc4f709f2110ca0985529047008481046e78e7216e437342a18692090a054c01d01520a82410c7390dd1206e4c38a1d1882281a40ac313084120462948a18901f158466441bd8f2206f2406d0690ef50bc61789392900713cc3b8480181fe047a164c80310022a9a0b9c2e9011e35b40b982c890173b0427880a30a2d12fe2b6944e864312fc19045778aee3f9a11bc6b10d0e08da404c78b06c11ff63fe8e9c900f1ac439f81d706c20adc0f24805895208fa11bc23703c9200e2af8565194120062ae8aa28ffb075c96b83608ff7036c0f947f38b46037a228d4611b7d113e22887f3089e113474547f3a08e11547464025804a35fc22684551af91146747905508a241223f7c5a304d904c609881b28cc34db433094a68faf1aec06f47cd8f42037a3dec6ab039910ae0f192670855001e00392568f6b4dbc89c430b86162dea19cc0cd01b2036c0e781c906721e1c238921c8f1f1e3c39f47a5847a0c0a140c17d031e048c717409fa936024a022c045069e0a0404f804506b224d41ad879306f91e661ad80de839b15bc0e64793a936037a00cc0190f791e4600c87b48f1f00643cc408580320212245c0190915031600c80c4828300640a041b7803206da0fbc01903ed1e1e00c90968ef700646c9477180324c6a112c0190449097e00c825e8ecb00649be412b803204aa0dec0190379001600c80048ea300647b6400d80320032005c01900151d3600c94dc8e8f00649bf472d80322b0a380c01924f90b4e00c82d28df7006444946f980324dca0d8c01903611bd600c9380862b006418a434b80320d2a378c019263d1ad600c936a8d5700646ad46a180324cda177c01905dd19ae00c903e8cbb006497146498032245230cc01912dd15f600c8fb28a8b00647f2454380323e5a29fc01911d114f600c87a48a7300648f542d780320b5a1e8c01921410ea600c90a481bf006406f437f8032422a01ac01900690dc600c908686631a4c1bf42818032011404f94cb06b206441984209908a150209dc84f1089027e1d48cb11956317c09d820919522a942b1868118be027c4fc4209996232ac0228ca901e2327497a89f903c62c9425e8681058e1b440b3c86d10d61fac41994a90b6d04ee6558c5f075204ec4fc8aa519621a0404f85590aca082464e409f8692027c42b87e506e22c9209dcc5f050201146558cb1172a15bc0b78935164a0b1c09d858d02cd04ee04790bb288e32bc1ad835913f232741e88ca52646329c97584290a72046c09d835717d204947968f371e9a36bc3a881551e1914e64fc8ca5261e38bc5f4813f051e04947964281995615bc022816f050114269d48357065d13b688691a9241912d616387a6840700641014371858e0d240ed83708877178498843d186ae4ca219dc56919cd0b2606a879085030d94131d2010b221e5c25083d0839b006499d416fa18221740b74045867600646558935184e0a0425a81cd059201141d4809f04c61ce42ac8569025632746568b250d0a21bc41d87d51db251b410f833717d1098e13182c8879f1634a1b93490aa50f1e342862285030b24022856b04c504b600c86b1121204b414083cf04e20f1a140c6910d6210ec09682b70501)) (q (ReplayFast.packedGroup 6 0x3862618c05d00be0c12615ce371c5619646fd4c279f5649a20f0c40307fa078412b8fdc98430c9c0c886f292431c144904c1d847e12a42e04c0da0ba384c200904a87370e6c35a4c079de2413439f4c05a5060d925a5c12516952fde0928c1097d333dc0928c0296a32ce42148b54969f174434f81c0966b0bfc180805b218d2cce1f089370a320bfc18084f529b12cb68618092959b18a41924abd8e7a0c7a55cd2831a292aa67438231169e0c1215ec2bd0209227e44f8cb0893f164424f4a8399fa157c55f477b86be159c1ab858d07a600442538443079e00c40bd47479e9e1dec3a342ad90b206ec156821494f3279c2978c76878b3d1c1e24a7794ee29e23d5c1df0f55254604d892d812e473a48fc6930dc12436395923a91c3026c04b829a8f8318e43e040898ace16244a88567254602242c481792422170c3e5851a90d349ac9f546e38e5a1c2a365c94701bd0aa60af881e84cf1b8c99a86cb0552099a1ccc48f0f224d0c00c8399006914966138525186120ae7078e150cb237d240dc8e119551e8e11888c71d0e0bfc1d583af0d6919fe11480c48b070d0c744818e8837231c11880751d061c1c1758649007d032e0658bff01962874065841b18fa24b455e441b883614bc065894f173a341220dc52919e6032e20d80cb1391114e2b682028837032c38e853108a61de45f08a7b14222fa40ed87a30cfa19ec33f8bfb18022fc4321858308351e8e53d8349121a1c9c415870d2459114e065871d0ef228444868b9c8197032c4d980cb0e2a114c434871f10fe1e8ca128acd0e1a29ac40d8c410ada2e6a434c0cb1715206e47e82028f4714a45d34453819614a42978c0517ee2e9c229856f10d1114e0d38c3487b30d244be40cb8e2a1c741ec80cb08a61a5c118891f0f461c7c43f88870fba1fac93d881b150509ae321826a950730844c0491f8e2a1c743869367130e279c1a4871f10fe310448f8a0688a7032c1ec84530f46261c40dc3490e2a1c7c43f870d211e206a3d1c0cb13cd114e393898712aa19f44f38349247a158c50b40cb8f4608c434b80cb07b21c5438e871f10fe114c5fb92e50e2a1c7c43f870d18362a0c620908d1851114e38e870d15262cd42298c4118da247e1d6832f1d0d114e11884528f471e8c5fb871507b2247c496c1db06921eaa48fc71d1572303454147a381960f6438a87270e3a0bcc4968c790cfa173c849821f0f4648ec415c55904051e8e38e8453a5ca306a065c52f07b21c7455b8c77019630d4610852f156e0d2438a871f10fe1c3462093c50e4e1614596923c87b30f6441583d90ade1e8c38a845310d3080c0c886ae88a715bc38f88850ea621fc4278881102219f42e7901121260e7410f8b511c3a1c74517856f0e1a281c2298b7915524b94599886887b31e8c60387150e3e21fc427871d0e4e4d9c03e83d912aa19f42e7901121260e7410f8b51140e285c2b0923d068a4b944eb47a3980e1c545fb8c1d10561e8a1ecc8c704624d941ec93248f471c546038bf7183a15bc2988c2b123e38740c887a30089247e48f8b9c98571c744088b31181b19f46064c1d8a5e1c7461a8c1d184308c49724c1d8e3a14bc4aa8585181b173c849821f25c9301e60289e687b304741ec4c058e3a0bcc297892d173a31da434ca070b5e21a450a4bf78e2a1c7c43e87d1068a0b94186814b0f552fbe2b38e1c97db01ec6fe4b8f83ba2e3a5f5c6d70a392f9e0ed8ac897bf28d425e8a0c97a70f948654bcd845a4c925dfc859205606ea5dec29b235a0a725d0cc29097a30d243dcccd0ac234122b4c87b023d116e2b4845a973b15bc1014b99840603444ba43d9926e0f6435a47f38b4a1fca5c8c8c70d2e181438386f8959b0d2453546f9a61a1be253bc349068a29da564ca9f03c62b3254bcac9238a40246444889a4722a5a3f8c5d3111105ce0c8817288570d142154757868a1d5a0b7c57102dd1c0e38887f08e031c0c99c451f8c7239e2050c6390141136e34085e881f7136c07d438d871a433a283c5070e01140e2b48502891f00c424744c38e1a130a19ec33d0a3d04de09b867083831c640e043878ad20e1a065c34501952e2617394da97074b0494c4b818cf6425208cc04902310a9638782a481f3054c07c4b7b8d1a52b25bcc8791a2106de46381b68deb1bd449a4b5183764cfc9aa4ac99536262c0f18ac88a432adc2908ab2969f01747494a65868e2992538cb83068e29c259ac9e70a62317a4e9c9d306920d144c04a7997a60d1c53c49d393060d1c4e94b338e3a0bcc1a28b3193ae14a46184a85950a2cc41a38cdf0a52260a598c9d30a523072542c349068a26042948a84965b15648604acb8e0e2b2c35a4b2b8e121e34a1b4b29871e2c9e02e83b8964714f40d743b38d7e024a055c38f07650186055806095970f943194771a30a13c43b84ac589d60b3a2a2c35b06b21512561c2fd0c924c0a557d0c90841239e4738ae08b47168c04947f78e721c2c08087f695572aac5458349184129ce539834717092aae1a2834715352aa6148858d1e6a0f3c0b89256954f08b43d24aa3967e158459747c181421f0473c4a9da2421e9254bc58d15230a4439f86c10f0d1e8e3d1879694df00cc1c9837094cf00c422140c18466030252bc62f07b61ad247fc59106ea171a47dc8ff0aca23ea525c6c10c59) (q (ReplayFast.packedGroup 6 0x9fc7444c3182be3492610c68107a930361a288570e6e1f943ef927a978b30f41a28c808aa3154408f4bb983e6171a5d1d0a329120d245474b9f87c224da566c14f004a051402144bb89762932565c4e113c126a65e88681178d05260a489a91b3527860e581f30b91252634089b8926b0c4c86d8860926302d409848ed93ea0d144f04803970e0d145c947ed8fb24b7a3b2c5310eca34ea097c5e1025e0b4a3f0c29b03561cea3d9cd091a2e12f4668477f99921a0c68546f7a4761bdc84147658d021a1467543a38746343236bccff0abe2b02333c81f19fe057c56043a3874633422c9c5672461163e26b868b218916263878a188af707740ed8c8e8a631a0c3408ce08a3317341ec44bb9832049468f44ab8af61a0c3428a408947071c25d43d98e1e4732132c3d9135d024e049837f04c91286950901b1a79113e430841c887f1aec5dc44398b36529c3c88c85087e199c3b243e38e521cac624437ba03634b219cc7290e56311a18fcd411cd634ea18bcac119fe30f4668831719ed0b4e21c8f7c848352649578954842b406c521418b83161a0c3408b9e83172f143428ba28113023404440ed852a0a743468214817b0c4c28c4089817a30142c4808922d61c942b792352646062c19c80ed211e07bc45782d30ca60f8c250859281db48d48b5818b01d907be49a8229045e24c207fc03117a502f60448c0501fe507405e82e717122cd427a85190bf60d8a07fcc0501fe07bc36b809e83df14c407f41c385da04e207fc089180a162439284ab01fe08c4329908f0762163a07fc4ab0b120224602872511fa03b41bd81ef097603fc9d4830112921c2438392a30a32514c12091210622002c7d681c308d208cc94a84e11596113a0e1c3112242217c1f48725063e002ca4b40ff81121624076837b03de12ec47e84ab180a1c9417d805b18e244844958469082a194408f90f5006203fc25192a3088e070c392844f8ca24d84656844e8b1f011460684a189c2128490044ab8b12022418282ff0f66423c2c7837b09560a743468c6a8b1f1ecc0448aa90b12022417f83050f66423c38387250ca6163c630877e8f6702243928ca48daf3d5447e46078fc223b22fdc2e711862cd456645938762315a2c7c2ff1fb60bac8ca458981121c945cb424198620902298cc0505b223f404f44bba43e357a1ffc3ff0806101481b43ff9c0a0ffc6ff446b8fb248720c5c56f2426062c7744089980a02246108b9d193d0fde8588031219502261b9808886eb32b40224327984e01120c5c5930b1e0b5a05fc18b1ae502261ba8089065a02fc2348b9682933ad42fd40bf87ee022405f82fd065a0c9c6029121193e423484780450246460c2b685c90b8611ac23885930b1205f40a443f7980a308405f82f70c0e0f462fa834b8e164c441e841e78f664904656408986ea301464f88ff193e02fc0448c0505ee08cc610822d07ee079c1a5809f069b48042508974869717543448dbd0e15079e6028c21017e0bdc0448233045a0fdc196809f0ca1031e4c38531158102261d88607008a32b405f8327180a327c3038c210976022411480c7008a08bc17b81e723064e5401883b1184e1d0436b920083cf079c27040c78696031a044cc9f017e048c8c192950976181c193912105fa301417b832d01121fb4879834d05011fb61d88045274a052225dc607017e301464f83b1064e0bdc61084bb045208bc0228cad09aa1a3485687ed23064e54018874121ee1c2a3f6d0cd0a364c443a044d58bb612b225dc607017e301464f83272242048c42f91830975064e0c98ede8977079c26283e901c105260a489870fda100c6b941498a6205245a4434b89aa12ec1a5939a8c0f327c602832d1942194a0a4c1491ae62b0220ac22d07ef174c25641899cd235cc1fb8e67000610540c48ebc895b41c44018034829f3bcc7768eea829305240a2814f1e060954782414982923b2412a8ec682934f3c0a482551d51105676583f71d9902fe64f84ad08d212b464f8c05017e181c1818707068210543024607980a12b405f91ab0fe243d43034abd9b1209446c547b5957a147205fc4ad065a0c9c60280bf0ca21ed418189370c42327c9008c048f6b327c6028327095a02fc19686510ba643d430484158e72098a05fd2370d1e1ed430490f5060624dc05f84150dd512b664f832d095a423c65244ad993e3014653832d095a0c9c3d28caa995b32b420183ff1c6932b670f840520d9070e85f81c309c132ae1d886531f3246ac6f091651c3e3d040a6899c895b327c60284ad194f0c0c17691831ef53286997864e895b328419684ad194b4c745da4ca1980a0cb4327932f193d1ed638287070bae1fc418187b506f1327e1968b9699171ce4304433983ae0ce207ec5d301f92d2e2b883b0821f116408749a9a7da36ca4b4c9a916962c120c5c18b04a625a2644c2b505465002638d16f231931ae1bd84ab067a0a52634cc691bda100c8014c69880a0ffc6f34c67a1aa18846b54c658ce219cc04e80d498c708ec4b444ad818e12b43d48e1c98c30174461482b808a0ec424141f5a15e07d2245c05b04221c2c24585d704691f863f0825510551f8680b87e12061317e34f86ce98bb0644174801898af0e7c022465987ce120a1d9cddb1bc619646e9431f81a20ecc39f84a9063d31066fb8e210cb2) (ReplayFast.packedGroup 6 0x128460a8c1718320b1c62f44a18196005466489a9094230f216ec0cb27b226a46408ac11a2e34243d982c705b92aae42b88770fca21148ba927b0d2115460b2942314ee2cac2c68567065e0bfc180822f0aa129ee0658b4894ef032c1d74869865e2aa2410cc0b18a11d8e62a8c59189a316c61785cd19e51286387880310ae21bc3e987e5108a20ec348886909410ed61da8c508a53092c7489476878f08ec56c83fb192d0ed669c8d3b1a6a2d3c60842098b9e4fa410443a58e56302426182e5074a33446848ac1078e32021d2cb5f1a6a344c1da8c9283471e040444165a84605943468a5f00f90596a1181a302ca009c1d284c3187a14a465e45779a4e1d8c69545299812066c6888d091582300c67b857719fd0e960b294230346009c95a871310421cac41a852118424212013c68d06d6009a0b2c1a328461a3470e86b10ae60e940b28a770c9e13642944a77846235ac23180c89043068c447436b84620dac06443ab846239dc328832f0f45068e1d581a3187a34343aac77903360f8c17282a5944230246888cf716922fa4152823b0eaa0c3a3afcc7316720fec55843af904232020d1c3ab28461a3439d85590e26068c04488e51a322cc440883af0ef1149639583d514f50ebe38f887f05ca1cac38683af0ebe2ad45598d1d15750ebe3868d0f19fa2b1467a41a3875e1cac38983ab28461a3439d8559134e068c2928a7717f648ec40dc6850d022fd2292c1a3075e0eac4d3881b0a49068e1d5942316e6068a40dc77f150a2eea3bfc6850d02347c3818ce28a4b0eaca1189a70a4a2dcc40d452595561dfc5dd43af8756508c346873b0ab2269c61b83af0a4a2dce358868d09ba14a637582d50ee90ebe2948729150a2dcc342868118590eaea1189a7118e08c42ea80c9194a09c413a8c8f01120ebc1d58c610189323e1188e770192231c64782ed0eea19243284c8f84624c92605cd2316be2b5469a8c110df6324a567cacf18991d160ef8744959f323c6908b59159e057c6054d1f8d0a16aa68ec4eb1ed12b162e68ac49a331ac43c0c35306aa134c3c04c099a32302438b8c149a331c6438d8d1c999b08b417a420b8d12092c644820a95eb333457a482190422b025e4cb85179251b45ba4d139a5a2b540ef8c9299db29642af8b3c974b2ddc5e58bc119da2e92679c69f057933c62ea8c6101912dbe15d824c916f22dc3418b6f0e062df2419c83316910bd639682f49817302c697875718991a460658be5192e326c30a8c988aef17342bb45a78d221ac4677864f09b21bac9d893ad0b4e1cfa677cfbb05852eee389885b170f30cc91d4a7597262bdc5bb8bcb170e29d437d8bba93b3276462c482199fe300c6888b49187a1bee0af875685af1bec16b882099db1a7c2e882bc862f0c5c68a4ccd8d062b9a5f5d2010b222faa660c6ab08f1202e2b5880a97ff4a8c0e79224973b03345ce49d997fe2b6c1548d289353330455083471849199e3338c3c85b72aac16d45818d7252547fa827119990f3e148858d0ace16041e7496d8e521cac4ec480392da19f481e4215900626a4437883b19da200c4d4821494cf15c42c68a670b851286250831e98d7208c11e8c6a8ccf199c6014ced9926325c80d8c9a99670d7c06f46d7898626a412183e30dae345c6868d111ee221ba4a0c9a7198520f63fd878b12811abe2b686ae8dab48042c8949b0d6e1b5447e8786842b21d441e821514910e8e1d18cb28eeb1ac465042db87c633846288d3b15aa304469182db0ee90c5e68885d1062d307e394872b183d33ae249867499d319d433786bd20450e2e464838b010531962a692390031231663288c50ce9250e908894299bf09c43f94a4d8e0a48042c886690922145a1bdc4f521fd085610a81e31a5e0dec6984a49900648b210aca4d042a2922001ce6728d2000a65fce771722069a27cc4f91441299e2c686ac88d715bc2e180b50b2e11aa27cccff1a2a2fa466884291aa905d62c681750e1232fa24dcf5b184d01be24d806f0b1a159c3fd84f9079e153c533941297ef2fdc68c4cd79c3a1a4c0d5829c99a7231c3964ccd8b2e0d82662ccc519931cac3938c58998b200c9dd84c3259e48b40f18d089917322c9ab4cc392ea164406d925699830d241a28a8e997f23dca1b4cbd9a5a34642918a4299730adc33886730bc2110265ac1cf02fd32be1748e2f1ada067c0834cab8b424e0a653cb7b00aa041a652c68d295619d43388021118932868ae873e828b4f3c7648dc3028a3c12103c38f040d1466a4c851912a9327e9959322990b4e4c87e82f098e310841934c6b8bca41fa2a3c5470e7d315ea14873e84bf034c03e8b970b3613c48db825e988f035401a8d1b0cde19d435e827c91a3078c4684ba9a76649449b648dfa472237a536c72b187529ae535855f175116661af858d07a6159c1ae8599002125265368948987f089c7fa42ab903e0aac8404bfd8e221c545fe4c338e521cac6194bd98b3614dc0e9925696e748ec91e871117b129b6394872b0a5327642948c3e846f1ac411b873e92932524065871d24761c4438a87790b223fd45b949498ab225224fac2430ade252635792f081eb16342b3859301e923460ed8a6c8af725244df42ab84c2055c1554401a4b233a20c7ca9901b2063a13fc9f50af62a82048c8d11b0a100404840d981b2)))) (q (q (ReplayFast.packedGroup 6 0x1cdc11087df02ba0b1c8ee8ac085bb0ce4640833900220ebc1ea83ab19860b721eacc03058e0f545ec92bf0a6226a456783e31042154425e847e87ab14c45ff928b09860f8c5d143af96920ce600880cb075e0f5419c82cd18fe300438a871f10fe21f43ee87d1187651b440f8c3115ad0ce61ea83af2106032c06b801107560ce464a8be31846324448187110e561dfc91d4339a1060ce43078a6d080e304c5fa8c0f0e22204a203c715247a1c7c8cd865728da1dfc6994339a106032c346920117fe257434e86bd15060ce438f923b10fe221417089150fba212413084071036303a203d08118a6102c62743d5875e420c0658011163e2c545818a6107aa25041668b570ec22d4a1eac3af162a1cac5308b0316c2420c06583ab166e2d742b28d1f23250ebe06580d700220f541d78407059a0dac60f858b08ce11745f044678d0231e21d7c3af07aa032c06b8011058e101c166836b0c9613e495a846718361002233c7290e5635a45eb8eaf08cd13e616387330d02223438f91a3110d101e1d783d50196004494883ab080e306c2008bd918650eae1d580d688cf1ca43958d630476310a203c6830d0218d466d870317e50ebe1ea80cb01ae0ebc1b5864b065e07ec52a8fa8875f00445ec83d5054e032c06b83ab075d0f5606b80cb0d1a00449008bff211e1cec35e83ab0ab2192c17083af07aa307c5f0840708bb1c5460d923a880f1a0c3408c6e87ab0b1c197902e875f068c58d83af09422bf21d7c3450692294a0d1c6830b55035e06b80cb1769035e06b801117b20eba06bc0d70346101c5ba871507a9101e1218b1f16ae2c0c3d58a608347068c5b88243248a221c3f587e317151006386886f11020f0e5fe871e8347035c0d14377a47a2bf20d1c24315c6293c56f87ab15dd035e06b801117fe29d206bc01117fe090c06b872b06ee0f0c25781a3150625744a0818b2475068e06b872b0e1a480434e8bff0486068c535920c8787164435685c686ef004406b837712ba0f0c1eac71f10fa1f445e443c397fe2a0c395870d04862c7c5a98b0314c2057c40f86af0fbe2bd439b43778022035c395870d24021a745ff824303460ddc535886710de0b1c440924516d50dde00881a301ae1cac38685910d5a480434e8bff048633b41bb856d241e17121bbc0110d1217542c892570d5a480435d85c709c2101c49741a383461abc45b41a38d5e2bd206bcb8517fe2a1c900869d0486035c0d18729183e310c586837717ad068e386886f110249145b440d78d061abc5be40118022508c06b8e9d0d6638740eb826706c252940d142678d260b5415b8915053211bc37540d781ae01f2110cb17151e31343098c5b18a230940ef845c82bb2c141108a6282872b6c1fd8b6481af508c008908f0666050c91c80d7079d050e0a1815d187a0d1c560415d8286066c0089423211e0ccc1d084c302ba0f0c1338ab907aa423c66843d58666423c0cd83a109862b044288cfe84cf4a2c66493d91a2e099c39b87df0ccd05769458cc927b22c5c5478c59124a3124617815d18a10f0e0088cb528460ccc148908f088a0e840a18d3915aa348c670815f085250c45218bf71dfd0e869ef86970462109c4578b8325f64e6c1e1829a84cf0aa41338be485530aa4563855d15610aa62b2855f19a9099e172870f0ebe2a846418c99190e1c6c2e7815f09d64402110cb2105522d520aec4290e1e21dc735874f2082213411083a102ba099a0a1d4230022050c200846709f213249488cdd13fe223c29087150e560f5227cc46728460044252c68d0d721b242a3873a88cf0044a11840102864ad42338c4513fe223c2909085106a1c5461044678286508c00885db0d1a1ae433882b5064218cc1ef948d0e7d10069ef8427180a032c35c830f191244920a1d423002210040a1923901ad050ea11908f10b60044a11833308020224213908f19ba1c349778779166220442e7871509420d1c233814289431c545c34467956613ac55a44278c724f7a199d08f0bb61a3435c8ff50d92297c2a483328803160406543bf818218e452b43a584fa408c3d241e9a80235ac31c82b503d1059635c85db02c90c5e31e86ec84f3176c23390f904f2516c01784fa861f319c329416587be12941e08632827f14bc4cb401180fa04fc0b29423074a004470e830f11ca068c34e908f17de34342008316827f04fc03e430f85b21a4c04482310c86229c1e1860a827f0594a118011074a0b6434988e50112423c5f792490346190c34e8b31027e4bbc3bc881104122de209fc13f16890b3e2e785d116b504fe5a18b3b14b22cbc59e92b9112d004603e852502ca12841d29423211e0d5409f8ab9187a0b3c68687550b1a159c00884270ef2345c5bc813b923204ec30a42cf987a302466486970462297c9d0819b09f21de45bc82e5047617441df82cf0d3e1f4c25d830e8a4b01f425081652846423c292891b13f2256c34889708a4b508c0b284a11662423c97787130b5e14945178b790d234914958861489432d244199423211e059497794171162258c585871307aa29621d2c1650196300ca11816509421a4406583a509920eba1d2c0cb135221a41d28c3c8d23032c5f783ae8aa330bc5588ce518e61bec66a44a182ca032c6048cc91352508c2a88015169221a42618803076a215c42288630d22) (ReplayFast.packedGroup 6 0x9c072809f034615c49dc94270d1615c405781ef006213cc2f0843b05a604c4138874305f603b20d1d2f9025e284453c84a1068a2c2a097cd1f03462d7204fc011004e0cbc2ea94af07521a2403686f5013e0fdc15c40e5973a4892013c011004e3a842b7807c804f004419780270bb61ae461f84c5241218cc18783db07be07bc13c4027804e01f204fc36b025e1bd2036c7a30ca201b2013c32f00224c8c33c86890d1a192c171802717261f24817402793ea252200ac6e1274d004600a8011004e46dc04f801117b2009e008801501ca027c0088015004e4cbc35981c3254e2e5a0e1c011002a009c9978e9d0b4a0d8415b93c1019615cc70e8bb4804f005401394a5004e005404f8010804f009c53b415992c24e6a090cc2f18aa2c5c5ee8c4918b208ec2148ff8804f005434387750d62009c15882b728020b0c37584d90c9d039606680cf294a0d8206bc2192735009e11b87750d62099c70e401580220054044802707c2035c00d802924321bcc08f83010e121c1c3da40d780220054044802707c20d4c031cb9f0fe6056a013c015002223940a180e5002a0044472814316de018c1108cb5004e192c0e1815902420b6c3408954804f005400888e50286018c55380272736035ca684221859a088216dc72b256a0d1c20041c3987a34445608c031692475c67f4159986a14bc4eb40e588ee345a06bc23115520dcc3e24027802a022403183ad11de004447281430baa009c064812f04661ad41a54063802a0224008806301ca419c68b80e507c6035c00880150112018c1f08159187a070c9488b9f02b615d46688ac109860d1c68484bd221a077451042a7964e532418141d38bb61ae41e0949681cb0054031801101120f840ac80e508ed070e33c8cdd03161cec252857281cb004400a806301120f840e181d301ca166c95441d386e224843d241c3802a0224008806307c20394278859b294e147430d81d30385039600880150112018c1f081592522035c2b9873b0cf20394508871502420d1c5c34121930e14bc55b40e581120f840ac85730e7619e45ea80e50e2a491443f888510fa20e43a987d118522e7c0ad85a5054e0b6c0909139061a0c0c37f891685b702241f0929d0c662a747cc42a78d3a041461a415ba1ee146c1aa9071027105662c881432432146a072c9db0a5e312a031c0631a2e005400888e50286035c3258b6f00c613f45a482a701ca32d46888c0305ca130c95f871904763dac560872b0eca0d1c0ad815902be348466a8d23146212f42bb91db03ba4834886838309de1a8c4138586854f31545ee8c4d185e314411d84bd0ec640540aec43f09c5018e008801511ca050c23b8011002a239403180e584420d5429b80e5027200bc00e843880c7005400880d70c9623940a185730e7619e4044806314222554a4c8769255e08ec1ce821f0c3a1e94a6883bd0d1a24f449b84210bca20a2031c8e500c6050e04492010b220afc1aa837f11fe171c2518b2c827f1a7c21484bd1701018e0d1806316022be45288711068e050a031c1a30e2a018c09f9363068e14bc4bd413f94b60d1c5874063854e018c09f8143854e2432031c0631699035e00a80890022035c55387c111ca050c1108573115e05745e88af7174a2f3a159c4290275057600a801101122a9c3e088e501ae050c11085730e7619e4457815d0c1e29cc60088e924790576008801501ae23940a182210ae6057439d88af0cf20acc4ac8a710d2229945b442b3988a4a44200422189e2166ca5382bf0d860c44253948282bb004400a80d711ca050c4b1898f252215cc45788e706ed050e04486890baa1cec2b984f10e160bac176878d0872192411980c881af030c46388fc81870d5490082bf011216441bf88ff0b8e0ea42518516802b004406180152106035c0a18339019633244018add193634ec38786230d5e34c20a1c0d7002a420c00881431832316c56e8c9b0d5e34c43a2815702be0cec69541438022030c06b883f002a032c35c9201113d035e00a80c30022035c19c80cb1a2d035e00a80110186035c06583a117a1035e2e986b9187e35ac06b8632802b050c64082db02860b7400880c30672200c66489a905660884261801510ae1cdc3f287df02ba0b1c5608d0903be0db20aecb0502ba116c40f42db8286320416e81430a6200440618339199226a416d92bf0442130c1d583fb15810eae95f89a90e6e1f7c5ec815c8673176c35c8c3f292d0b6e29889a924022ffc34e86b92516130c62282db10ae1cdc43b88630fbe21344ec93351ebe2d4216ec14310d22ed2159c6af0021050e06180110196176c35c9201187e18cca4b80a1280235ac13080d7059a050c976938d058e1c5492283f3110e156c3f583690e5e1ccc1a48a810dee1304544414381961ae461f80a12402050c58c852b1639050e35c92010a3e5004130814315fe14ac57d41438e2a1c7c43f87dd21022c3c2958b0681af0f9435c942c8187004419c89a9018634fc60c8c5b15ba2d9c64d823b0e321d5c172815f1a562ffc2ab82b281870ce464080110672035c16e8941002a21a434c89a9075633244018221075e0ed4387814310ea030c735869f043e2aac60a43af96c6298c5ac8b6516be158c34f870f018621d21d5c01101ae0b744a0833913520b341b592c5159e0f8c410870f0d02)) (q (ReplayFast.packedGroup 6 0x4fc38581a714de17f499140ff80fa00441748015264a05a417e823105c64484991868901962bdc07f876f02763faa09fc5d50d121ae40f48320802b005409f81eb8d32074e846807c831f063c13f413f83a6004417481690b0607ac09f820d25c907ae008832f04f5074e00a846900f9068e827865083372d941678a6316422d7c1a4867d07b1066667786432121063e16386a706920c7a0add44102b505d67309090802b005403e801105d20a442a241698022059619793a882bb4b94008413f85d204fc54c40d995320364844415b840219ca09fc0d9050104ee5e5823b16ed03fe0658c9701fe326a090c39f083e011207fcc9917ca04ec6398c990852321a071c32f2752437402d8800802b0044174832f2752160c00a80e304ee43741188c6a81c70044174832f21ba4ea42c1820d031e016c6ce85d50d62038c6b5401580220cbc9d4943505d2160c29490dd002a08c413b82870c96337406582a925b635bc8178f391ff625a425d83c725b10056008832f21ba0ba49d48583041a016c6ce818f0baa230a009c2e326c22bda008c013002200542cd880a81cb08443e140158022004c00a819900f9005600880150026299c03e40c383fe4bf2031c6bd0fad009e1758bcc802b004c00880150186009c0314075845208bc17b801880c701f400a80c30026004491c806311120f3c4bb808880c7004c91c858d002201d4031808880eb01d400880130ad6005470e864b2646030c247813d065e05d40659325051e3ce481782f31a2e0b1c4b440c38022004c049c68d24e501d600880150d2e4c8c03e40158022004c00a8093097201d2060c5611735024e0498011002615ac39d80150d36198403e409380220054009856b0e761a2403ac07d004f4db42cd8942802b034c009c0150022004c84f8bb48027004c04480e50182009ca52891e804f0044009809301ca0054013895700ea0d4c67f8d0d0f66334468b8d150b9e10a45c0869d0e7e1fcc03e40c18022004c00a80e5004e01d404488e51692030416c8693180634346888d1504121a743c040c19692334467f8c031a2e34441598d1480eb01d4044402781ca024c00980890022009c07f80c102d2030a07fc01519a2004c00a809300220394013808911ca346461e8b490c960f8c6018d0d0f66342468b8d1105ca08ec2e682bd0d3a178c125901502ba300c0cd82a4804f022446384270416009a072c09329a1027e67f8d171a2233443cd8d1480c725dc77440158022005484f94d10026004400a808903e2242a00ac0e50026005404f808907c20d4c467806281cb024c00a8013013e02241f08353173e056c4a587f28187004c04483e10fde074c49e844081833fd40b2948c802b004c0498015013e030450888e512aa52641e188851092102c34e85a30e7d03064498b3e813f01f4049c013002248d4044835506a6024a00ac013011200542e986390022109c06088fd077e1c2c53794d10e164c8c06187f709f5005600980890022005403ac6970e76106c3d181ab06e6229a00ac0150022004c472807517660224479868f0c86257c98286f9261a0b5c66680b503d6046c9af407595d201d45d740338d3e00ca03acbb10d222dc2036cb1316222c245878b0d0ba204fa019c4291701005600a8011002623941059427004f17540448d1900da01d4118841b01920be43b68648802b004400988e501864c8c344868f0d2e2ba443c8b7117621a445d9401380220cbc01380cb00263bdc04f895700663a743fe87ef0b4a0d8415881f9002a049c3ec8f7726f5005635980148067009c00880cb00263bdc01980e5013e0cbc6228529190201f4a4d844502422d241a284c32642215c3e98c0328da3442072d2592829027e008801311764c8c36a8011002622eca11403380220cbc009802701961a3c99189570dea00cc018802105ea2e5a009c027188a0044065832f013e068c2b880ff098603944ab801300fa086405781ef00624c5c27982150261086640189c117822e4c0f18a48842b0bec15640e58022068c84780e5284503fe0088571065e20fc234869508fa03fa0d1c011013e009c065832f034608544ab8b9700fa09e40f78219172509e61f0893c843333144e042158022039417980270196068c5a484c326424f6410a89792916249a10ac027013e0a440d1801126461a6c2b780cb065e07bc2ee81c30ca60f6c3c7859701be1b0415d863283871774537870b0c5e0f6c1c483a32095068e008809f004e032c19781a312ae03fe37a807d075203fa0d1c011004e032c2b788af1769027e0088027019631141978529013e068c2b881c312ae004c03e8b49042a02bc0f7803109e604c415682fb20b20e3c9aa4215865e192c6b782e31cea08520e1c1a3065e027c00880270196192c9918941211e50c4a088b931e7240bc53d82c70975068e197809f004e032c3258d6f1006068c66c8c811692345c16394891879068e04f864b065e0044294802701964c8c66194310d363ce44b484bb05e6255c16381ef205e008414790c91fb5027e01380cb065e01b45da40278022009c77b8806804f009c1978011013e176c35c8c3f067218cc90483e50de9027e00881a3013e192c4ab832f1902345c5a482c7205e0b8c34681ef0bc21d0a0d1c32f002214a401380e50346027c3258a111e7e52620d1c32f0022) (q (ReplayFast.packedGroup 6 0x44a0c80ff004e0b9c1af80e900de532c1ae815d18d6074e48480de82bb004401380ff06be532c1ae815d023e00a406f415d8d1e0174305864306c903fe013801105ce074c07f805b05fa047c46185fb166a040c2e98325242a47cc30f81eb02b909e6335842282bb208ca6486c681ff01f407f815d03a6009c411801105ce034c867870b2a220d9430f84d72386108a07fc15d002250640e98027047a0b9c07f939b284609cc3e240ff90460e1c86780fe841b0c640b0415b8bb6056c385415d80fa0044013823d02ba4e6ca11941904de074c1af835d0ef60e84622885b098633741798365041a0dfc851922d058207641c8829682bb508c0ae81d3804e004417381d300b60bf408f8b3502060d8a139c35d05c1074e0088273004e074c03e82e70b32423434a8c6a83a709cc34581d284e70044a119419004e08f441182e704e609ec9cd827f2386063c13c819b964e192c212819a84ff0a5c14a869700aa15a213dc23d0ef64e6c63582798d2e2352139c01128321a3413980bb20560a6a139c18d004d09be04d8097019e180a10cd0c91cc108566f088d2841700ac01685e4804f00441ab8026821f1a64146874c804f009c0f5810e804f009c03e41a3805200b427d402781a6043c0138469043104b634a81a30c09043e013870500220b9c0969117021e0c6412f410f80fa004417394230606087c741810f004e04b40ad941d01a6085410585cf25de345212fc6b31d3a18b4319863d1009050e0a18316825b01f400882e728460c0c10f8e83004e1c14087941d01a604b4028825f299621848f9836509ba107212fc21516f217341054249a3e6398211bc68f0c86492210cc0e310be154a100c35f01a61c14a0e84930cea19dc39c873d0c4d059641e85c68107124c041415b9fea1524466412d8e0a1a3452f8cea81f71c1417382f10c560922028c913040d009e008816502b6009c173870b0bb64b1c7a780e300fa034c1af835d0522423c22482350036015c02f8cc0804f056c0b2801105ce1c2ca0e80e3042207ac42f82350bca014402b805f01f604b401340fb81f6163c0cd412d825a169a0adc07d00220b9c0ad8f4f02ca038ca64821f0e16176c2e5941d01a60a4410082151c3a3a7435986e723e616e431e81ee842b216c6228cdd04160f64106ca851351082e4088d0c8403056c148801106ba0d7c173816501c64b1c11a81f18036037a0f7c6590089056e0ad807c82eb0e3c1dc801f0bc9056e0b2801105ce1c2c08780d306be038c10881ef045e056c87e80e5126a00b41c7817506ba532c06f41758c964324363415b845e178434694c902b605d432590c90842066a0f7c85f046a53242f28051046e192c730819a83430e3c153418f91420b820bac5e10d62315c8ce416580220b9c38592f70bae038c2fa85f904664324730836482874d3470885390b91043e008835700220b9c181820d2736050c087815d866601f2087c14304e20044173830305120a1c741809b021e0d7c09f410f80fa004417381431d06192c181820d04e2026c117810f0f221c14144835f211e124c33786bb06ca0dfc8f9842e821f050c00882e7060608bc106911701361c2c06a825f196a043a0a1c01106ae038c10690f882831cf43c740e3802250749b2401581e2139a008c0150022038c174819102ea04741e5834f264a0cbc0a0822903de07dc05e4141a9a200440a08191002a05d407182e90686068410141418286038c0088191002a05d408e827303ee0ba403983130236432a071c011002a038c2cd834f09e20ba4385832f27520f2c86640e380220ba4071834f0b060592071c01101c609bc00a819102820d6c3c94141802205d41e580e304ee050400a834f065e032c86e92c5043e08c4143815d16662e5a0aec1fb0c9640bc0ae818f1f5107a6267847882eb00440ba93a883871434319419b8ca206660228c270e820dd2071c01105d2050c1a780e30685050e00a8011028605d61a7832e82870ba40c890dd2752016c10681f71b3a1c2c24585d5115105060a08015002206440a182e9065e2cd443490dd275208a411781f71002047c5f5816f9ada0dea0a0c0d3002200541ad859105d205041a1908921a6145a0a0c011002a0ba40c8814324023d0c385832f0752050200ac011069e005207ac9391bd20944700401580220ba40c8801501ea4c940bb856b0686083c0ff80190f224cb49a1866d01e20e620aecb650e4e066a07ac07d0022064407a815d045e0054114879105d216342b385930a9e00d421e854482d30b8c43940f581ea00441748141865e24aa09fc6b105861bac269864e81eb00441748191002a05740a08233046203d487981790dc503d60ae8011046608b400a819101ea01f200ac01500f904ee42e81a681ff176c35c84c521be18ca013c64b02e90056013801105d200549928191027622ec07f413b80220054013813b213e05bc4d380cb178d04ee0088015264615bc01382e9264a44841ad81910276023c1148d490d1a0a3c9db80cb06b200d428482fd169204fc11281c30626194c319837f0e7a2a4209fc64b05e60c7468b413b8022005401382e9264a064407fc85f02d201cc8678210804f00441748015264a08c401388f30d1e15bc0cc9326804f00543b9801105d200549928231261a009c890819102d2046c039872d01fe) (ReplayFast.packedGroup 6 0xb9c181811d05fe5064171864b01a20504894869b06ba0c6435581430b1a237c3c392630865050e0139323021e00441738303023a0d7ca0c82e30c9603440a0869b06ba1aac17f83190cf2432406f81690b2a1cfc4b9906b034a11e41ce8af315ee1da457840d1819e034480e90c9042905062b7932305ce0c0c08e811b05fe03540a182030281050e1e980190cc622e20a0c2e70606046c08e80d50e1615bc8f8861121f2124c0a08676821f009c991856f0d1e1a245cc8011004e4c8c344912928321a3c171856f05ce0c0c08e82ff06ba0c6497088df028622fc08741438346432438585f10429043e008802726461a3c34482e70606046c1ae811d22520bfc18c92e111be1dcc29e846a8207309c36c848281ff176c168815a818f1a2406340e38e5a0062063d4af188d009e00883570022009c08180c7021e08bc07182fd1186047c2fd93d2818f004408180c701c603fc7b3810f8022083406340ff8ba6230c119820c81c7031c00882e710a5031e0138103021e038c00882e702ba038c063822f0206009c00882e702b20f8407f93b30b3646dc40640ff804e040c0ac83e10022507406380e3045208bc11881d302860b9c98b80ff0136025c06780d105c2432414c8699054e02c20acc011004e040c06380e3045208bc11881d3172e050ea0e82e7262e0d7c2c8835d211e05643bd80ff012e0b849278626818f009c08180c7021f4cbc35991df172d031e071810f02465364a68810f004e040c0e980e32756048c008835105c60b9c98b835f24021644148817b171212440f586270a364a5415383e10c42022c0228cad018e3a04001819322c9043e013810301422e5c00882e701c6040c0138233082a52bc2e988c306a22414480892325ee13c412192010d3a11a40a1893f11ea51d443340e38206009c00880e30f4a043c1af835d29364cbc74e86b31c3a166c0e185730bb60e543e281990931043e00880e302c250649b287a5021e040c01381d303e22e5c9cd82370426009ca4b86c105c108de3e2818d0529084e38291ab23ed07c6a0c826f02c21e94173835d02b246ac5f581f700aa180a071c103004e038c35991df004e4cbc5cb40e383e21c140138103021e074c071823d0506534400894190206009c1738beb092205820f8c0e30022230c00d8103004e043ca4b86bf0d8232ca0e1c1c32709074e2ed86b9292d043e013801105ce040c97b84f50142174c071811f18c2006c304873904062e5a081c103223a040c071823d2715040e00882e7020605740874199812e14fa087c0270022043c1af835d2936040c0cc81d303e215a20e9c10310460044013810f2936074c13583e902c2084c1a092ff27a623aa109c8230d1e080430491ab0c6108062f98c6083a7040c4118199004e0044087835f1d62526c22181d311e646042b941d380220d7411e82852832009c900859102c212440e990cd0681074e34788230c862b4c87a938f0a3906660088027021e526c1ae835f03a5043e081801105ce0574087406f80de0352087c1030332043c008941904e608f49cd827e83d34e6c46a419980225064081810f04de009c678864b033208f434682e7172e0804139868d05ce10ec05d829704e207a2100cb29031a0a748e1818f084907a6056803519661fcc1ee90688333009c008835f00c64802087c10300220b9c087815d85fa2cd4192410f821e009c008835102ba53420c5d1f529ca11e20b2c2c5293105762c8834d02c9043e0088027020608f4a6882e708760d441af859103d6034c21f90f90c4e05842208739149a19d2081c02700220b9c0818e83060608bc114815d03160d7c1ae949b1c3a1a4c0cc82010ae642e4109802d071e043c0f442138332526c07f8097172e1364109839d12ae2554a4c88cf0e2240444b241998876242429d80fe83170574081801105ce0c0c1178e83004e192c0c58313071e2abc045832683170b9c741820103160dec1818229045e507407f90db0136025c06782e121920a6434c94c909c610940cc418b85ce0c0c114822f283a10ec07e80ff806a03fc042415d820600441739117283a009c1af859106360574a4d851b0626062a0aec011222e009c18d908f0b220d7c1738303045208bca0e86270a36433439c8311010a25d404d8675040242c2081c15d01c6040ca68885f0022009c1ae902329360d7ca0e8591222e124428d818b87d213745dc4103804e00440ae835f0402038ca0e823302064d340f990c90316255c04b88cb172e233c321819311c5062e016949b05ce48042c880e9046e171c3b583e911f21b64613415d8022507401380e3043e05740c594d103d70d7c2c8856d0c4d062e0088027040250740f5818a840314dc18d911683174a440c582430dae30cc28c41eb8b220d7488b83a50636145c28d8201062225d20aec0e30022009c0ae8537236e228a0aec0e30022009c08180d1295e25d4a6841438022241c081c88b062a03fe332835f02fd03f6067806f85c252c2013c01106ae009c00882e701fe01bc02d82fd023e230c59a8029020603f4192921506c6187c198406f80220b9c8a2807d004e208c07f94cb01d201bc91b8b2702ba1a4c01380ff10460044a6582e706be01c4192806f246e03a4593815d0e721acc74e941906ba050c1b2415d8d663a7439d90ad0dce18f48e181ee80df))))) (q (q (q (ReplayFast.packedGroup 6 0x15c4049800905ce217c09180e500fa13c41af80fc80e30044026802706be15c43d0835d0f7901460268773004d013604980090022009c173805106ba4534026811b05fa0c949c9835f293601c4594809f045238749cd81ab23e6493c29f802d01ca143c288873f0db631c2038c011001201441ae914d009a0bf41a88027023a046c0498071046201e49a690c9010a4d8446e408592ae190c9b3404d8022009c004809300a201c41ae8087009a00a401886ef06be47cc489909109a610743be811307dd01360438011283a009c004809300a201c41ae82e7009a15ac04f822f045247cc04280c306be526c9d280d501bd030e49a80c3059631c2042c011004e0134004809f0126014411491f3045e15ac043941d00e20d74173864f01860d7c9d280c70e0a021406ac09726a1031e38580e5041605d418984d30839030e49a80c70e16081c0d180c2818f082c0ba80c390aa107204fc02700220024049805100e25342026c0870022507401380090126014403882e71c3a1cec06180c710be05c421880e5054e01342a584f10e7e21843698c70810f0044028835d010e00a41af8793004e0044004809300a201c403e4087804e0144479856b001208c4008941d012601c404380cd01c5021e008800900a2009c11682e7261a0bd4445836480e30d748a682e70ade0d7c45d88f310be048c0728071023a0bf411a8c850056127a038c56f0f42030c063854b0de1014604980090022009c173809f0c9603540878b2901f608a41a880510e7206ac9cd924f23e624b40c7807306260482028c011004e002404f80d5021e0b9c1a880fb04520bf404993b900a201cc27b8ba906c632ac0384051804e043c06a800901f608a404f801105ce2ca417e811d0c964ee4039805106261c141b1812d010e043408d87ec825b1ebc638410f81aa027c325809300120044013941d01f608bc114810f0e7215ac9cd91f3125a014487e8009045208bc00882e7006a1d441898c70821f002407d8229045e0044a0e80d5013e192c04980272772043c24790fd00a1043e013801101aa50749dc800901f608a4117809f0c960b9c01a8751062647cc638410da3ea31c207ec7d925b903eea6880d5813e024c0048011004e0b9c2b793230d3608bc1148d4901aa046c17e8b9927164e4a06ac56f0f4206cc06a93a50062043407240d58a9a006203cc2fd045a08c4173888b09164e4c03c80d4813f0024118809f29a1038e04b81f90f9d027e004822d0462009c00882e7261a024c2b7932306be17dc38587f7013e0bf45cc80d580e203ea04fc0c70f42038a049c01106ae00240138011013e024c1ae8ef71d421a1c48486b10ad60d7c39f813f204a0792049c02710ba009c087811d0022002404f864b00da0b9c59480d50126002442f921509e2052206ac011025a03541a880fc81ab00240968229004e043c08e811b0022027c325806d01aa0142096c011004e002404f810f05ce2ca417e811d0c9601b442f823523f205240158325087e0d747f8410f804e2174013810f0126009c008941d021e03f40048229045e01b404f864b043e0b9c97c80510b96178406a82a7029219940b681410eca0f8c0a190c9025905068f9814082930024124909082870f64686412d830604b447641418306192c10f8241095604b60fc814880a3002400882e7010a0144848821923e62052087c011004e002403694d0818f04c402b8930813f01b4173930d046208b42ea94af06a2031c00c870b0062046c08690f906be4b742b888c880db0b9c2b79323134e1a34344812300da047417e823523f200ac101939280db0d7c2b787a101864e9403183d2801300441ab802700220b9c181810f00da00241ae89471c3a1a4c3f0856b2736035c308949b1965002608780112832009c5df812d004e027c2b580090c9601b4087801105ce0c0ca0c8b29028215540cf81432386063c63883130335050e14a821b2735050600882e70e164ecc27b8158813f0024036810f004e0044a0c8c45177e337409692f9013e345c5a48bc5098632043d9903a813f4be466e8c4502ca11dc53c9499068a4d8c163809e825b009c0089419021e09bc2b7835f06ba22fc06f409f882e30e2036c10f004e00441738303023a046c346806d1dee251c358927301aa19bc385839718ad01b6013810f0126009c00882e70606046c08e810f283209bc06a80090c961a3499181410876021413a81bb11890026087802700220b9c181811d0236334c34b9323028600441738027021e2e44181811d0236334c34b88c7036e0e3c01a800900da057409693230e1613a4a0c8d17178a4f646408b49058e027a036c01105ce009c0878303023a046c6698697118e06dc1c7803502ba5064991814300d900263b685e304ea1aec14d8009052d01b634b815b00d9057677b849680db311409692f908ee29e4a4c87110e3e22143a985af247601b41a282c717421b42036c06d068a2c6a0adc275026d027e04f87b31a1232042d68e9882b3004401382e70606047410c909082874ecc03e410f821e5342068c0cd01a10506008802705ce0c0c08d870b040e13ec848831323861082087c02700220b9c181811d283215bc1af810f02823a840a19239269a082c068870b193e068a0a1c027002205041ae835f0de214e40e64141821e00441af80272646) (ReplayFast.packedGroup 6 0x45cc088808918ea52dc22b834903b6063445382c106ce1f943ce884f032e00e4658867b1d3201c432f40198156022419787210032020c2fe932306f9020e3b987210c8203b406480110c121ce41be830305da38bc0448c0701a605849d2878f026203740d7857523ea45ec0ec848306162b9463a845719623fbc3f287e7103a211c5b68615194632ec2808cb680a3280c50089fb13fa281405789f6803302ac044832f08b2014417b837d00a208cc11687210bea1c2c2fe873b0032022c0768c070112423494a808306b603648448493016a42bc0ad897d000626c205ac4830281020e0288233045a022c07687210c82301c0448083016a495c2dc84830241020e87c808280a303b4390864101120324717837d04860b8c5b78c0701a6058465a8c450f1602340ad8e0d016e12bc4ce805118ea26c40a2c1e1143e0b1c6a28e94816f023424184891336261405b80be81db3a0c1188707007d02ae044832f0e4217cc07682f900ba02ac0808773023d03b6044832f16de1c842ff8641065611646038e2f06fa034c9918cb5028a3a0c847870902921e2c25990b701d90526029808902b612cc0a4416581ea3f420a4ce2f01120524453829b017e0b04130897f13060fcc4c0415b98ea3a94a5b81db1105051639086410656056c1be93230bfe38bc0698cb516de301c04481450f16058423492fb04fa0e2a0b0c0b506c10516029848911e205120aec2c7176d056e39085ff1c5e17cc029864106562dbc603808906fa034c9918cb508da05640a288a70f4a1d0c5de4145828a052405f898682b313fc2df878e828b0224171814518ea3a946b987c7157d05264cd899f134a09a44bd4143a7c604da090c121252a4bac0a0c9b1159a327209fc9951332265c4bd8745134502d606d8597026d01ce2b7944723e202d202dd11700b608b40398314826f1e7c39f4135830e3d840c38e6d1d85000e00183f51cd101ce38285d705de01cc01a412d8d2e1764115860882431534595801882273bc4a2083eb0726153a087cd671ac9043635c87ff1f4e3fd446683e52855038e12280e2820f0b7c5d540ffa23a4e4a07ec52d13cd03ee68d844681cf1cac39389dc81c71c1438482f0818303045d540d58376216413882e0815b167c13640938d1609dc08380ad0126025c32e8e890a8a018c21a867281a31ac44b78ea104ce0d82063c72b1819030e2078580815f13ac3cd401f803e19fa052c2e7126d02861188b90813f445400440938bc20b4a043c56f0f9902162b78b2281030a040bf407d8562020203cc01b01a101de018811b018901ce09a836280e3039c052406d927203d46ec404d8ac23a52016c277026d004e27a8012804f2dec02c810680274d3c38540118e0e175c2ec89328013004c0088027005a15c4004835127710026013802d1dee00240088351009a01b45df811b05ce08a403987510f624d52036c02d004e0134057801106a215c4009808480a326fc33d89bc805b004c0088027009a00b42b58e1d00d900b602680130012004401382e7005a4c5c028807906ba0d44a4d8e9d0d660d7c36582a723e61fcc03881f905fa22d403b832321d2477c02284df090501e602680130022009c036c06d06a2026c9dc8739125901c60668099283a0352036c011004e0024026802d00a20b9c98b8013054e01b408e822500e60914a4b86bf172e0f8427190c9083901b600882e7004e0024026802d06a2014498b801326ca08bc1148035095a13d409a93d323ee437c045804509ce079a028c2e7261a1a5c11892f70ba6182489a929e809b004ca68402d80fa004e008835700220b9c026908f00a208bc1148c650026009c991804d0d1a22ec028821f00120a44008835f06ba037c173856f005200b43d091c3211e0a9c17e806d24021a7433c8797095e25344a986cd10c620e4950894e80db13ec9c9870b0c3e18a46384051804e013445d8009052200441ae835f283209bc06f404d80260024148801106ba0d7c013804d00a2048c03680990fb21aac444406d8ade07fc11a802b01bd0146008802726460024009804d06a2504477b829106ba0d7c2b782e705fe0c0ca1191c301be0c6410a865309ae1e5a026d3230ade0134036885f02461a6c74e932f0b1a13ec9d281ff242901361a88291264615bc17382ff06060474594804d0d363a74359932f0632097c2ef82250bba025c9a681b123860c5c2de81ee809b0d742ed86b901fe1c2c90083d30c2209f2009c009004e4c8c2b7801105ce4c342e986970a0e11a43fb804d0c0217f400990c92662098a009c69725ee0a441ae8012809b009c991868900221a5c894846905ce4c3400485d30fee4bdc17f8303085a013431c8ac3260648e41c6831901410136013801105ce4c8c34b80090ba611a498687f725ee141c148835d0ade098c009c0d3274a068c29e88d8801300441ab8027009a427c03c800900e20bf4013811d02360144026857100220b9c1a891f9242a4e4c1af84f10fb2004c8fa92de802700440288009004e01c408e921505fa0b9c08d91f927260c94288835d06be01e40268ef706a215c49dc864b002609e49b34079801201c417e8027023a046c028804d0ae23bdc049801105ce423c5cc833480e3009c0268571002250740388079015e021676e81b3038a07e203cc07100225074013804d00a2)) (q (ReplayFast.packedGroup 6 0x152058c125165202c406d841c81074d64041409b8c7e191432380e916de026c05ac0b51675049618988d681b7138c06d836082270a7414a8ee7243902d62918b3e8137191c322863f113a4d644308083213e1dda005c019286a0bf417c80150c8e191431f832d0ade02d4005899d023623dc9918b6f023a026c485921d1dc2284c50f8111819e0b1c4f340cf82ca141478a85b11b4d026e991811b034a033c20e8b29213e26ca005c0150c7e0be400c856f016a034c08e8645065a002c06c809b012e06943c7890b00e715d4039810b96362cec5858b45165e2cf41a291ec81374c8c08d80cf083a2ca484f8ae88017005431f82f9003215bc05a811b065a23dc9918b6f023a50d417e86470c8a002c485921d1dc22272005d32301a6046c0d281ed019e495c20e859516521194103909f0136269ca08820b00162e9c5c58bb116e251d409287be81d30b8c05b909f10c2035e594818f083902d62048313208a0182058c0dd1142113a041cb290161018620e85c10952218200cd1c30031015605c89be80733e847398f9b074e3e7200cc0150c7e208c46b823d049650d417e82f90c8e19141968061003210740d48039133a07ec411823d025215e404185e52736230c02a82950171020e0fd81290af202d406b403983f6208c11e824b113a00e42f2939b1186015414a808281af02ec05cc2af136d00e644e8039016b06343d491f0807302ec041401983f6208c11e824b02222ca463085cb0bca0e1c8f8868b08e6118c0ea80bb21f20064339869d0072264a03eca951445018600a863f1046235c913823d049650d417e82f90222191419680d3219e1c2c2f289a7165210740ac818d035202ec00c89b2807326ec4d581c11359006644e8a4f15da2b8c570819515bd0056044832f00324b9c044832f00c20bdc7f4872101120cbc00c863b00c20bdc045803900a2142c05a804501ae120c03e8014816b18ec0458089008a035c241807d09ce1e242b8909d08e2495c27f81b480fb4c8c2b7815904722304149924c80c302d401c805106060bb4717806116960ec439d84750262034c1be406186fa006403086210c4a4354044832f0072014418182ed027a0234717850b0ade0114069829111ee04c41f381af00fa00840ac861900e631a41ff80e90172427c0898992817345944ce845701723102074c25104aa0ecc22b406181120cbc00c863b0072014418187070e12023428580e9008a120c2738061213a11841cd40e981120cbc01c805106060bb40468e2f0a1615bc022848311ee05640d7405181120cbc390805106f9035e31090d7047d030e0ae8b8c8173054c202814d1d650146044832f003202e417b803908b2034c1488051013232d41ac879880a30a4411f80d30c6e0114045808900a2048c42f83b709f6120c30d92150e7e015c27f800302b625f2028c291047e01140459107011208bc84782cb00a2056c9468003130d01463fd80c309c20142061c7fb0b7e08fc24140b981120cbc390837d011a00e40448e2f01720a8c06640b981d200e4176813d0e12022419780190c6e38bc883924301a6042c061945301ae02e40ac815b136502e67178089017215b424481cb101102e604482e3052201141d8869b090607bc1ff873b0c42008439f80b90b76056c4ce80bf18ea1f1c4c840d7919a43543ff40c3852202241978709220e423c06180d702861ce4565414383aa0a5a074c03906050336113873e80730224197872101120cbc00c803905f203a431b837d0446046c8b98089264615bc02880cd099a11c42a280cf91ee48740f684ff24ad026e2b791f1013644a43c781d706b21ef2066d173044615bc028910705221382028cc1d090500e68b9943505fa0064044832f007203340f9802b019e091c883826f05c223e402888a480730224197872106fa0224197801905f20bf401c835906b60a4406f41138a4e2cea074c637008900e601c837c816f037417040398c6e088c411910722e6022402280b70ada47c48608bc305c6090c01c84af112a034c6228f19132638340a28c748073120c01c90d508f102de111882322e60a4427081ee803300640448191248502be27d80e481072bbc5758adf15c610ac57040718dba058a028c0510a4e2baa00cc113016e00640748ef7011a0ec403881431eb6040c9b4873e80e3006405b80e901120cbc77b83b1011a044c45d856f26463bdc03882ed05d20be43908ef50106120a038c0710dbe02ba074c08d01d20df20a1cc07090503a60898089065e02dc00c8089029203a41d8872102861b7c24141438292120c081814282933bc41f68f5b11b5050e856873e828319a42f24121856a3abc14a41138032011206cc70f168102de00c864d016b0224390832e815f126c03840ab80ba0be43b9876a81070fac0898021126101c60b584828073448c24494788033022419787210c8202ac00c82fd00721dcc08d811d002206dc304873906fa1e3c2ca84e122e6301c2418b9480730df4055801905fa032417c8089065e1c8432080d30072208c867870b0be242b40a14051825201ec0a594611132518a01cc089065e301c00c91730156120c06987210c820be441190cf0e16172c2f88b95047a11a406982fd01920be404481e90b06098401c90270ff6150c4534039a2e6120c2d480c90b8e15d402882c90192) (q (ReplayFast.packedGroup 6 0x26744f182c70cf600244888a010d3e1c8c3678865108e185419489c482af14b4008412d893a463a020c0a7031500ee06993a4805700ec020401f8056007a06bc1cf01ad04ae15f8266817b13cc05e41218e920602088c3d10089013625e804c81831cf40eb8fbd0dd102fe263829881431a6442c901905390126394834920c9010602080491af5024e4d7889101260b0437e89e4813f02fc05b8988811f173411d86170a0a0c2203dc40b1d9e17a203bc05b0e421cfc92b85c30db212fa02dc5bd0d59005e90b80088023027c02d894b175600446838693001204ac68180171a022eac060821f0241005e5d582310022341c004864117561a4c5fc9445273e524c0048bab0c8231dc0508a17156e07ec0ed8f9480232fe463b80091756252c03d8d010462050c00b8345069230d455b82e91c5e32fc84f808f00ee004400c812d262200d200bc00917561a5c59f82c70462511468183690eba1f9c61a8847002e1854682407b80a231dc59f82c70d021c3ca448c350d8a01ec1ac82e081f7044439f407b9756014463b8b3f058e1a043879489186a179c004894b00f62244682872707f62adc42c808f05d203041818cc71a0608940b181a119f203ec2149043206a18fc901407b98ee2cfc1638009043e055c0b4863f02ca2eac117822919522cfc4a582f7002a285c26a807b123a34120b4c7210011059650b8b3f001240bc31f8ca901162fb20aec68108061014455415780b6027c090cc7717f22cfc748939f1a062eac118822f1a02048409d8d07058e0546923901a827744140044121967e340450b8ca9217601ec6f8813b0c99031e8828088818331dc0288b3f024230d43958345018e341c06087d128da027c5fc40c78c1a031c00441218242027c5fc80090bce32bc2c28d05167e31dc30680c71a0e052634f82c70fe904862f3860d156e38bc63b894b00120d641ad813d066e093489c8bf9142e1e940fd8823273e076c2f28f030f0a03460a68dc0818f31dc349833717f24e7c0638349068a2adc61a80f124e638741748e2f21ba32bc6638cf90356341421481210a8a4baca4d8019201d031e63b833717f21c3c2f38143142e031c2c28685220a04f46638015213e0342063c69300a205240638c3482930144717813d1a0a1c9c91690a303b60b0466b8ab6827b38bc0498caf194d04ee59f8b971952441c68191150b9a2fe411d871904b61ee43db8839108617b41fa94d2824f36dc7b182551ec9036ea4f91bf01b5025604a8485089a42ca08bc75b2262045a083c49d081a438207fc1270e75038e008836e819b285c0ef898681831c3c3408876815b1a347fa94910d723f5c3ed857c80b74a0c004405180121c941968009027a2e2c02d8b7102922ecc5748735020e0544060813b16fe1f8c3f287dd05562ec4163875d175e02b440f81570ab2339c3f4875310720fcc130873127721dcc5d692a10d9e087c34e80a9019a04741128051086e414a02dc13d02a2041c2ac93b9066e4c3c1738329023a046c07180ff00b613c490a40e386520b9c3a381bd0ee2038a08ac2cd022a166c09b413d82a20524083909f0ab21cc439a88b31546482c457887b101e173c0ae82c702ca25148d8813c82cb22cc551815d058e156408388af101e482c43d85cf0e621cd418383c5277246c42f5821f0fc61f9c3f488470ea61854367886b0d3a02b4054873f023a08942d08163019a07541b08a4b0c6615f4864800b2422181a0b1c17705d251f462e415da76a31da096c12d250e191497d415b839207e20a8c10725f2427c95b41498ab238740838ef70181041e95a92910992041a09cc10f0af1014625b92630f2100b62e0856f0b8e4454390872500a200b428a851b09ea1f2a07ac00901d303a4390402d81ea2b4c392803109e6145c0e3874b0271009e01383fd07f23732013cfb5080a372200bc6970baa3c2c13b80c9005a005c0134145865200520a1c725001104f612785ea82271ce4a42410f959207745f38c8c821b26444ef91dd13e502a600487211c5e0024182830305da460c089813d0e0e1c24196863f0c7618dc00a8045014a1fbc29b85171ef22b4c31293a50b4a07542be81f9011a13940868fad0162285c08793d701520ffc09fc09b1325043e2bf8c4513a604fc09485b509022a5c2bc85b31856043c2e7825707b104fe4e989a1132e04fc0af897a827b0cb492186b482270bb4384800902262f4c00a41138c7e0f6c31741118a1a438202bc0571a9208d207ac621209903a6320804481b7121422690e681af0cfc7bb40cf8c22084204dc09b135d02de06780b701ae094407a85051b49035e6ec85051b4502de49c825704aa3c4a05ac15308f6053475440b19d4a02c40a381511b4102c675286a91b0d00668e1801881370b1c4df4083807201565d982c7171500e601c8f2b1e5e39641d38f288073052c01c401985f2002c9de943505fa005432386450c7e0cb45b7835906b6049400c80b5016e03c404180b101360152058c2fd0226067c0d580b128e502de0928019016e26740fd81290af2044403e40b7824a00640fd809a816b04941ad835905c602dc06b80930992132a00cc37f039a1074594856d003102c6145873a8137227405a4019847a208c5948c6123e21792005d1c3003250d417e82f9002a0cb40058645013618fc32380b1213e) (ReplayFast.packedGroup 6 0x4a2006c009002e4b443908409014a34dc013863f001a004a00fccb91941003600487251a6e029488a835b0322007ca0f817d041e003200fd183014605bc091401380121c9439080170812029496881a100a2087c1968d37004e07ec053839d222a18fc5b78003196a007c09180132182172c239803f183601140488b46808b07ec619808d008a29540388a5c8123043c05f809101562a7a05fcbdb18a6318c54640ab812229fc3ac8ad6812324a475b815f19f902360fd8045152e01c453e8a9b15a22a2c044c2c70eb901c64948eb719f6057c61b404580a2436201fc1fb133a275c4e9896d007e17b441b87d121b22744a368a46807f28f44c58c63139d007e00487250e42005c20480a525a20684028821f065a34dc01381fb222a24f4053839d0c7e000c8c180b1253a26742c4896d008a1cec231803f12a2007c006403f93a6087c2bd809b19d200fc03d404593a619e4345869900f6026c01fc10d21b226e2013c3030342427484f857101e211d40918130802f002488a87250e42000c00a8017008a193401380710006005c0048721008a19343b984e7007e022488a8725002a009c19683c5011a03242418311018204dc38382f901ae322a022c009222a1c9400a808d0e42000c31b87ef008a02ac05482f71fd20242055c0090e4218dc02291150e4a00543f7808d00060be405f809181161394241408ba62e1fbc31080fa807f00243928017065a1c84001864d0ee6139c0ad803e80e31c0405580a50605014e0048725065a44540d38360807f002488a8725002a000c390864d004e2dbc046802d05f202ac02980c109062c92016c0090e4a02c418182ed2305009e00487250e420bf417b85f50a160d2a00bc009222a1c9400a832d0e42000c0fd802d002e2dbc326802700e2014c04882f7011617d4060803e81230024392832d000607ec00b8027005a01c4390864d222a2dbc02980ed05c60044046812902ae07745524053801244543928015065a000c17e91ab22e61fc4029889c80e3000c00487210c9a445439280150e0200243928721014e17cc100803f8162004c8c1402780e2022400180090e42005c326911516de00b4392832d03f600fc05387010bfe009c3d68128807f000c0048721002e193488a8b6f005a1c9419681fb002a024418880c107d21c1c17b8021007e42ec17181288123022404880ed05c6026c7cd83f51f39024617e917302521eb404840c186225492038c0090e4a0cb40664053807e0b8a00bc02d00121c9419681fb222a005439080030c6e1fbc0228053142e01c40549173017e033450f84c109ca005a038c1fb05ee022c7f480cd143e087c26080170f5a03f41638a1902ba370a00bc0171b99014e00487210c6e0302016c99d02ae2c9200bc4031f5d000e004814302d20ca43238015005a000c4ce8017018100b6323859124021b640164003801205a406380710006191c00b804502ae0332001c0090286031c03881fb01b6000c19481690c762dbc07480cb0251000e0048143065205a432380152936005c022863b00e203a40638f4522e642ec0298e2f00422f6409083e90005036e00481690c8e005c022815701c5032e00b800902d2191c02281430652031c37280cb011a009c17480da81c701c44c340c182ae011203cc07912fa26bc0ef89b680f323445c78a6880e303a400480c700e203040718641246e4d3403c40c18182002407a872081ff0f149d240f58e723bdc00481430652031c32386df0da60054046879710561cfc06d8fc502b603fa060c07100124c8c0b48647008a055c4d940719dee03a40a180090d26238407180c105f2335c03891c302d2191c06d882a8183002407486931c3a050c1948ef70182031c71783030eea328419e8297040a1c82074c00902860ca407a8ef702760054a4d932909be00240a1813b05ee036c0458103090603a203dc07b1469040e0a182f70206002207ac143001203d417b8103871e441490b83b681eb040c07a8111251a11bc8784111820603d48fa916f012e04ec0a182f700120ca400a80db0906011408883ba8207002406391c881eb002407a91050012050c19480a305ee005406d93ef196a0d6ca0f817c81eb050c17b8009065203d41ac835b032204ec00a80db02061a8426781691dea34dc2b9410382860bdc0048329032204ec00a80db0116120c088872081eb002488280f4819b03344f340f582860bdc17e80090652031c04580db01ea120c0c487210206485c77a8ca10256048c8c180b1130d036e004814306520054a4d8313220e0fa2065c6db05623282060c69324aa0b5435b86eb0dd216e43239368817f0be411140778e4a1644900832900ee00b2056c67b029101ee4f589cd019628ec51b88bd146616744db807b029228e203dc23b0c1a2dbc0a185d10d2602b434e807b0a820824422884b05821b6c36e884f0f76097480a80db0cb502b670e86930e7e075c0568ca11f7a030415b86eb0c8e02fa056ce1d06b21cfc0eb80ad0fe60052056c7390c8e134c98282a08113002404480e9196102260048089136202b44e28165008902b60b18a03015a27540228231027902b64f1899d058e058c50183450eba02b4500416393620224022816301ea32c44ce89e3058e19ec004863714021a7c3678865108e18544e2816584620cda0b1c0f51962)))) (q (q (ReplayFast.packedGroup 6 0x249688725065a4454014901b106e20e43e88863096a1e9c082806513860b0434e89f128da275c717879502e64a32014c9cf13da0b1c83e87a70f7621b200ec00900061ddc39040139bfe3fb41298fce800f38bc0048725065a44540da81ad000e0c0c2b581d11eed002e0068009002e4b44392800b2356460c176918b00124b44390863f222a50c4392918305da0dec34581330062007401480a323560cb46b680c524ae144c8f9841d08be19ac03186a480170024392832d0006004c8fa8049001647cc416400b802647cc0048725065a00e44ce80030136005c968857b0e42004c0208589222a002c208809d006a38bc01f810d147100fe05c8720807300240018725065a004c02487210016005c208800d23ea10640fd91f3105a00e4022803e809347d417190c123e6044a022c0090e4a004c8fa832d00060b048f9882d00a900fe5a382af15dd00d6027823d12760062009c0090e4a0cb400581fb0026267405882f905fa295439080170c7e4b4488a8019004e00d444d8aef00121c941968003168e1c8488a801905f20bf41608035055d00f60688f02806b02843e2810106f609dc13886691941004e0048725065a002c0fd800d002e000c01a80130162014450f80090e4a0cb4001809b21824b442c482c10e4218fc88a82c713da27bc4c189c30e3208ec01e87d3108a1854a69946d077a275c20e846f0f2a27c201ec6811072085c80d882513ad004e01a82c100121c94196800b03f6445439080170c7e2dbc968800305fa0be4009889d02520b1c04d89ef115a270c4f58699218202843e2829d047616d42d6801906f61ea466f9012806b0024392832d001607ec88a8721002e18fc5b78003007a00fc02282fd0e76009c00980350f520a74157404580121c94196800b03f6000c0588a1f0012005c0288725065a002c0fd80b1007e4b4402284c9019a162450c898713ce28543408048808b00241578720807f0024392832d001607ec01f80b1142d00fe0048725065a002c0fd91150e42005c31f8b6f05fa009c44e8a16807b0024392832d001607ec88a8721002e18fc5b792d128221a2c01e807b01620bf444e403d8d321a2c0048725065a504433c800b03f6003488a8721002e18fc5b792d1000600fc17e82f710be0394058803d00a2162413290f3021a039c74a8875095e1d4c20e86cf024a1434556403f83f601e4094403d81321a640048725065a002c0fd800d0e42005c31f92d1000602c40288589007e0d6c1ac8e2f010219ac42f8115007900fe34c80090e4a0cb4132868b0cf21c8431f8003021a32d40738e950442140c257803d91ae1072005c00d00121c8400b863f25a21c9419691150006427484f857101e2217400592e9007e1d9c8fa80b1133a026c01e807a807f0024392832d02b500f60048725065a504484f91150e4218fc5b792d10ece11c420e803505ee048c07f8124806b04a42da8fd51fe6094c702400b8012427c392832d10ba03c489485712772000c84e9411001a112c88a8721002e18fc5b792d107e20bf417c811b023a002c05e80ff0a6e430c01a90b9026e07f410e92630082169494e8107008a11e414f81a5007a2d1c44e89be807b00f401f899d055e01ea01fd4631b3e03bc01f8155029636aa01fc1b902aa052c6d88da51b5e16d40348094807b04a44ce803f009636847818f011e1e3c3424282af0079012e0a68dcd1b8611446e58db501e6012c1c08485092900fe6e3814d1e11003600491150e42005c31f8b6f0e4a0cb4204800d05fa0be48d5805d007e00641bc941f253a047c84f857101e221749dc9129043a07da01fc0090e4a003417c801725a22ca2006c0090e42029c88a8725065a0034a18803f02b602c2022d09f10ba014a01fc03f001244540069431002e1c8420984090c7e2dbc9688725065a26740228071146628f451289cf13da08ec0568a3f10ba282c25e8f210a0a401a038c045133a00fc006839d00121c8400b863f0e4a0cb488a8003011a136c03e88411072288c4e589e90f76218c16380ad0f4e01c45148a09043e03544da408d8d021c3c4ce80090e42005c31f8725065a28d44f782c7011a2f7c50688ab0ac2087ca448e2f13ad02360048721002e18fc392832d213a427c078868b12d601443a78a4480fb01144ce803f073a0024392832d222a136c41c886300fa270c4e684b5138e427c4d5407d808a0e7426d883710861f4438b808f133901164ce803f001a0024390839d222a005c31f92d1000628ac4e88a41148e1c6c4df909f095617a441b87d11086023a01fc009222a0034a188721002e1024053863f16de4b44392832d000607ec058899d008a023401f8a2b13a201f4523408d947a28944e7807d84763c0c2828f8e807f00fc10f80090e42029c88a800d28621c9419681fb0162267400b839d0c7e1a042f788410f76286c4e4887113cd01c651389cb10e227a2022c0090e4a00fc10f8721014e44540069431065a07ec0588017073a4b440018139152e01f434085ef106e20e43e8884310c61a044ce80090e42005c31f8725065a445450b85b50da20b1c4f789c30e32023a01fc0090e42029c88a800d28621c9419681fb0162267400b84090c7e2dbc01f8129016e01f201fc0090e4a0cb4013c00303a9003600b80090e421024052800d0605004e0fd8b470272) (ReplayFast.packedGroup 6 0x15b40a1800105fa002439083290006164425885c729ca04b405885150212460a006c1430012002c194800d09624662006c0010012002c0a187210e7617f417b82fd065a0ca406981452862033c31f8005000e539426880b10392016c0f98359010d001e8f98060800b017c1c782a7211e08d2000c1430012002c390801905f20ba419480a905da00ec38491831ef20514000841923ea005c1968027003e4b4438380d32192008400385c90b8e1ce42ba9429057200740a1800900161c8400091f500320be417482ed0076001c38491831ef20cb4013801f028a104405384190006020c00240078012050c19683290016072435681f30b7606ca002c00902860ca4005872100320bb48c187091ef205140008411065a009c8fa801f000604fc03582e913ae432401b802100360be4054803b0832005c05380d30b8e001c2cb85952852274c06f8025053e04d47628e69001e121c0218e59252e3bf2000c0090286002c39080190e120ca417691831ef2051417482f9001a0cb4000805b081a00b44ce8005016e284a002c009028606a439040018012050c196800303aa050c004800b0e420064384832905da460c7bc814507e20ba401d82f901520bac006832d0b52000c38e8001000a0044847856d211a269c23a816113c20a7c0c2801315d10046004814300161c8400c870905da460c7bc814505f200340148409005602dc5098023016a00440a38046805700240a1800b0e420064384832905da460c7bc814525a200a4000805905f20ba419680d3133a036405886ad00e612ca014c1430012002c390801905d60bb419482f901521c248c18f79028a0004002809725a20fc4174803b001a0cb406985a90e3a107446b802107ae02cc0c2856f010a4bf43c7829f288e15d4009801d81b2042a009c023003a004c00881190a6a20643c1401d8052007401980691c0609446ee8dd71b4603cc01540339bda37ac6d28de701e6019c015c1bf012900a612b825501d6049c07c8fc28047008c55e825704aa3b52012c98312fe2644044898c803b049c6dd82511b710016a208005083900060a1800900161c8400c870906520bb48c18f79028a0ba401d82f90152034c00b800128824acc8ff841c802f050c004800b065a0ca4001856d0912269c0d9878b02c10006004800b02861c8400c82eb05d21c2417691831ef2007c87c814507e200ec17c800d065a16a4001871d003a102401286550002005c57440258012002c0a1872100320ba4384832905da460c7bc801f028a4b4401d82f901520034196800302c21a6c92a9323215600b404f8ae8803f0ba4175829501764e6a00ec1430012002c39080190e120bb48c18f79028a0fc417c800d065a000c00e8b9b159a010c0a78025027e03dc01583c900fe045c009401d933a2b3457340198012050c194800b01a6000c00c93290b22480492a83032356208c91390cd0a36080c229862106222b4c85887390d86103433a86190b8d00660a1800906520064181401780da02dc2468385079a030c3fc88170a66004605a9284801b00240a1832900162dbc151911924020052005c01100124454001801d180200740018a1f003a002439080170c7e000c68780030012007400b92d11a16000c00e8b4704760024392832d003e002c006401f83c631fa005c003003a1c3c0058009222a1c8400b863f16de1c94196805118fe333c34280391876007c01a841923ea3e4c22a8e70803f0d6c0048725065a07e2006c003003a003400491150e42005c31f8b6f0e4a0cb463f81e302b63e3200ec01f00121c94196801d133a078c58d401d803e00a40048725065a007458d40298012005c9688b40803b00a425e800b003a007c02880030012005c968812f133a1c8431f8725222a1c3c5a185cd00722c2c174803d09da0d2452c803f167a00cc5a2920b027a35b417e91f301460674058403f80121c9419691150e420f1400c8966807b0d6417488dd00120cb400187290e4e2cf45a2813d1ada08bc03a817900dd00e63958345245900a60058b2f003f007400580090e42005c31f92d1222a007c014803903c6282c3878051058e000c2558a0d138e282c0569489141e275c09e821f02a100e600f800b140e007c0058009222a2fc400f800b00121c8400b863f007208ec6654039801a002488a8721002e18fc5b78725065a00e420c91f50822056c7c98e711f1e0e9c7c640398012445439080170c7e2dbc392832d02b600d601e8dc12356054c763402980121c94196801f001631b200fc02900121c8401a8039003a002c88a80170c7e2dbc9688725065a2f8463c85cd057a1a7434f873f18fa15d40eb868d03f200fc0ee8a9302e649cc1b080dd003d00fe25e85610b6e12f4417883110721d4c80d87a7043e0944160812908323e4a01cc0090e42005c31f8725065a31ea01ac4bd0ac20b1c25a81e302cd00a600e800b00121c8400b863f25a200a410f8a1b00121c941969115006a21943ea8039139e27b4056946d147e04f44eb403980124454392832d0d061c3c4f382c70072275c3958345009900e609e8a1d015a272201ac4bd0d0612d43d3810500ca0b0434e89f123de1cfc049827122b900a625e868300121c8431f92d10e4a0cb488a8a1b005200d480d82fd106e20e43e88863096a01944e189f128da024c4eb4035897a)) (q (ReplayFast.packedGroup 3 0x4c0078001043e0cb419480d31436005476c89ed145a273c47d83490e5241f43dc858910ad00560078001043e00240a1832d065221043dd82590476270c1a491b080230034004800b02861c8419683290006005403b864d03220042006c00d0286000417b800900161c841949119002a022c0704013800a261a008c14300020bdc004872106524b442fa834b0029003e002899c801b050c00082f70012002c390832d065250c48c18109240200bc018870b0c3612442fa8140800b050c00082f705fa002400587210652034c00687390ade003c0a29431019e4b4431f8005024a47cc058841d039207d2007c00b001a) (q (ReplayFast.packedGroup 2 0x2ba001c0090286002c00892d1001a000417b82fd065a0ca40698003265215bc28581a1019e001c02b81590471000e004814300160044968800d001e000410f832d01a6000c00980050956005450d801713ce3b6441d870f06920b1c487401793da0b1c520401580060034002800b0012050c00892d10956) (ReplayFast.packedGroup 0 0x2400580d30286000417b800d00224b44001908f20a2269c091885f0b22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35145 : (runProg 6 (evenMask 217) (s35145,get4 s35145 0) p35145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h42 h44 h52 h64 h72 h76 h84 h90 h94 h95 h106 h108 h123 h127 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7606,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z4844 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R (R Z5470 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2605,Z6832,Z2605,Z2605⟩⟩,⟨⟨Z164,Z3860,Z164,Z164⟩,⟨Z1073,Z4967,Z1073,Z1073⟩,⟨Z1976,(R (R Z5615 u42 42) u106 106),Z1976,Z1976⟩,⟨(R u62 Z2783 62),(R Z6969 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4240 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5097 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 Z2194 44),(R (R Z5768 u42 42) u106 106),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z2947 57),Z7188,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,(R Z4737 u76 76),Z650,Z650⟩,⟨(R u1 Z1666 1),(R Z5230 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,(R Z6729 u52 52),Z2423,Z2423⟩,⟨Z3415,Z7398,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,Z7673,(R u65 Z23 65)⟩,⟨Z880,(R (R (R Z4866 u42 42) u76 76) u106 106),Z880,Z880⟩,⟨(R Z1868 u108 108),Z5515,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2645,Z6862,Z2645,Z2645⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3978 u76 76) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1132 7),Z4989,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z5655,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2828,Z7026,Z2828,Z2828⟩⟩,⟨⟨Z493,Z4400,Z493,Z493⟩,⟨(R u95 Z1379 95),(R Z5125 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u44 Z2248 44),Z5821,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z7222,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z685,(R (R Z4760 u76 76) u84 84),Z685,Z685⟩,⟨Z1718,(R Z5263 u22 22),Z1718,Z1718⟩,⟨(R u127 Z2443 127),Z6749,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3470,Z7439,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,Z7720,(R u1 Z40 1)⟩,⟨Z942,(R Z4891 u76 76),Z942,Z942⟩,⟨Z1919,Z5559,Z1919,Z1919⟩,⟨Z2703,Z6887,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z309 7),(R Z4034 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R (R Z5019 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2047,Z5699,Z2047,Z2047⟩,⟨(R u127 Z2869 127),Z7062,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z545,Z4532,Z545,Z545⟩,⟨(R u95 Z1487 95),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2318,Z5869,Z2318,Z2318⟩,⟨Z3317,(R Z7270 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4782 u22 22) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,(R Z5296 u22 22),Z1771,Z1771⟩,⟨(R (R Z2501 u108 108) u128 128),Z6780,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3521,(R Z7481 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3826,Z7797,Z87⟩,⟨Z1023,(R Z4918 u84 84),Z1023,Z1023⟩,⟨Z1953,Z5589,Z1953,Z1953⟩,⟨Z2748,Z6912,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z335 7),(R Z4162 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R Z5059 u22 22) u84 84),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R Z2079 u72 72),Z5741,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨Z2917,Z7112,Z2917,Z2917⟩⟩,⟨⟨Z611,Z4614,Z611,Z611⟩,⟨(R u95 Z1600 95),(R Z5184 u84 84),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u62 Z2362 62),Z6427,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,Z7302,Z3357,Z3357⟩⟩,⟨⟨Z775,(R Z4824 u76 76),Z775,Z775⟩,⟨Z1799,(R (R Z5433 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u121 Z2550 121),(R Z6804 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z7552,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R Z7616 u52 52),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z4850 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1847,Z5479,Z1847,Z1847⟩,⟨(R Z2611 u122 122),Z6838,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3866,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1109,Z4972,Z1109,Z1109⟩,⟨(R u7 Z1986 7),Z5632,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2803 126),(R Z6990 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4316,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5104 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2207,(R (R Z5772 u42 42) u106 106),Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z7194,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,(R Z4742 u76 76),Z654,Z654⟩,⟨(R u65 Z1689 65),(R Z5235 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,Z6734,Z2428,Z2428⟩,⟨Z3425,(R Z7409 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R Z7680 u52 52),(R u65 Z28 65)⟩,⟨(R u90 Z895 90),(R Z4872 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1879,(R (R Z5532 u42 42) u106 106),Z1879,Z1879⟩,⟨Z2655,(R Z6867 u52 52),Z2655,Z2655⟩⟩,⟨⟨Z290,(R Z3994 u76 76),Z290,Z290⟩,⟨(R u7 Z1145 7),(R (R Z5002 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R (R Z5665 u42 42) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2849 u63 63),Z7040,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z514,Z4422,Z514,Z514⟩,⟨(R u90 Z1424 90),(R Z5131 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2252 44),Z5833,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7240,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z693,(R (R Z4766 u76 76) u84 84),Z693,Z693⟩,⟨Z1735,(R (R (R Z5269 u22 22) u42 42) u106 106),Z1735,Z1735⟩,⟨Z2454,(R Z6754 u28 28),Z2454,Z2454⟩,⟨Z3491,(R (R Z7451 u28 28) u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R Z7743 u28 28),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4896 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,Z5564,Z1923,Z1923⟩,⟨Z2713,(R Z6891 u28 28),Z2713,Z2713⟩⟩,⟨⟨(R u7 Z316 7),Z4074,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1202,Z5036,Z1202,Z1202⟩,⟨Z2055,(R (R Z5711 u42 42) u106 106),Z2055,Z2055⟩,⟨Z2888,Z7071,Z2888,Z2888⟩⟩,⟨⟨Z551,(R (R Z4562 u42 42) u106 106),Z551,Z551⟩,⟨(R u62 Z1516 62),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2332,Z6007,Z2332,Z2332⟩,⟨Z3322,Z7278,Z3322,Z3322⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z4803 u42 42) u76 76) u106 106),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1779,(R Z5304 u22 22),Z1779,Z1779⟩,⟨(R (R Z2506 u108 108) u128 128),Z6786,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3545,Z7496,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,Z7802,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u22 22),(R Z4924 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1961,Z5595,Z1961,Z1961⟩,⟨Z2758,Z6925,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R Z4174 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R (R Z5063 u22 22) u42 42) u84 84) u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2083,Z5748,Z2083,Z2083⟩,⟨(R Z2926 u128 128),Z7145,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5208 u22 22),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6527 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,Z7326,Z3375,Z3375⟩⟩,⟨⟨Z783,(R Z4829 u76 76),Z783,Z783⟩,⟨Z1814,(R (R Z5444 u42 42) u106 106),Z1814,Z1814⟩,⟨(R Z2581 u52 52),Z6811,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3617,Z7572,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,Z7622,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4856 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1854,Z5497,Z1854,Z1854⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z4979,Z1118,Z1118⟩,⟨(R u7 Z1993 7),Z5640,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),Z7009,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,Z4342,Z440,Z440⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5110 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2230,(R (R Z5781 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u57 Z3020 57),(R Z7200 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z661,(R Z4748 u76 76),Z661,Z661⟩,⟨(R u65 Z1698 65),(R Z5242 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2433 127),Z6740,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3441,Z7417,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨(R u90 Z908 90),(R Z4881 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,(R (R Z5542 u42 42) u106 106),Z1897,Z1897⟩,⟨(R Z2664 u123 123),Z6873,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4006 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5010,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2031,(R (R Z5669 u42 42) u106 106),Z2031,Z2031⟩,⟨(R u127 Z2853 127),Z7047,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z519,(R (R Z4474 u42 42) u106 106),Z519,Z519⟩,⟨Z1447,(R Z5141 u84 84),Z1447,Z1447⟩,⟨(R u44 Z2262 44),Z5850,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u62 Z3191 62),(R Z7246 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4772 u22 22) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1759 u106 106),(R (R (R Z5273 u22 22) u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u44 Z2465 44),Z6759,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3503,(R Z7466 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R Z7751 u28 28),(R u65 Z64 65)⟩,⟨Z971,(R Z4906 u84 84),Z971,Z971⟩,⟨Z1931,Z5575,Z1931,Z1931⟩,⟨(R Z2717 u84 84),Z6896,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4122 u22 22) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1207,Z5042,Z1207,Z1207⟩,⟨Z2061,(R (R Z5715 u42 42) u106 106),Z2061,Z2061⟩,⟨(R (R Z2904 u52 52) u64 64),Z7077,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4578 u42 42) u106 106),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5168 u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R Z2344 u125 125),Z6179,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3328,(R Z7285 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z746 71),(R Z4810 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R Z5310 u22 22),Z1789,Z1789⟩,⟨(R u57 Z2518 57),Z6793,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z7515,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R Z7821 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z4933 u22 22),Z1053,Z1053⟩,⟨Z1966,Z5605,Z1966,Z1966⟩,⟨(R Z2767 u125 125),Z6933,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4184 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R Z5067 u22 22) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),(R (R Z5756 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2938 57),Z7152,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z629,Z4698,Z629,Z629⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5212 u22 22) u42 42) u106 106),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6713,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,(R Z7356 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z800,(R Z4834 u76 76),Z800,Z800⟩,⟨Z1818,(R (R Z5454 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2587,(R Z6816 u52 52),Z2587,Z2587⟩,⟨Z3635,Z7582,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,Z7637,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4862 u42 42) u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1863,Z5506,Z1863,Z1863⟩,⟨(R Z2638 u52 52),Z6857,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z4984,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1998,Z5648,Z1998,Z1998⟩,⟨(R u126 Z2818 126),(R Z7020 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4360,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u95 Z1372 95),(R Z5115 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5805,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R u57 Z3033 57),Z7209,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,(R (R Z4755 u76 76) u84 84),Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z5255 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2438,Z6745,Z2438,Z2438⟩,⟨Z3449,Z7428,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,Z7712,(R u1 Z36 1)⟩,⟨Z922,(R Z4886 u76 76),Z922,Z922⟩,⟨Z1903,(R (R Z5547 u42 42) u106 106),Z1903,Z1903⟩,⟨Z2695,(R Z6881 u52 52),Z2695,Z2695⟩⟩,⟨⟨Z298,(R Z4018 u76 76),Z298,Z298⟩,⟨(R u71 Z1171 71),(R (R Z5015 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z5676,Z2041,Z2041⟩,⟨(R u127 Z2862 127),Z7054,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4486,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1469 u31 31),(R Z5146 u84 84),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2308,Z5858,Z2308,Z2308⟩,⟨(R u126 Z3207 126),(R (R Z7255 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4778 u22 22) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u106 106),(R Z5285 u22 22),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2482,Z6766,Z2482,Z2482⟩,⟨Z3509,Z7474,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R (R Z7757 u28 28) u52 52),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4911 u42 42) u84 84) u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1948,Z5582,Z1948,Z1948⟩,⟨Z2735,Z6906,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4146 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z5049,Z1223,Z1223⟩,⟨Z2068,Z5736,Z2068,Z2068⟩,⟨Z2910,Z7089,Z2910,Z2910⟩⟩,⟨⟨Z602,Z4594,Z602,Z602⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5176 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2348,Z6307,Z2348,Z2348⟩,⟨Z3351,Z7296,Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z4818 u76 76),Z758,Z758⟩,⟨Z1793,Z5426,Z1793,Z1793⟩,⟨(R u121 Z2542 121),Z6799,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7525 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z160,Z3841,(R Z7835 u52 52),Z160⟩,⟨Z1062,Z4953,Z1062,Z1062⟩,⟨Z1972,(R (R Z5611 u42 42) u106 106),Z1972,Z1972⟩,⟨Z2772,Z6940,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z392 1),(R Z4208 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1317 90),(R Z5088 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2128 121),(R (R Z5761 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2942 57),Z7162,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z644,Z4724,Z644,Z644⟩,⟨Z1649,(R Z5222 u22 22),Z1649,Z1649⟩,⟨Z2403,Z6720,Z2403,Z2403⟩,⟨Z3388,Z7385,Z3388,Z3388⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R (R Z4839 u42 42) u76 76) u106 106),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R u44 Z1823 44),(R (R Z5466 u42 42) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2596,Z6823,Z2596,Z2596⟩,⟨Z3647,(R Z7591 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7607,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4845 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1833 44),(R (R Z5471 u42 42) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2607 u122 122),Z6833,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z1074,(R (R Z4969 u42 42) u106 106),Z1074,Z1074⟩,⟨Z1977,Z5623,Z1977,Z1977⟩,⟨(R u62 Z2786 62),Z6976,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4242 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5099 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 Z2196 44),(R (R Z5769 u42 42) u106 106),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z2948 57),Z7189,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,(R Z4738 u76 76),Z651,Z651⟩,⟨(R u1 Z1668 1),(R Z5231 u22 22),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2425 u63 63),Z6731,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3420,Z7400,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,Z7675,(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4869 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1869 u108 108),Z5518,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2646,Z6863,Z2646,Z2646⟩⟩,⟨⟨Z269,(R (R Z3982 u22 22) u76 76),Z269,Z269⟩,⟨(R u7 Z1135 7),Z4991,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z5658,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2831,(R Z7029 u52 52),Z2831,Z2831⟩⟩,⟨⟨Z499,Z4408,Z499,Z499⟩,⟨(R u95 Z1384 95),(R Z5127 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u44 Z2249 44),Z5826,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7224,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z687,(R (R Z4761 u76 76) u84 84),Z687,Z687⟩,⟨Z1724,(R Z5265 u22 22),Z1724,Z1724⟩,⟨(R u127 Z2444 127),Z6750,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3471,(R Z7442 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R Z7721 u52 52),(R u1 Z41 1)⟩,⟨Z943,(R Z4892 u76 76),Z943,Z943⟩,⟨Z1920,Z5561,Z1920,Z1920⟩,⟨Z2704,Z6888,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z312 7),(R Z4038 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1187,Z5025,Z1187,Z1187⟩,⟨Z2052,Z5702,Z2052,Z2052⟩,⟨Z2874,Z7063,Z2874,Z2874⟩⟩,⟨⟨Z547,Z4540,Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5152 u42 42) u84 84) u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2319,Z5963,Z2319,Z2319⟩,⟨Z3318,Z7272,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),(R Z4800 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R Z5299 u22 22),Z1773,Z1773⟩,⟨(R (R Z2503 u108 108) u128 128),Z6782,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3522,Z7493,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z7798,Z88⟩,⟨Z1038,(R Z4919 u84 84),Z1038,Z1038⟩,⟨Z1955,Z5591,Z1955,Z1955⟩,⟨Z2749,Z6918,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z336 7),(R Z4164 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5060 u22 22) u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2080 u72 72),Z5744,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨Z2920,Z7122,Z2920,Z2920⟩⟩,⟨⟨Z615,Z4654,Z615,Z615⟩,⟨Z1606,(R Z5185 u84 84),Z1606,Z1606⟩,⟨(R u62 Z2364 62),(R Z6443 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,Z7307,Z3359,Z3359⟩⟩,⟨⟨Z777,(R Z4826 u76 76),Z777,Z777⟩,⟨Z1802,Z5440,Z1802,Z1802⟩,⟨(R u121 Z2551 121),Z6805,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3614,(R Z7555 u52 52),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,Z7618,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4853 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5492,Z1848,Z1848⟩,⟨(R Z2612 u122 122),(R Z6840 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3868,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1112,Z4973,Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z5634,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2806 126),(R Z6993 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4328,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5105 u42 42) u84 84) u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2209,(R (R Z5776 u42 42) u106 106),Z2209,Z2209⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7195,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z657,(R Z4745 u76 76),Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R (R Z5237 u22 22) u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z6735,Z2429,Z2429⟩,⟨Z3427,Z7412,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7690 u28 28),(R u65 Z29 65)⟩,⟨Z897,(R Z4873 u76 76),Z897,Z897⟩,⟨Z1893,Z5536,Z1893,Z1893⟩,⟨(R Z2660 u123 123),Z6869,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z291,(R Z3998 u76 76),Z291,Z291⟩,⟨(R u7 Z1148 7),Z5006,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R (R Z5666 u42 42) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2850 u63 63),Z7042,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z515,(R (R Z4430 u42 42) u106 106),Z515,Z515⟩,⟨Z1427,(R Z5134 u84 84),Z1427,Z1427⟩,⟨(R u44 Z2259 44),Z5835,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7241,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z696,(R (R Z4769 u22 22) u76 76),Z696,Z696⟩,⟨Z1741,(R (R (R Z5270 u22 22) u42 42) u106 106),Z1741,Z1741⟩,⟨(R u44 Z2459 44),Z6756,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3498,Z7461,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3792,(R (R Z7746 u28 28) u52 52),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R Z4898 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z5566,Z1924,Z1924⟩,⟨(R Z2714 u84 84),Z6893,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4084 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u22 22),Z5038,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2057,(R (R Z5712 u42 42) u106 106),Z2057,Z2057⟩,⟨Z2894,Z7074,Z2894,Z2894⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4564 u42 42) u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u95 Z1581 95),(R Z5163 u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2334,Z6029,Z2334,Z2334⟩,⟨Z3323,Z7280,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z740 71),(R Z4804 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1782,(R Z5305 u22 22),Z1782,Z1782⟩,⟨Z2507,Z6787,Z2507,Z2507⟩,⟨Z3546,(R Z7499 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3831,Z7803,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u22 22),(R (R (R Z4927 u22 22) u42 42) u106 106),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1962,Z5596,Z1962,Z1962⟩,⟨Z2761,Z6926,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R Z4176 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5064 u22 22) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2095 57),Z5750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2928 u128 128),Z7146,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z625,Z4678,Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5209 u22 22),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2384 126),(R Z6545 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z7330 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z787,(R Z4831 u76 76),Z787,Z787⟩,⟨Z1815,Z5447,Z1815,Z1815⟩,⟨(R Z2582 u52 52),Z6812,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3619,(R Z7578 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7624,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4859 u42 42) u76 76) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1856,Z5500,Z1856,Z1856⟩,⟨Z2633,(R (R Z6846 u28 28) u52 52),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R Z4981 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z5641,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),Z7010,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z461 u26 26),Z4348,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 Z1368 95),(R Z5111 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2233,(R (R Z5783 u42 42) u106 106),Z2233,Z2233⟩,⟨(R u57 Z3021 57),Z7202,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,(R (R (R Z4751 u22 22) u76 76) u84 84),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5245 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,Z6741,Z2434,Z2434⟩,⟨Z3443,Z7418,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7705,(R u65 Z33 65)⟩,⟨(R u90 Z910 90),(R Z4883 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1899,(R (R Z5543 u42 42) u106 106),Z1899,Z1899⟩,⟨(R Z2665 u123 123),Z6875,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4010 u42 42) u76 76) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u71 Z1165 71),(R (R Z5012 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2032,(R (R Z5670 u42 42) u106 106),Z2032,Z2032⟩,⟨(R u127 Z2856 127),Z7048,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z532,(R (R Z4475 u42 42) u106 106),Z532,Z532⟩,⟨Z1453,(R Z5142 u84 84),Z1453,Z1453⟩,⟨(R u44 Z2267 44),Z5854,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u62 Z3192 62),Z7247,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4774 u22 22) u42 42) u76 76) u106 106),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1760 u106 106),(R (R (R Z5274 u22 22) u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u44 Z2467 44),(R Z6762 u52 52),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3505,Z7468,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R (R Z7752 u28 28) u52 52),(R u65 Z65 65)⟩,⟨Z973,(R Z4907 u84 84),Z973,Z973⟩,⟨Z1936,Z5578,Z1936,Z1936⟩,⟨(R Z2718 u84 84),Z6898,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4124 u22 22) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,Z5043,Z1210,Z1210⟩,⟨Z2062,Z5726,Z2062,Z2062⟩,⟨Z2905,(R Z7080 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4580 u42 42) u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5169 u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2345 u125 125),Z6191,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,(R Z7290 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4813 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1790,Z5418,Z1790,Z1790⟩,⟨(R u121 Z2535 121),Z6794,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7516,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,Z7824,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z4934 u22 22),Z1054,Z1054⟩,⟨Z1968,Z5606,Z1968,Z1968⟩,⟨(R Z2769 u125 125),Z6935,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4200 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R (R Z5068 u22 22) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R (R Z5757 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z7158,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z631,Z4700,Z631,Z631⟩,⟨(R u95 Z1637 95),(R Z5217 u22 22),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2396 u106 106),Z6715,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3384,(R Z7375 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4835 u76 76),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1819,Z5458,Z1819,Z1819⟩,⟨Z2589,Z6818,Z2589,Z2589⟩,⟨Z3642,Z7583,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7646 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4863 u42 42) u76 76) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1865 u108 108),(R (R Z5511 u42 42) u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2640,Z6858,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),Z4985,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),Z5650,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2821,Z7022,Z2821,Z2821⟩⟩,⟨⟨(R u90 Z472 90),Z4362,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u95 Z1373 95),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5808,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u57 Z3034 57),Z7216,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z680,(R (R Z4756 u76 76) u84 84),Z680,Z680⟩,⟨Z1706,(R (R (R Z5258 u22 22) u42 42) u106 106),Z1706,Z1706⟩,⟨(R u127 Z2439 127),(R Z6746 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3451,Z7436,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,Z7713,(R u1 Z37 1)⟩,⟨Z926,(R Z4887 u76 76),Z926,Z926⟩,⟨Z1905,(R (R Z5548 u42 42) u106 106),Z1905,Z1905⟩,⟨Z2697,Z6884,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z304 7),(R Z4022 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5016 u42 42) u106 106),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2042,Z5682,Z2042,Z2042⟩,⟨(R u127 Z2865 127),Z7055,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4500,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1470 u31 31),(R (R (R Z5148 u42 42) u84 84) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2310,Z5860,Z2310,Z2310⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7265,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4779 u22 22) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u106 106),(R Z5290 u22 22),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2484,Z6768,Z2484,Z2484⟩,⟨Z3515,Z7476,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7758 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4914 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1949,Z5584,Z1949,Z1949⟩,⟨Z2740,Z6909,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4150 u42 42) u84 84) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5052,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2070,Z5738,Z2070,Z2070⟩,⟨Z2911,Z7096,Z2911,Z2911⟩⟩,⟨⟨Z605,Z4602,Z605,Z605⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5178 u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u62 Z2351 62),Z6325,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,Z7299,Z3352,Z3352⟩⟩,⟨⟨Z770,(R Z4820 u76 76),Z770,Z770⟩,⟨Z1794,Z5428,Z1794,Z1794⟩,⟨(R u121 Z2544 121),Z6800,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R (R Z7529 u28 28) u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z161,Z3854,(R Z7848 u52 52),Z161⟩,⟨Z1067,(R (R Z4956 u42 42) u106 106),Z1067,Z1067⟩,⟨Z1973,(R (R Z5612 u42 42) u106 106),Z1973,Z1973⟩,⟨(R u62 Z2774 62),Z6941,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4214 u22 22) u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1322 90),(R Z5090 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2131 u106 106),(R (R Z5762 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2944 57),(R Z7165 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z646,(R (R Z4733 u76 76) u84 84),Z646,Z646⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5223 u22 22),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2408,Z6723,Z2408,Z2408⟩,⟨Z3390,(R Z7386 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4840 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1825,(R (R Z5467 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2598,Z6824,Z2598,Z2598⟩,⟨Z3649,(R (R Z7595 u28 28) u52 52),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,Z7612,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z4846 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u44 Z1836 44),Z5476,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2608 u122 122),Z6834,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z166,Z3862,Z166,Z166⟩,⟨Z1075,Z4970,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z5625,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),Z6986,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4244 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5100 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 Z2198 44),(R (R Z5770 u42 42) u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,(R Z4739 u76 76),Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5232 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2426 u63 63),Z6732,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3422,Z7404,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R Z7676 u52 52),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z4870 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1870 u108 108),Z5519,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2649,Z6864,Z2649,Z2649⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z3984 u22 22) u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1139 7),(R (R Z4992 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R (R Z5663 u42 42) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2847 u63 63),Z7038,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z503,Z4413,Z503,Z503⟩,⟨(R Z1391 u123 123),(R (R (R Z5128 u42 42) u84 84) u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u44 Z2250 44),Z5829,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7227,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z689,(R (R Z4763 u76 76) u84 84),Z689,Z689⟩,⟨Z1731,(R Z5266 u22 22),Z1731,Z1731⟩,⟨(R u127 Z2446 127),Z6751,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,Z7722,(R u1 Z42 1)⟩,⟨Z958,(R Z4894 u76 76),Z958,Z958⟩,⟨Z1921,Z5562,Z1921,Z1921⟩,⟨Z2706,Z6889,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z314 7),(R Z4042 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1199,Z5030,Z1199,Z1199⟩,⟨Z2053,(R (R Z5709 u42 42) u106 106),Z2053,Z2053⟩,⟨Z2878,Z7068,Z2878,Z2878⟩⟩,⟨⟨Z548,(R (R Z4554 u42 42) u106 106),Z548,Z548⟩,⟨(R u62 Z1504 62),(R (R (R Z5153 u42 42) u84 84) u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2320,Z5985,Z2320,Z2320⟩,⟨Z3319,Z7273,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),(R Z4801 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1776,(R Z5300 u22 22),Z1776,Z1776⟩,⟨(R Z2504 u128 128),(R Z6783 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3524,Z7494,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,Z7800,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z4922 u22 22),Z1041,Z1041⟩,⟨Z1956,Z5593,Z1956,Z1956⟩,⟨Z2751,Z6919,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z337 7),(R Z4168 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5061 u22 22) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u72 72),Z5745,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2923,(R Z7126 u52 52),Z2923,Z2923⟩⟩,⟨⟨Z618,Z4660,Z618,Z618⟩,⟨Z1620,(R Z5188 u84 84),Z1620,Z1620⟩,⟨(R u62 Z2368 62),Z6513,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z7309,Z3372,Z3372⟩⟩,⟨⟨Z779,(R Z4827 u76 76),Z779,Z779⟩,⟨Z1805,Z5441,Z1805,Z1805⟩,⟨Z2556,Z6807,Z2556,Z2556⟩,⟨Z3615,Z7556,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z7620,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4854 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,Z5494,Z1850,Z1850⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3873,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1114,Z4976,Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z5635,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2807 126),(R Z6995 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4332 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5107 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2226,(R (R Z5777 u42 42) u106 106),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7196,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z659,(R Z4746 u76 76),Z659,Z659⟩,⟨(R u65 Z1694 65),(R Z5238 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2430 127),Z6737,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3428,Z7415,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R Z7691 u28 28),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R Z4877 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1894,Z5539,Z1894,Z1894⟩,⟨(R Z2661 u123 123),Z6871,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z292,(R Z4000 u76 76),Z292,Z292⟩,⟨(R u71 Z1158 71),Z5008,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R (R Z5667 u42 42) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2851 u63 63),(R Z7043 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z517,(R (R Z4432 u42 42) u106 106),Z517,Z517⟩,⟨(R u90 Z1433 90),(R Z5135 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2260 44),Z5841,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u62 Z3181 62),Z7242,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4770 u22 22) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1750,(R (R (R Z5271 u22 22) u42 42) u106 106),Z1750,Z1750⟩,⟨(R u44 Z2461 44),Z6757,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3500,Z7462,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R Z7748 u28 28),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R Z4901 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,Z5570,Z1925,Z1925⟩,⟨(R Z2715 u84 84),Z6894,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z324 71),Z4100,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u22 22),Z5039,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2058,(R (R Z5713 u42 42) u106 106),Z2058,Z2058⟩,⟨(R (R Z2899 u52 52) u64 64),Z7075,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4568 u42 42) u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u95 Z1582 95),(R Z5165 u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2336,Z6031,Z2336,Z2336⟩,⟨Z3325,(R Z7281 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z742 71),(R Z4806 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R Z5307 u22 22),Z1787,Z1787⟩,⟨(R u57 Z2509 57),Z6788,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7506,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3832,(R Z7810 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R Z4930 u22 22),Z1049,Z1049⟩,⟨Z1963,(R (R Z5598 u42 42) u106 106),Z1963,Z1963⟩,⟨Z2764,Z6927,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),(R Z4180 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5065 u22 22) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2100 57),(R (R Z5754 u42 42) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2929 u128 128),Z7147,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z626,Z4682,Z626,Z626⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5210 u22 22),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6547 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3378,Z7337,Z3378,Z3378⟩⟩,⟨⟨Z788,(R Z4832 u76 76),Z788,Z788⟩,⟨Z1816,Z5450,Z1816,Z1816⟩,⟨(R Z2584 u52 52),Z6813,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3620,Z7580,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3699,(R Z7625 u52 52),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4860 u42 42) u76 76) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z5501,Z1857,Z1857⟩,⟨(R Z2635 u52 52),(R Z6847 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),Z4982,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),Z5644,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),Z7016,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z462 u42 42),Z4352,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1369,(R Z5112 u84 84),Z1369,Z1369⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z5784 u42 42) u106 106),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z675,(R (R Z4753 u76 76) u84 84),Z675,Z675⟩,⟨(R u65 Z1701 65),(R (R (R Z5248 u22 22) u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2435 127),Z6742,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3445,(R Z7421 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7706,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z4884 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1900,(R (R Z5544 u42 42) u106 106),Z1900,Z1900⟩,⟨Z2693,(R Z6876 u52 52),Z2693,Z2693⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4012 u42 42) u76 76) u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u71 Z1167 71),(R (R Z5013 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z5673,Z2035,Z2035⟩,⟨(R u127 Z2859 127),(R Z7051 u52 52),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z535,(R (R Z4476 u42 42) u106 106),Z535,Z535⟩,⟨Z1455,(R Z5144 u84 84),Z1455,Z1455⟩,⟨(R u44 (R Z2268 u42 42) 44),Z5855,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨(R u62 Z3193 62),(R Z7250 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4775 u22 22) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1761,(R (R (R Z5275 u22 22) u42 42) u106 106),Z1761,Z1761⟩,⟨(R u44 Z2472 44),Z6764,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3506,Z7469,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R Z7754 u28 28),(R u65 Z66 65)⟩,⟨Z976,(R Z4908 u84 84),Z976,Z976⟩,⟨Z1937,Z5579,Z1937,Z1937⟩,⟨Z2719,(R Z6899 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),(R Z4142 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,Z5045,Z1212,Z1212⟩,⟨Z2064,Z5730,Z2064,Z2064⟩,⟨Z2907,Z7082,Z2907,Z2907⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4582 u42 42) u106 106),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5170 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2346 u125 125),Z6209,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3339,Z7293,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),(R Z4814 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R (R Z5421 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u121 Z2538 121),Z6795,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,Z7517,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3839,(R Z7825 u52 52),Z141⟩,⟨Z1056,(R Z4935 u22 22),Z1056,Z1056⟩,⟨Z1969,(R (R Z5608 u42 42) u106 106),Z1969,Z1969⟩,⟨(R Z2770 u125 125),Z6938,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,(R Z4204 u22 22),Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5070 u22 22) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R (R Z5758 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),Z7160,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z632,Z4704,Z632,Z632⟩,⟨(R u95 Z1638 95),(R Z5219 u22 22),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2401,Z6716,Z2401,Z2401⟩,⟨Z3385,Z7377,Z3385,Z3385⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4836 u76 76),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R u44 Z1820 44),Z5461,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2590,(R Z6819 u28 28),Z2590,Z2590⟩,⟨Z3644,(R Z7586 u52 52),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R Z7650 u28 28) u52 52),(R u65 Z21 65)⟩,⟨Z859,(R (R (R Z4864 u42 42) u76 76) u106 106),Z859,Z859⟩,⟨(R Z1866 u108 108),Z5512,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2642,Z6860,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z4987,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),(R (R Z5653 u42 42) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z7024,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z483 90),Z4364,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1375,(R Z5120 u84 84),Z1375,Z1375⟩,⟨(R Z2241 u123 123),Z5809,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3071,Z7220,Z3071,Z3071⟩⟩,⟨⟨Z682,(R (R (R (R Z4758 u42 42) u76 76) u84 84) u106 106),Z682,Z682⟩,⟨Z1712,(R Z5261 u22 22),Z1712,Z1712⟩,⟨Z2440,Z6747,Z2440,Z2440⟩,⟨Z3452,Z7437,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R Z7716 u52 52),(R u1 Z38 1)⟩,⟨Z938,(R Z4889 u76 76),Z938,Z938⟩,⟨Z1908,(R (R Z5549 u42 42) u106 106),Z1908,Z1908⟩,⟨Z2698,Z6885,Z2698,Z2698⟩⟩,⟨⟨(R u7 Z305 7),(R Z4024 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R Z5017 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,Z5689,Z2044,Z2044⟩,⟨(R u127 Z2866 127),Z7060,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4502,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u95 Z1484 95),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2313,Z5864,Z2313,Z2313⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7266,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4780 u22 22) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z5294 u22 22),Z1765,Z1765⟩,⟨Z2489,Z6773,Z2489,Z2489⟩,⟨Z3517,(R Z7477 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R (R Z7761 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4915 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1951,Z5587,Z1951,Z1951⟩,⟨Z2741,Z6910,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4152 u42 42) u84 84) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5054,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2073,Z5739,Z2073,Z2073⟩,⟨Z2914,Z7101,Z2914,Z2914⟩⟩,⟨⟨Z606,Z4610,Z606,Z606⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5180 u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u62 Z2356 62),Z6327,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3353,Z7300,Z3353,Z3353⟩⟩,⟨⟨Z771,(R Z4822 u76 76),Z771,Z771⟩,⟨Z1796,Z5429,Z1796,Z1796⟩,⟨(R u121 Z2547 121),Z6801,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z7539,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨Z1070,Z4960,Z1070,Z1070⟩,⟨Z1974,(R (R Z5613 u42 42) u106 106),Z1974,Z1974⟩,⟨(R u62 Z2777 62),Z6953,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4216 u22 22) u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1328 90),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2189,(R (R Z5765 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u57 Z2945 57),Z7177,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R (R Z4734 u22 22) u76 76),Z647,Z647⟩,⟨Z1659,(R Z5224 u22 22),Z1659,Z1659⟩,⟨Z2412,Z6725,Z2412,Z2412⟩,⟨Z3412,Z7387,Z3412,Z3412⟩⟩,⟨⟨Z811,(R Z4841 u76 76),Z811,Z811⟩,⟨(R u44 Z1827 44),(R (R Z5468 u42 42) u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2599,(R Z6829 u28 28),Z2599,Z2599⟩,⟨Z3651,(R Z7596 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7613,(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4849 u42 42) u76 76) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1845,Z5478,Z1845,Z1845⟩,⟨(R Z2610 u122 122),(R Z6837 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3864,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1103,Z4971,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5630,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2800 126),Z6987,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4248 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5103 u84 84),Z1341,Z1341⟩,⟨Z2200,(R (R Z5771 u42 42) u106 106),Z2200,Z2200⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,(R (R (R Z4741 u42 42) u76 76) u106 106),Z653,Z653⟩,⟨(R u1 Z1675 1),(R Z5233 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2427 u63 63),Z6733,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3424,Z7405,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,Z7677,(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z4871 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,(R (R Z5522 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2651,Z6866,Z2651,Z2651⟩⟩,⟨⟨(R Z271 u22 22),(R Z3990 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u7 Z1141 7),Z4994,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5664 u42 42) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,Z7039,Z2848,Z2848⟩⟩,⟨⟨Z512,Z4416,Z512,Z512⟩,⟨(R u90 Z1421 90),(R Z5129 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 Z2251 44),Z5830,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7232,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z691,(R (R Z4764 u76 76) u84 84),Z691,Z691⟩,⟨(R Z1734 u42 42),(R (R (R Z5268 u22 22) u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2449,Z6753,Z2449,Z2449⟩,⟨Z3489,(R Z7447 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R Z7742 u28 28),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z4895 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1922,Z5563,Z1922,Z1922⟩,⟨Z2709,Z6890,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z315 7),Z4064,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1200,Z5034,Z1200,Z1200⟩,⟨Z2054,(R (R Z5710 u42 42) u106 106),Z2054,Z2054⟩,⟨Z2882,Z7069,Z2882,Z2882⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4560 u42 42) u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u62 Z1510 62),(R (R (R Z5154 u42 42) u84 84) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2323,Z6005,Z2323,Z2323⟩,⟨Z3321,(R Z7276 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),(R Z4802 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1777,(R Z5301 u22 22),Z1777,Z1777⟩,⟨(R (R Z2505 u108 108) u128 128),Z6785,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3525,Z7495,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R Z7801 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u22 22),(R Z4923 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1957,Z5594,Z1957,Z1957⟩,⟨Z2757,Z6924,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),(R Z4172 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5062 u22 22) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2082 u72 72),Z5747,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2925 u128 128),(R Z7131 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z620,Z4666,Z620,Z620⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z5190 u84 84),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u126 Z2377 126),Z6515,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩,⟨⟨Z780,(R (R (R Z4828 u42 42) u76 76) u106 106),Z780,Z780⟩,⟨Z1813,Z5443,Z1813,Z1813⟩,⟨Z2560,Z6810,Z2560,Z2560⟩,⟨Z3616,(R Z7568 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R Z7621 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4855 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,Z5496,Z1851,Z1851⟩,⟨Z2629,(R Z6842 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z4977,Z1115,Z1115⟩,⟨(R u7 Z1992 7),Z5636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),(R Z6996 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z436,Z4334,Z436,Z436⟩,⟨(R Z1365 u28 28),(R Z5108 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2228,(R (R Z5780 u42 42) u106 106),Z2228,Z2228⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7197,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z660,(R Z4747 u76 76),Z660,Z660⟩,⟨(R u65 Z1695 65),(R Z5240 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,(R Z6738 u28 28),Z2432,Z2432⟩,⟨Z3430,Z7416,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7695 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R u90 Z907 90),(R Z4880 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1895,Z5540,Z1895,Z1895⟩,⟨(R Z2663 u123 123),(R Z6872 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z293,(R Z4002 u76 76),Z293,Z293⟩,⟨(R u71 Z1161 71),Z5009,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R (R Z5668 u42 42) u106 106),Z2030,Z2030⟩,⟨Z2852,Z7046,Z2852,Z2852⟩⟩,⟨⟨Z518,(R (R Z4473 u42 42) u106 106),Z518,Z518⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5138 u42 42) u84 84) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u44 Z2261 44),Z5845,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u62 Z3183 62),Z7243,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4771 u22 22) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,(R (R (R Z5272 u22 22) u42 42) u106 106),Z1754,Z1754⟩,⟨Z2463,Z6758,Z2463,Z2463⟩,⟨Z3501,Z7463,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R Z7749 u28 28),(R u65 Z63 65)⟩,⟨Z969,(R (R Z4904 u22 22) u84 84),Z969,Z969⟩,⟨Z1928,Z5574,Z1928,Z1928⟩,⟨(R Z2716 u84 84),Z6895,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z325 71),Z4108,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1206 u22 22),Z5040,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2059,(R (R Z5714 u42 42) u106 106),Z2059,Z2059⟩,⟨(R (R Z2900 u52 52) u64 64),Z7076,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4576 u42 42) u106 106),Z557,Z557⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5167 u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R Z2342 u125 125),Z6103,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,Z7282,Z3326,Z3326⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4807 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1788,(R Z5308 u22 22),Z1788,Z1788⟩,⟨(R u57 Z2512 57),(R Z6791 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7514,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,Z7818,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z4932 u22 22),Z1051,Z1051⟩,⟨Z1965,Z5602,Z1965,Z1965⟩,⟨(R Z2766 u125 125),Z6932,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4182 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5066 u22 22) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2105 u42 42),(R (R Z5755 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2930 u128 128),(R Z7150 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z628,Z4696,Z628,Z628⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5211 u22 22),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2390 126),(R (R Z6561 u28 28) u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩,⟨⟨Z794,(R Z4833 u76 76),Z794,Z794⟩,⟨Z1817,Z5451,Z1817,Z1817⟩,⟨(R Z2586 u52 52),Z6815,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3633,Z7581,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R Z7633 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4861 u42 42) u76 76) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,Z5504,Z1860,Z1860⟩,⟨(R Z2637 u52 52),Z6856,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),Z4983,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),Z5645,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z7017,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4356,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1370,(R Z5113 u84 84),Z1370,Z1370⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z5786 u42 42) u106 106),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u57 Z3032 57),Z7208,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z678,(R (R Z4754 u76 76) u84 84),Z678,Z678⟩,⟨(R u65 Z1703 65),(R Z5251 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2437 127),Z6743,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3446,Z7427,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z7707,Z35⟩,⟨Z917,(R Z4885 u76 76),Z917,Z917⟩,⟨Z1902,(R (R Z5545 u42 42) u106 106),Z1902,Z1902⟩,⟨Z2694,Z6877,Z2694,Z2694⟩⟩,⟨⟨(R Z297 u72 72),(R Z4014 u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5014 u42 42) u106 106),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2036,Z5675,Z2036,Z2036⟩,⟨(R u127 Z2860 127),Z7053,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z538,Z4478,Z538,Z538⟩,⟨Z1464,(R Z5145 u84 84),Z1464,Z1464⟩,⟨Z2295,Z5857,Z2295,Z2295⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7251 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4777 u22 22) u76 76),Z705,Z705⟩,⟨(R Z1762 u106 106),(R Z5282 u22 22),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2478 u64 64),Z6765,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3508,(R Z7472 u52 52),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R Z7756 u28 28),(R u65 Z67 65)⟩,⟨Z982,(R Z4910 u84 84),Z982,Z982⟩,⟨Z1945,Z5581,Z1945,Z1945⟩,⟨Z2729,Z6900,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z329 71),(R Z4144 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,Z5048,Z1217,Z1217⟩,⟨Z2067,Z5735,Z2067,Z2067⟩,⟨Z2908,Z7084,Z2908,Z2908⟩⟩,⟨⟨Z599,(R (R Z4584 u42 42) u106 106),Z599,Z599⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5175 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2347 u125 125),(R Z6227 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,Z7294,Z3341,Z3341⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R (R Z4816 u42 42) u76 76) u106 106),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1792,Z5423,Z1792,Z1792⟩,⟨(R u121 Z2541 121),Z6798,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3577,(R Z7520 u52 52),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z153,Z3840,(R Z7830 u52 52),Z153⟩,⟨Z1058,Z4952,Z1058,Z1058⟩,⟨Z1971,(R (R Z5610 u42 42) u106 106),Z1971,Z1971⟩,⟨(R Z2771 u125 125),Z6939,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4206 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1316 90),(R (R Z5071 u22 22) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2126 121),(R (R Z5759 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),(R Z7161 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z635,Z4710,Z635,Z635⟩,⟨(R u95 Z1640 95),(R Z5220 u22 22),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2402,Z6718,Z2402,Z2402⟩,⟨Z3386,Z7383,Z3386,Z3386⟩⟩,⟨⟨(R Z808 u72 72),(R Z4838 u76 76),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1822,(R (R Z5464 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2593,Z6821,Z2593,Z2593⟩,⟨Z3645,(R Z7590 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7667,(R u65 Z22 65)⟩,⟨Z864,(R (R (R Z4865 u42 42) u76 76) u106 106),Z864,Z864⟩,⟨Z1867,Z5513,Z1867,Z1867⟩,⟨Z2643,(R Z6861 u52 52),Z2643,Z2643⟩⟩,⟨⟨Z247,(R Z3974 u76 76),Z247,Z247⟩,⟨Z1129,Z4988,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5654,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,(R Z7025 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4384 u42 42) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u95 Z1378 95),(R Z5124 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u44 Z2247 44),Z5814,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7221,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4759 u76 76) u84 84),Z683,Z683⟩,⟨Z1713,(R Z5262 u22 22),Z1713,Z1713⟩,⟨(R u127 Z2441 127),Z6748,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3469,Z7438,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,Z7718,(R u1 Z39 1)⟩,⟨Z940,(R Z4890 u76 76),Z940,Z940⟩,⟨Z1914,Z5551,Z1914,Z1914⟩,⟨Z2700,Z6886,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z306 7),(R Z4030 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5018 u42 42) u106 106),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2046,Z5695,Z2046,Z2046⟩,⟨(R u127 Z2868 127),Z7061,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4516 u42 42) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u95 Z1485 95),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2316,Z5866,Z2316,Z2316⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7267,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4781 u22 22) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1766,(R Z5295 u22 22),Z1766,Z1766⟩,⟨Z2495,Z6779,Z2495,Z2495⟩,⟨Z3519,Z7478,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R (R Z7768 u28 28) u52 52),(R u65 Z71 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4917 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1952,(R (R Z5588 u42 42) u106 106),Z1952,Z1952⟩,⟨Z2744,Z6911,Z2744,Z2744⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4154 u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1232 u72 72),(R (R Z5058 u22 22) u84 84),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2078 u72 72),Z5740,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z2916,(R Z7105 u52 52),Z2916,Z2916⟩⟩,⟨⟨Z609,Z4612,Z609,Z609⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5181 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u62 Z2358 62),Z6425,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3355,Z7301,Z3355,Z3355⟩⟩,⟨⟨Z774,(R Z4823 u76 76),Z774,Z774⟩,⟨Z1797,Z5431,Z1797,Z1797⟩,⟨(R u121 Z2548 121),Z6803,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7547,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3859,Z163,Z163⟩,⟨Z1072,Z4963,Z1072,Z1072⟩,⟨Z1975,(R (R Z5614 u42 42) u106 106),Z1975,Z1975⟩,⟨(R u62 Z2780 62),Z6965,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4218 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5095 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u44 Z2193 44),(R (R Z5766 u42 42) u106 106),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u57 Z2946 57),Z7182,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,(R Z4736 u76 76),Z649,Z649⟩,⟨(R u1 Z1663 1),(R (R (R Z5225 u22 22) u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2422 u63 63),Z6726,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3413,(R Z7390 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z4842 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1829 44),(R (R Z5469 u42 42) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2602,Z6831,Z2602,Z2602⟩,⟨Z3663,Z7605,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35145 ok35145)
