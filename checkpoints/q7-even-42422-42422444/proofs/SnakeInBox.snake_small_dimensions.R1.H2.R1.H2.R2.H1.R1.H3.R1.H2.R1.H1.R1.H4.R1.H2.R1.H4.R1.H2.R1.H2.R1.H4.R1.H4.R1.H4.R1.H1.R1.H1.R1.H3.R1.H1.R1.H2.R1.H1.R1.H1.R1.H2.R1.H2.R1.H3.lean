import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749699509993516) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 100063612026934) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7674539163777948139528) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 999907981276201030) (lf 6376054815) (lf 6376054815))) (node (node (lf 1188963496839159814) (lf 116557561659476) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 55528894275619) (lf 8053899350) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295867589) (lf 936825693675978764) (lf 14295867589) (lf 14295867589)) (lf 16040706222)) (node (node (lf 5435957261) (lf 864774699392434200) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 134702523662358) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 855766396733489174) (lf 130305886871693) (lf 130305886871693)) (lf 3293449)) (node (node (lf 47830836387863) (lf 7822230229749414133804) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 1103489672657010736) (lf 12550856883) (lf 12550856883)) (node (lf 48384216432660) (lf 972881979022753824) (lf 48384216432660) (lf 48384216432660)) (lf 3260743))) (node (node (node (lf 1335429) (lf 954862082686615563) (lf 1335429) (lf 1335429)) (node (lf 2214846491) (lf 102262635282490) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 7969741112153366380552) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332622901280) (lf 8191246185913173721150) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 42334217707533) (lf 123154362990688) (lf 42334217707533) (lf 42334217707533)) (node (lf 56628540137507) (lf 1103466580228128776) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630405) (lf 8191210129628363997196) (lf 1630405) (lf 1630405)) (lf 2007219)) (node (node (lf 1812111379) (lf 1008889886126374936) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 1103492969715548186) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 882806692101259286) (lf 7449731147) (lf 7449731147)) (lf 3227925)) (node (node (lf 1253401) (lf 94566053888044) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 1103490773108179006) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426780905495) (lf 828753601907441700) (lf 65426780905495) (lf 65426780905495)) (lf 3342681))) (node (node (node (lf 2483101701) (lf 100064618528822) (lf 2483101701) (lf 2483101701)) (node (lf 999903581552459926) (lf 105561170165824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 666609712812425228) (lf 141300197744825) (lf 141300197744825)) (lf 1859779)) (node (node (lf 7527046280383705464964) (lf 8264843990133075312664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450151) (lf 1103466580496564236) (lf 1450151) (lf 1450151)) (node (lf 1712265) (lf 855765297221861396) (lf 1712265) (lf 1712265)) (lf 974935)) (node (node (lf 29139004465171) (lf 6863008536317934354460) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 134706147213344) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 765696601867157530) (lf 62128917192783) (lf 62128917192783)) (lf 3244321)) (node (node (lf 119307280507029) (lf 8265123228703135580212) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322647) (lf 1103496271471706186) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438565912) (lf 855785095410728998) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 774702708119928856))) (node (node (node (lf 13221798021) (lf 105562176667712) (lf 13221798021) (lf 13221798021)) (node (lf 87046201075363972785569808) (lf 116556286312532) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235326147) (lf 6124994649384040972300) (lf 15235326147) (lf 15235326147)) (lf 16040878251)) (node (node (lf 1433745) (lf 810731503863889944) (lf 1433745) (lf 1433745)) (node (lf 32438747504683) (lf 1103472078591655956) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198019) (lf 936849887495585812) (lf 13893198019) (lf 13893198019)) (lf 7919747134)) (node (node (lf 99516339658901) (lf 954848889755303964) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460911) (lf 1103486373450989606) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 855775192826560544) (lf 5839167571) (lf 5839167571)) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 864791190858891318) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 8191020976244990836744) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066907) (lf 855785096081817648) (lf 122610245066907) (lf 122610245066907)) (lf 83570936971275)))) (node (node (node (node (lf 548869) (lf 94567328825388) (lf 548869) (lf 548869)) (node (lf 18143888187405) (lf 864793389747929146) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 855758700152094728) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269373646) (lf 1071967774337515594) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 1187977) (lf 123151745466379) (lf 1187977) (lf 1187977)) (node (lf 10773348927599370608674) (lf 119854821326938) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 954875284410613892) (lf 7010501415318493364236) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129789599792)) (node (node (lf 3288604689) (lf 954846690597830680) (lf 3288604689) (lf 3288604689)) (node (lf 26391299309604) (lf 1103496267982045206) (lf 26391299309604) (lf 26391299309604)) (node (lf 1062963875027697860) (lf 972859988789952534) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3244301)) (node (node (lf 84022336846697872777953286) (lf 819749698234925100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 1103500667773452336) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 972885277557686304) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195211))) (node (node (node (lf 1335431) (lf 1008905279020367883) (lf 1335431) (lf 1335431)) (node (lf 2080595991) (lf 954868679890862144) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327662) (lf 891813890416492552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345490649) (lf 8781623061066245931070) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81000833945388945089052676) (lf 8053882887) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912193109417990) (lf 1103475376321282056) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027382921) (lf 6051207677487115059220) (lf 14027382921) (lf 14027382921)) (lf 1859795)) (node (node (lf 3422740499) (lf 83570937593880) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 134701180551200) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 972878684648833046) (lf 14027448523) (lf 14027448523)) (lf 3211543)) (node (node (lf 18143619768329) (lf 864790090273521716) (lf 18143619768329) (lf 18143619768329)) (node (lf 531458844581576742) (lf 1103503967247908926) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 4353854987594686316566) (lf 7969786163542802956324) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 100064618659894) (lf 4630618117) (lf 4630618117)) (node (lf 35736342732825) (lf 112158239801420) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119024) (lf 6493920523659648335884) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 6778798116)) (node (node (lf 385041) (lf 702645112806801432) (lf 385041) (lf 385041)) (node (lf 12416589989) (lf 1103475376589717516) (lf 12416589989) (lf 12416589989)) (node (lf 50033081294923) (lf 936830091722489876) (lf 50033081294923) (lf 50033081294923)) (lf 7986667575)) (node (node (lf 46730922074117) (lf 819740902141902876) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040452263) (lf 134702523777060) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220432) (lf 936833390257373210) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3227941)) (node (node (lf 119307280490633) (lf 98964100382772) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076626847213796245654) (lf 1103512765085892696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 936849888703545382) (lf 15101272277) (lf 15101272277)) (lf 819738704393715736))) (node (node (node (lf 188423) (lf 112156897542155) (lf 188423) (lf 188423)) (node (lf 3422855203) (lf 1008922871609426004) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 8781325796003048243212) (lf 14161633475) (lf 14161633475)) (lf 130857723248810)) (node (node (lf 1695883) (lf 819738700836945944) (lf 1695883) (lf 1695883)) (node (lf 10994520702001000833034) (lf 1103486372243030036) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1679437) (lf 8191246162823429537812) (lf 1679437) (lf 1679437)) (lf 17248813248)) (node (node (lf 117110136316053) (lf 1008892084881113116) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544912) (lf 1103496269055787046) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 1071947978161569824) (lf 14295916739) (lf 14295916739)) (lf 3309873)) (node (node (lf 120407194837147) (lf 954863182332723254) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293674) (lf 6124994647185017716744) (lf 34088820293674) (lf 34088820293674)) (node (lf 122060489244826) (lf 891817192172601406) (lf 122060489244826) (lf 122060489244826)) (lf 810733704162213916)))) (node (node (node (node (lf 548875) (lf 94567060668460) (lf 548875) (lf 548875)) (node (lf 17594132365324) (lf 954865383637680186) (lf 17594132365324) (lf 17594132365324)) (node (lf 34638576148527) (lf 999873890375434248) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269275294) (lf 999917876880851032) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 221195) (lf 8053768203) (lf 221195) (lf 221195)) (node (lf 12148056227) (lf 123153356210272) (lf 12148056227) (lf 12148056227)) (node (lf 12027664488512300269574) (lf 7010555458514021908492) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 974899)) (node (node (lf 11879456909) (lf 981868287690981400) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 134700509429786) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 828753600967917590) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3162383)) (node (node (lf 100615582834835) (lf 954857684774584364) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557179412) (lf 134703329247300) (lf 3557179412) (lf 3557179412)) (node (lf 1098997070629994644) (lf 999907975236206624) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3211601))) (node (node (node (lf 1597579) (lf 98965107179572) (lf 1597579) (lf 1597579)) (node (lf 6375596055) (lf 8265123235300205346880) (lf 6375596055) (lf 6375596055)) (node (lf 860289795624386718) (lf 999900281473581064) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709958062288) (lf 8191327255104513048646) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112710479126669) (lf 9060679782) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282355879) (lf 1103489669972656136) (lf 12282355879) (lf 12282355879)) (node (lf 14564335813) (lf 8191029990041315360788) (lf 14564335813) (lf 14564335813)) (lf 2007253)) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 16443179040) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 7453340372176197894166) (lf 13893198023) (lf 13893198023)) (lf 3326231)) (node (node (lf 48930482233365) (lf 954862082821095476) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091735) (lf 1103500669115629636) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 972878685588357156) (lf 48934106603545) (lf 48934106603545)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 102263641784378) (lf 9463472261) (lf 9463472261)) (node (lf 35736342700049) (lf 112158239916108) (lf 35736342700049) (lf 35736342700049)) (node (lf 1597507) (lf 7305577262904345001996) (lf 1597507) (lf 1597507)) (lf 65428391780423)) (node (node (lf 385031) (lf 7822194189957278826520) (lf 385031) (lf 385031)) (node (lf 1515685) (lf 1103490769752735756) (lf 1515685) (lf 1515685)) (node (lf 12175256455500821782538) (lf 6493992585651732906004) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 8121139288)) (node (node (lf 83418980732527781374738436) (lf 864776896133988380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 1103492970386636836) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 828753601236353050) (lf 123709085573325) (lf 123709085573325)) (lf 3227943)) (node (node (lf 7969822186296669536392) (lf 8264979114614571089974) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639157) (lf 6272523563778688778248) (lf 12416639157) (lf 12416639157)) (node (lf 123159866671256) (lf 7231979452087373643814) (lf 123159866671256) (lf 123159866671256)) (lf 981868290979348504))) (node (node (node (lf 1237127) (lf 116557292945492) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 116556286427220) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 828747003226963980) (lf 55530505150531) (lf 55530505150531)) (lf 1941709)) (node (node (lf 1433759) (lf 819738703118647320) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 1103496267847827476) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 693636808134836246) (lf 44535388872717) (lf 44535388872717)) (lf 3227907)) (node (node (lf 117110136283269) (lf 981870488727535644) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187619) (lf 134702523826218) (lf 3557187619) (lf 3557187619)) (node (lf 981901281160872082) (lf 111063023042592) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178821)) (node (node (lf 102815008776339) (lf 954863184614424630) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 7305586267904576503816) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 999903583229689918) (lf 1826911) (lf 1826911)) (lf 954848892238331932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754097556504628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10537353356) (lf 981886980865081402) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405495) (lf 828752500516749320) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018337) (lf 7969876249829001691198) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1269899) (lf 119854821228555) (lf 1269899) (lf 1269899)) (node (lf 12148056197) (lf 8053981286) (lf 12148056197) (lf 12148056197)) (node (lf 13893165251) (lf 936849886958714892) (lf 13893165251) (lf 13893165251)) (lf 64877763379250)) (node (node (lf 14027202705) (lf 83570400608280) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 134702523695130) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 7674638250666331865110) (lf 6376005711) (lf 6376005711)) (lf 3293455)) (node (node (lf 711652314142883974) (lf 94566053756972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 134704671424600) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 999913472794427424) (lf 48934106488855) (lf 48934106488855)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 864791193341919286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966579355) (lf 1008911877701107776) (lf 14966579355) (lf 14966579355)) (node (lf 4362584096) (lf 8191246156226359771144) (lf 4362584096) (lf 4362584096)) (lf 1859683)) (node (node (lf 112711552835717) (lf 8053981195) (lf 112711552835717) (lf 112711552835717)) (node (lf 11208532105) (lf 1103500665089097736) (lf 11208532105) (lf 11208532105)) (node (lf 14564237449) (lf 828747003763834900) (lf 14564237449) (lf 14564237449)) (lf 8121147495)) (node (node (lf 12013756563) (lf 8043591149838238384156) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 134703730999328) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8191246163922941165590) (lf 16040714439) (lf 16040714439)) (lf 3277083)) (node (node (lf 396334361072549896) (lf 954862085102796852) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 105015642841255) (lf 1103496271203270726) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 8191327236412815376420) (lf 66526963769429) (lf 66526963769429)) (lf 9060679691))) (node (node (node (lf 11074117765) (lf 102262634921991) (lf 11074117765) (lf 11074117765)) (node (lf 87046200935750735069642768) (lf 1008922871206690900) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6644359235) (lf 8191020978444014092300) (lf 6644359235) (lf 6644359235)) (lf 16040960227)) (node (node (lf 81605370723245044590002182) (lf 774702706844860440) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450121) (lf 1103503963892465676) (lf 1450121) (lf 1450121)) (node (lf 13893214411) (lf 828753600833699860) (lf 13893214411) (lf 13893214411)) (lf 2007277)) (node (node (lf 99516339626131) (lf 918820093944234012) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645491191824) (lf 1103512761596231716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085556881) (lf 999900282681540634) (lf 123709085556881) (lf 123709085556881)) (lf 3162411)) (node (node (lf 50031738724379) (lf 7822284278442500816950) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639129) (lf 6051198663690790535176) (lf 12416639129) (lf 12416639129)) (node (lf 51683154083914) (lf 7969786166841337839658) (lf 51683154083914) (lf 51683154083914)) (lf 83572212662296))) (node (node (node (lf 9739988966106397196292) (lf 116554944118795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 123152013983830) (lf 15235113123) (lf 15235113123)) (node (lf 11953940565910645915652) (lf 101164465258508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7584211047)) (node (node (lf 1187857) (lf 7822284261949826400280) (lf 1187857) (lf 1187857)) (node (lf 12550791339) (lf 134700240994326) (lf 12550791339) (lf 12550791339)) (node (lf 43985633050636) (lf 7453178242589612261398) (lf 43985633050636) (lf 43985633050636)) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 85769960849436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 1103503965905731626) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 130854232637472) (lf 48933972254741) (lf 48933972254741)) (lf 3342661)) (node (node (lf 8043492070650799079562) (lf 1008906380142968886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 693629111553441800) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510338135) (lf 972885284000301124) (lf 6510338135) (lf 6510338135)) (lf 85770967646236))))) (node (node (node (node (node (lf 90117) (lf 918828887084204043) (lf 90117) (lf 90117)) (node (lf 18143888236565) (lf 100063612108854) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 738665108095631368) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 936859785516154954) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1122437) (lf 119855827861590) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 8053981270) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931077) (lf 999876089398689804) (lf 13758931077) (lf 13758931077)) (lf 62129856716849)) (node (node (lf 2214731785) (lf 918817894920978456) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 1103486372377247766) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 891795194289324054) (lf 114912724033677) (lf 114912724033677)) (lf 3326217)) (node (node (lf 47832447000599) (lf 8264952087519248678956) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1103490772168654896) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 999903577189629984) (lf 119311307530389) (lf 119311307530389)) (lf 3293511))) (node (node (node (lf 1597573) (lf 98965106901044) (lf 1597573) (lf 1597573)) (node (lf 2214846487) (lf 102262635364410) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 6494019600652427411464) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332622835744) (lf 7969930293024530235454) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 42334217674757) (lf 123153356161035) (lf 42334217674757) (lf 42334217674757)) (node (lf 56628540203047) (lf 134699301470216) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277897) (lf 8191327223218675843084) (lf 13356277897) (lf 13356277897)) (lf 2023651)) (node (node (lf 3422724115) (lf 1008889886260592664) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 1103496268250480666) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 891813891356016662) (lf 6375989319) (lf 6375989319)) (lf 3277077)) (node (node (lf 18143619768341) (lf 94566053969964) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 1103492972131467326) (lf 1499191) (lf 1499191)) (node (lf 4353854988144777773126) (lf 828755800930730020) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3162463))) (node (node (node (lf 4630585349) (lf 100064886964278) (lf 4630585349) (lf 4630585349)) (node (lf 35736342749213) (lf 105561170247744) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744817) (lf 6051198665889813790732) (lf 141300197744817) (lf 141300197744817)) (lf 1859747)) (node (node (lf 7527046286980976582794) (lf 702645111464624152) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416508041) (lf 134699569905676) (lf 12416508041) (lf 12416508041)) (node (lf 1777801) (lf 882786895388737556) (lf 1777801) (lf 1777801)) (lf 974903)) (node (node (lf 46732801122323) (lf 7084369465202851627036) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 1103473179177041956) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 792718200034033690) (lf 62128917192781) (lf 62128917192781)) (lf 3277089)) (node (node (lf 101715094462601) (lf 981883682867068980) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 1103500669518282826) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601495457816) (lf 882806693175001126) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 810731504870522904))) (node (node (node (lf 7231862348606289805445) (lf 1008911876090232843) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1335331) (lf 8265123246295321624660) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 828744804203675660) (lf 13624729795) (lf 13624729795)) (lf 16040681643)) (node (node (lf 1695889) (lf 6863008534118911098904) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 1103473178103300116) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698537163) (lf 972878684514615316) (lf 14698537163) (lf 14698537163)) (lf 7919616062)) (node (node (lf 117108525703317) (lf 954848890426392604) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460909) (lf 1103489671985922086) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 936839987327189024) (lf 6107603027) (lf 6107603027)) (lf 3211569)) (node (node (lf 85232590957989897477251082) (lf 864791192066850870) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864792845495992472) (lf 5682272789415183171592) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610245001371) (lf 972878686393663536) (lf 122610245001371) (lf 122610245001371)) (lf 83572212826136)))) (node (node (node (node (lf 155655) (lf 981879286095626284) (lf 155655) (lf 155655)) (node (lf 17594132414484) (lf 864793389882146874) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362592311) (lf 891787497707929608) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708908190) (lf 972891881070067792) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1253513) (lf 6711590923) (lf 1253513) (lf 1253513)) (node (lf 10773348923200854310916) (lf 119854821408858) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 7969732107153134878732) (lf 1630279) (lf 1630279)) (lf 7583957040)) (node (node (lf 5436088337) (lf 954846690732048408) (lf 5436088337) (lf 5436088337)) (node (lf 26391299309580) (lf 1103500666028621846) (lf 26391299309580) (lf 26391299309580)) (node (lf 936861435992506508) (lf 999881586956828694) (lf 936861435992506508) (lf 936861435992506508)) (lf 3260685)) (node (node (lf 84023517438318590189256710) (lf 837764096744439852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1103503966308384816) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109332) (lf 999906875724562464) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244363))) (node (node (node (lf 1597575) (lf 98962757812235) (lf 1597575) (lf 1597575)) (node (lf 4228112411) (lf 954868682172563520) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327646) (lf 909828288926007304) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345490641) (lf 8781650082664010203198) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017446539126980612) (lf 9060679780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 1103478674856214536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777863) (lf 828744804740546580) (lf 1777863) (lf 1777863)) (lf 1859763)) (node (node (lf 10134659219) (lf 83570937610264) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 134701314785312) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 999900282413105174) (lf 14027448519) (lf 14027448519)) (lf 3227927)) (node (node (lf 48930482233367) (lf 8265006135112823734324) (lf 48930482233367) (lf 48930482233367)) (node (lf 531458844581576726) (lf 1103512763341062206) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1777753) (lf 855785095276511268) (lf 1777753) (lf 1777753)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 100064618807350) (lf 2483200005) (lf 2483200005)) (node (lf 53328528777241) (lf 981896875798642764) (lf 53328528777241) (lf 53328528777241)) (node (lf 140750441922744) (lf 828743704692031500) (lf 140750441922744) (lf 140750441922744)) (lf 55531914428452)) (node (node (lf 647185) (lf 6641602569237720039448) (lf 647185) (lf 647185)) (node (lf 11879620745) (lf 1103478675124649996) (lf 11879620745) (lf 11879620745)) (node (lf 50032947060803) (lf 972858889278324756) (lf 50032947060803) (lf 50032947060803)) (lf 2023606)) (node (node (lf 46732801155093) (lf 7084387479601361141788) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 1103486373316771876) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 999883785980084250) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3309861)) (node (node (lf 119309428007061) (lf 98964100399156) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 1103512765488545886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493337) (lf 972878685722574886) (lf 123709622493337) (lf 123709622493337)) (lf 837753102903230488))) (node (node (node (lf 319495) (lf 112159246712908) (lf 319495) (lf 319495)) (node (lf 2886000675) (lf 1008922872280514644) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 693631310576697356) (lf 15235375299) (lf 15235375299)) (lf 130857723052202)) (node (node (lf 1302663) (lf 8264961083723387158552) (lf 1302663) (lf 1302663)) (node (lf 10994520702000933650442) (lf 1103489670777962516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 7674755343157132083220) (lf 44535388921925) (lf 44535388921925)) (lf 3162371)) (node (node (lf 99516339626117) (lf 85769960734748) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 1103500667102363686) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 104465953177632) (lf 14295916691) (lf 14295916691)) (lf 3326257)) (node (node (lf 102814874558611) (lf 8043735279319965663286) (lf 102814874558611) (lf 102814874558611)) (node (lf 34088820293658) (lf 6493929528659879837704) (lf 34088820293658) (lf 34088820293658)) (node (lf 122060489179290) (lf 909831590682116158) (lf 122060489179290) (lf 122060489179290)) (lf 819740903416971292)))) (node (node (node (node (lf 286739) (lf 94566053412875) (lf 286739) (lf 286739)) (node (lf 86322065875085) (lf 981886979388653626) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 6125057697579801018376) (lf 4228341815) (lf 4228341815)) (node (lf 122610177917086) (lf 1071975470918910040) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 352267) (lf 9329115222) (lf 352267) (lf 352267)) (node (lf 99517413499043) (lf 123153356292192) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106338197510) (lf 7969786150348663422988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 811091)) (node (node (lf 14026940557) (lf 1008889885857857560) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 1103472078994309146) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7969741119849947774998) (lf 1695823) (lf 1695823)) (lf 3211535)) (node (node (lf 100615985504407) (lf 8265096202707324796972) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140413874196) (lf 134703463465030) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232775721043) (lf 936859778536783904) (lf 52232775721043) (lf 52232775721043)) (lf 3244369))) (node (node (node (lf 1335443) (lf 98964099989515) (lf 1335443) (lf 1335443)) (node (lf 6375858207) (lf 981890279399964736) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 1071957875511640072) (lf 1581121) (lf 1581121)) (lf 140752589668568)) (node (node (lf 112711552868493) (lf 8053899275) (lf 112711552868493) (lf 112711552868493)) (node (lf 819750800901554310) (lf 1103490769484300296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712325) (lf 6051225691885624573972) (lf 1712325) (lf 1712325)) (lf 2007221)) (node (node (lf 10403111059) (lf 774704904660156444) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 134702925594656) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 7674701301061115166742) (lf 14966972619) (lf 14966972619)) (lf 3162395)) (node (node (lf 48929945329673) (lf 8265096207105371308084) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505339063) (lf 1103503967650562116) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769431) (lf 999900283352629284) (lf 66526963769431) (lf 66526963769431)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 981886982677020730) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293657) (lf 112158239932492) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 7453151215494289850380) (lf 4765294659) (lf 4765294659)) (lf 61029808136231)) (node (node (lf 385055) (lf 774702704563159064) (lf 385055) (lf 385055)) (node (lf 1351817) (lf 1103492968776024076) (lf 1351817) (lf 1351817)) (node (lf 12175256455500754599946) (lf 828752501322055700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 991320)) (node (node (lf 86321931657363) (lf 8043645193033766928412) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446929) (lf 1103496268921569316) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206735) (lf 891813891624452122) (lf 15101206735) (lf 15101206735)) (lf 3260711)) (node (node (lf 972878684850667656) (lf 837769592960401462) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107974297) (lf 6493884492663606050824) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 7969849215037097885734) (lf 1794139) (lf 1794139)) (lf 1008889888743620632))) (node (node (node (lf 1368199) (lf 116557561380948) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 116556286443604) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 7010456379322219577356) (lf 55531042086981) (lf 55531042086981)) (lf 1941677)) (node (node (lf 1695903) (lf 7084387477402337886232) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 1103500665894404116) (lf 11611234467) (lf 11611234467)) (node (lf 43985633099844) (lf 6125012669280108625942) (lf 43985633099844) (lf 43985633099844)) (lf 3260675)) (node (node (lf 6641530511650192507012) (lf 1008892085149630492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 1103486373719425066) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 114361557975072) (lf 1744981) (lf 1744981)) (lf 3195205)) (node (node (lf 120409073901723) (lf 1008906378532274230) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 7674521149379438624776) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 1071961177267748926) (lf 53332690034775) (lf 53332690034775)) (lf 85770967367708)))) (node (node (node (node (lf 1106053) (lf 837768496066019380) (lf 1106053) (lf 1106053)) (node (lf 86321998758028) (lf 981886981401952314) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691405487) (lf 7010501413119470108680) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 8191237178713918963774) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 119856096542810) (lf 1400971) (lf 1400971)) (node (lf 99517413499013) (lf 1103458883646619656) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263053914246) (lf 972878683977744396) (lf 113263053914246) (lf 113263053914246)) (lf 2023669)) (node (node (lf 936845489248239752) (lf 83570937479192) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1062946280693907620) (lf 1103486372645683226) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 7969786155846221561878) (lf 7449747535) (lf 7449747535)) (lf 3326223)) (node (node (lf 819738705199775878) (lf 981879284820557868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098979476296319140) (lf 134705074077790) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641470487) (lf 1071971067906097184) (lf 52232641470487) (lf 52232641470487)) (lf 3178841))) (node (node (node (lf 1089541) (lf 918834388870463542) (lf 1089541) (lf 1089541)) (node (lf 12819095703) (lf 105559962189888) (lf 12819095703) (lf 12819095703)) (node (lf 35738289045536) (lf 8191327221019652587528) (lf 35738289045536) (lf 35738289045536)) (lf 6913040483)) (node (node (lf 112711552966797) (lf 9329115248) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368229) (lf 1103503963624030216) (lf 1368229) (lf 1368229)) (node (lf 1613961) (lf 7010456383720266088468) (lf 1613961) (lf 1613961)) (lf 8121147479)) (node (node (lf 14161240211) (lf 810733701679185948) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 134704133701664) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8191327228716233981974) (lf 16040845519) (lf 16040845519)) (lf 3326235)) (node (node (lf 396334361072533512) (lf 981883680853770292) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 105015642841239) (lf 1103500669249847366) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 828755801064947750) (lf 53332287332377) (lf 53332287332377)) (lf 702645113813434392))) (node (node (node (lf 13221601413) (lf 102263642062906) (lf 13221601413) (lf 13221601413)) (node (lf 87046201075363972919820312) (lf 116554944135252) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 13356277955) (lf 8781316788803793485836) (lf 13356277955) (lf 13356277955)) (lf 16040960171)) (node (node (lf 1187979) (lf 810731501582188568) (lf 1187979) (lf 1187979)) (node (lf 1515657) (lf 1103512759985618956) (lf 1515657) (lf 1515657)) (node (lf 120410282221763) (lf 8191102047635353419796) (lf 120410282221763) (lf 120410282221763)) (lf 17181868268)) (node (node (lf 117108525670547) (lf 954848888681562140) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678096) (lf 1103475378334548006) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101206673) (lf 8191210137324945391642) (lf 15101206673) (lf 15101206673)) (lf 3195179)) (node (node (lf 50031738740763) (lf 8043645207327418089526) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 828743704423596040) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083866) (lf 891813892698193962) (lf 51683154083866) (lf 51683154083866)) (lf 83571944325144))) (node (node (node (lf 9739988966106397196292) (lf 116557293076564) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 123152819290198) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931139) (lf 855760899175350284) (lf 13758931139) (lf 13758931139)) (lf 7584210991)) (node (node (lf 1140957193) (lf 864774697110732824) (lf 1140957193) (lf 1140957193)) (node (lf 12550758563) (lf 1103472078725873686) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 738672804677025814) (lf 114912724082885) (lf 114912724082885)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 85769960865820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 1103512761998884906) (lf 12550840499) (lf 12550840499)) (node (lf 48384216547396) (lf 891817184522125344) (lf 48384216547396) (lf 48384216547396)) (lf 3162439)) (node (node (lf 8043618172539944263818) (lf 100062404050998) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 6051225685288554807304) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001951) (lf 999906881764573252) (lf 53332690001951) (lf 53332690001951)) (lf 85769960259595))))) (node (node (node (node (node (lf 155653) (lf 954857684640038923) (lf 155653) (lf 155653)) (node (lf 18143888236557) (lf 7822284280641524072506) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 747672307484590088) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195727) (lf 972888582535184458) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 10268844169) (lf 119856096297046) (lf 10268844169) (lf 10268844169)) (node (lf 55528894275589) (lf 1008926171352268890) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295801989) (lf 1071933684510359564) (lf 14295801989) (lf 14295801989)) (lf 7584202832)) (node (node (lf 3288473609) (lf 954846689658306584) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 1103490770423824406) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 909809593067241494) (lf 130306155323533) (lf 130306155323533)) (lf 3178765)) (node (node (lf 47832446984211) (lf 810742498980167724) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388627) (lf 1103492971191943216) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1071961172301299744) (lf 117112149942421) (lf 117112149942421)) (lf 3342663))) (node (node (node (lf 1138823) (lf 98961818288139) (lf 1138823) (lf 1138823)) (node (lf 4228128799) (lf 918839883945574464) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 7969786148149640167432) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332220182560) (lf 8191291221909447508030) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 42334217805837) (lf 123154631426144) (lf 42334217805837) (lf 42334217805837)) (node (lf 10846928735012479320070) (lf 1103472077786349576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564335815) (lf 5682272796012252938260) (lf 14564335815) (lf 14564335815)) (lf 2023635)) (node (node (lf 5570207763) (lf 1008889886931681304) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 1103503964831989786) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 909828289865531414) (lf 7449731143) (lf 7449731143)) (lf 3326229)) (node (node (lf 13745439023113) (lf 819754096281436212) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 1103496270666399806) (lf 34638307581975) (lf 34638307581975)) (node (lf 4353854988144777773078) (lf 7969759141945038684196) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211615))) (node (node (node (lf 1409392645) (lf 981884783653765174) (lf 1409392645) (lf 1409392645)) (node (lf 35736342749209) (lf 954875276960628812) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695665) (lf 6124985642184786214924) (lf 141300197695665) (lf 141300197695665)) (lf 55531981545509)) (node (node (lf 7527046286980775231620) (lf 702645111598841880) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515687) (lf 1103472078054785036) (lf 1515687) (lf 1515687)) (node (lf 972891882010476680) (lf 891794094777696276) (lf 972891882010476680) (lf 972891882010476680)) (lf 7986798679)) (node (node (lf 29139004497941) (lf 7822239228152575868956) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 1103475378200330276) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192721) (lf 101165404782618) (lf 62128917192721) (lf 62128917192721)) (lf 3326241)) (node (node (lf 119307280507017) (lf 1008905280094470196) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 1103503968455868496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987498008) (lf 891813892429758502) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 810731505138958360))) (node (node (node (lf 1105927) (lf 105562176946240) (lf 1105927) (lf 1105927)) (node (lf 2617548835) (lf 981901275053113428) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 7010438364923710062604) (lf 14161600707) (lf 14161600707)) (lf 15235375275)) (node (node (lf 1302667) (lf 7084369463003828371480) (lf 1302667) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 1103478675661520916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 999900282278887444) (lf 14698504387) (lf 14698504387)) (lf 7382745150)) (node (node (lf 99516071190661) (lf 954848890963263516) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 1103490771497566246) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 972868784883023904) (lf 6107619411) (lf 6107619411)) (lf 3244337)) (node (node (lf 85232590957989897410068490) (lf 918834386387435574) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 675614713043927048) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 8191210149419573297200) (lf 120410684874907) (lf 120410684874907)) (lf 774704907143184412)))) (node (node (node (node (lf 155659) (lf 1008900880973791243) (lf 155659) (lf 155659)) (node (lf 17594132414476) (lf 864793391090106426) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362592303) (lf 936823494652723208) (lf 4362592303) (lf 4362592303)) (node (lf 123160269373598) (lf 999913478834339920) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 1138699) (lf 9060532310) (lf 1138699) (lf 1138699)) (node (lf 10773348927599370608644) (lf 123152819322976) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 56630687883331) (lf 828753600296828940) (lf 56630687883331) (lf 56630687883331)) (lf 974947)) (node (node (lf 5436219409) (lf 954846691403137048) (lf 5436219409) (lf 5436219409)) (node (lf 24741830492172) (lf 1103503964563554326) (lf 24741830492172) (lf 24741830492172)) (node (lf 1062963875027697804) (lf 1071939182068498454) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3293453)) (node (node (lf 84023517546408279848181766) (lf 864785694508711980) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 29140480991253) (lf 1103512762401538096) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 936857579513495584) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3342667))) (node (node (node (lf 1204363) (lf 98963563118603) (lf 1204363) (lf 1204363)) (node (lf 6375596059) (lf 981890277923536960) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 936849886690279432) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345441489) (lf 8191291225207982391364) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95117487743109) (lf 8053882891) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419427) (lf 134702523547656) (lf 11745419427) (lf 11745419427)) (node (lf 14564253833) (lf 7674521155976508391444) (lf 14564253833) (lf 14564253833)) (lf 1728691)) (node (node (lf 10403094675) (lf 83570937692184) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 134701583253536) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1071957876451164182) (lf 14966989007) (lf 14966989007)) (lf 3277079)) (node (node (lf 48929945346057) (lf 864790092555223092) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957911) (lf 1103490773510832196) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 909828290805055524) (lf 53332287348821) (lf 53332287348821)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 100063611633675) (lf 4630683653) (lf 4630683653)) (node (lf 35736342732817) (lf 981896877006602316) (lf 35736342732817) (lf 35736342732817)) (node (lf 140750441922736) (lf 7010429357724455305228) (lf 140750441922736) (lf 140750441922736)) (lf 6778552356)) (node (node (lf 253963) (lf 6715389545532692463640) (lf 253963) (lf 253963)) (node (lf 1450149) (lf 1103486371706159116) (lf 1450149) (lf 1450149)) (node (lf 99739700883462732043010058) (lf 999880487445200916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121139288)) (node (node (lf 46732801187861) (lf 8043618171436002656284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1103489671851704356) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771728) (lf 828752501724708890) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3162407)) (node (node (lf 828746454143238280) (lf 98964100481076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 5460866824533992112136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 999900283486847014) (lf 14564368537) (lf 14564368537)) (lf 954846692946640920))) (node (node (node (lf 581639) (lf 112158239719435) (lf 581639) (lf 581639)) (node (lf 3422871587) (lf 1008922872817385556) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 6051225687487578062860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 129757540335786)) (node (node (lf 1433735) (lf 819738701910687768) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 1103490770289606676) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 8191291198819703324692) (lf 44535388921869) (lf 44535388921869)) (lf 3187075)) (node (node (lf 117108525670533) (lf 8265123215508996046876) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 1103503965637296166) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 107764488110112) (lf 14698569923) (lf 14698569923)) (lf 3309887)) (node (node (lf 120407060603027) (lf 8265096208204882935862) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820228122) (lf 828744803935240200) (lf 34088820228122) (lf 34088820228122)) (node (lf 120410617757850) (lf 936853188446388286) (lf 120410617757850) (lf 120410617757850)) (lf 837755301926486044)))) (node (node (node (node (lf 548883) (lf 94567329103916) (lf 548883) (lf 548883)) (node (lf 86321998758028) (lf 1008908577555529786) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228309039) (lf 6272631650169745866760) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1071978769453793374) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 1008926169741606923) (lf 614411) (lf 614411)) (node (lf 12148121765) (lf 8053899364) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504854511622) (lf 882806691430170636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 811059)) (node (node (lf 11879456905) (lf 83569595301912) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 1103473178505953306) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 8191102048734865047574) (lf 5436465227) (lf 5436465227)) (lf 3244303)) (node (node (lf 100615985488019) (lf 954857687056285740) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557064724) (lf 134703731900490) (lf 3557064724) (lf 3557064724)) (node (lf 52232775721031) (lf 999910174259494944) (lf 52232775721031) (lf 52232775721031)) (lf 3260753))) (node (node (node (lf 1597587) (lf 98965375615028) (lf 1597587) (lf 1597587)) (node (lf 10671579287) (lf 981890279936835648) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 7674701293364533772296) (lf 35738356162593) (lf 35738356162593)) (lf 140752589668560)) (node (node (lf 95118293049477) (lf 9329115238) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637157) (lf 1103492968507588616) (lf 11879637157) (lf 11879637157)) (node (lf 14027366537) (lf 6272586620770541846548) (lf 14027366537) (lf 14027366537)) (lf 2023543)) (node (node (lf 12013723795) (lf 774704905868115996) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 134703328296992) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8191210135125922136086) (lf 16040714443) (lf 16040714443)) (lf 3195163)) (node (node (lf 48930482233353) (lf 954862083894837300) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107859607) (lf 1103512763743715396) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 7231979450987862016036) (lf 53332287348761) (lf 53332287348761)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 1008908580172857402) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293649) (lf 112158240014412) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 7674512144379207122956) (lf 5033730115) (lf 5033730115)) (lf 531485236082262086)) (node (node (lf 647199) (lf 8043555118842196099096) (lf 647199) (lf 647199)) (node (lf 12416589961) (lf 1103496267310956556) (lf 12416589961) (lf 12416589961)) (node (lf 113813212455107) (lf 7305649324896429572116) (lf 113813212455107) (lf 113813212455107)) (lf 2105589)) (node (node (lf 99516071190675) (lf 864776897073512476) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 1103500666968145956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 909828290133966874) (lf 15101206733) (lf 15101206733)) (lf 3309863)) (node (node (lf 972878684850651272) (lf 837769593094619190) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526455) (lf 5534689829625983565832) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905947) (lf 8191210143922015158310) (lf 52232909905947) (lf 52232909905947)) (lf 83571944226840))) (node (node (node (lf 1630343) (lf 1008922873824018516) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 116556286525524) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918561476612) (lf 747674506507845644) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15906480301)) (node (node (lf 1695919) (lf 837753099346460696) (lf 1695919) (lf 1695919)) (node (lf 12550774955) (lf 1103503964429336596) (lf 12550774955) (lf 12550774955)) (node (lf 43985633099788) (lf 828747003898052630) (lf 43985633099788) (lf 43985633099788)) (lf 3318163)) (node (node (lf 7822122132367603810436) (lf 1008892086491807772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 1103496269324222506) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 118759604551712) (lf 48933972369477) (lf 48933972369477)) (lf 3227973)) (node (node (lf 120409073868947) (lf 100063611895862) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 7969669054559328321544) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 909834889216999492) (lf 53332690034767) (lf 53332690034767)) (lf 85771235917852)))) (node (node (node (node (lf 1138821) (lf 918833285130780683) (lf 1138821) (lf 1138821)) (node (lf 10537304204) (lf 1008908579166224442) (lf 10537304204) (lf 10537304204)) (node (lf 106115691405471) (lf 828753600028393480) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 8781532989073698357310) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1663115) (lf 123152013983755) (lf 1663115) (lf 1663115)) (node (lf 810742502000967812) (lf 1103463281693196296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027382981) (lf 999900281742016524) (lf 14027382981) (lf 14027382981)) (lf 2007267)) (node (node (lf 1204243) (lf 8265123213309972791320) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907596) (lf 1103489671180615706) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 8191147084731138834454) (lf 5302214727) (lf 5302214727)) (lf 3178773)) (node (node (lf 819742003801809030) (lf 1008900882584829996) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098979476296319124) (lf 134706147819630) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 47834326425623) (lf 999917870841004064) (lf 47834326425623) (lf 47834326425623)) (lf 3227993))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 872488965) (lf 872488965)) (node (lf 14966579351) (lf 105561170149440) (lf 14966579351) (lf 14966579351)) (node (lf 4362469408) (lf 5534689831825006821388) (lf 4362469408) (lf 4362469408)) (lf 6778806339)) (node (node (lf 6346382602072256233604) (lf 6346382606463792283672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589991) (lf 1103512759717183496) (lf 12416589991) (lf 12416589991)) (node (lf 1777873) (lf 765693303332274196) (lf 1777873) (lf 1777873)) (lf 8121147447)) (node (node (lf 1220629) (lf 810733702350274588) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 134704670638112) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 738675003700281370) (lf 1712209) (lf 1712209)) (lf 3178785)) (node (node (lf 84122774184073) (lf 1008905279020646452) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 1103503967784779846) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 828759099599880230) (lf 66526426865689) (lf 66526426865689)) (lf 702645114081869848))) (node (node (node (lf 11074183301) (lf 102262634921995) (lf 11074183301) (lf 11074183301)) (node (lf 87046201075363972919820304) (lf 116555078352980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 5682272791614206427148) (lf 13624713411) (lf 13624713411)) (lf 15906660555)) (node (node (lf 1187975) (lf 810731502655930392) (lf 1187975) (lf 1187975)) (node (lf 828759099600830600) (lf 1103464382010146836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980291) (lf 828755799856988180) (lf 13758980291) (lf 13758980291)) (lf 7449862207)) (node (node (lf 117110136283283) (lf 8265096193911231774748) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 1103478676869480486) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 101166075904032) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244331)) (node (node (lf 50031738707987) (lf 8265006136212335362102) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288703129) (lf 7674512142180183867400) (lf 106115288703129) (lf 106115288703129)) (node (lf 51683154018330) (lf 972878685991010346) (lf 51683154018330) (lf 51683154018330)) (lf 83570936971271))) (node (node (node (lf 1188959098322862084) (lf 116557293224020) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351717) (lf 123153356161110) (lf 1351717) (lf 1351717)) (node (lf 14295802051) (lf 891789696731185164) (lf 14295802051) (lf 14295802051)) (lf 7449927759)) (node (node (lf 2214731789) (lf 864774698050256920) (lf 2214731789) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 1103473178237517846) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 747680004065984534) (lf 114912724082829) (lf 114912724082829)) (lf 3227913)) (node (node (lf 7822230220957885309060) (lf 85769960947740) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 134702523875376) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547348) (lf 909831583300042784) (lf 48384216547348) (lf 48384216547348)) (lf 3211591)) (node (node (lf 8043618171440365453450) (lf 100063075139638) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155389082) (lf 6125012661583527231496) (lf 104466155389082) (lf 104466155389082)) (node (lf 6376087639) (lf 909835988728627270) (lf 6376087639) (lf 6376087639)) (lf 85771236081692))))) (node (node (node (node (node (lf 286725) (lf 954857688331354156) (lf 286725) (lf 286725)) (node (lf 15944730714125) (lf 8265006138411358617658) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 101164196823048) (lf 4362592315) (lf 4362592315)) (node (lf 123710025195679) (lf 999910180299456586) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 10268844169) (lf 123154362794070) (lf 10268844169) (lf 10268844169)) (node (lf 10773132750418740527108) (lf 119854821310554) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 828752500785184780) (lf 117111747289221) (lf 117111747289221)) (lf 7584202800)) (node (node (lf 5435957257) (lf 8265096191712208519192) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 1103492969447112726) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 936831191234117654) (lf 130305886822541) (lf 130305886822541)) (lf 3195149)) (node (node (lf 47832447049751) (lf 7822239236948668891180) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 1103496269726875696) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 936856480001851424) (lf 119311307415701) (lf 119311307415701)) (lf 3162443))) (node (node (node (lf 1204359) (lf 981883680853491723) (lf 1204359) (lf 1204359)) (node (lf 6375612447) (lf 918839885153534016) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 855785093397463048) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025179345) (lf 8191327250706466537534) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 80999653353768227677749252) (lf 7517011979) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144907794593103878) (lf 1103473177297993736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712327) (lf 675621310113693716) (lf 1712327) (lf 1712327)) (lf 2023603)) (node (node (lf 1812127763) (lf 1008889887468552216) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 1103512760925143066) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 936849887629803542) (lf 7449862223) (lf 7449862223)) (lf 3162391)) (node (node (lf 48929945346069) (lf 837768494790950964) (lf 48929945346069) (lf 48929945346069)) (node (lf 65425170161703) (lf 1103500668712976446) (lf 65425170161703) (lf 65425170161703)) (node (lf 4353827965996922093590) (lf 7010555471708161441828) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3244383))) (node (node (node (lf 2483134469) (lf 1008906381418037302) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293663) (lf 8043735291414593568844) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624272048) (lf 6272559594774731063308) (lf 106115624272048) (lf 106115624272048)) (lf 6778798148)) (node (node (lf 253969) (lf 702645112269930520) (lf 253969) (lf 253969)) (node (lf 1368201) (lf 1103473177566429196) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 909808493555613716) (lf 1663051) (lf 1663051)) (lf 7986798647)) (node (node (lf 46731190542357) (lf 8043600157037493141532) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 1103478676735262756) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 855768595756744730) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3195173)) (node (node (lf 119309428007063) (lf 1008905280631341108) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 1103503968992739416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987481624) (lf 909828290939273254) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 819738704125280280))) (node (node (node (lf 73735) (lf 105561169854475) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 1008922871475208276) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 7305586270103599759372) (lf 15235342531) (lf 15235342531)) (lf 130857723248842)) (node (node (lf 1433739) (lf 7822239225953552613400) (lf 1433739) (lf 1433739)) (node (lf 10994466657705893576714) (lf 134702523645972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 8191210134026410508308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17248821441)) (node (node (lf 117108257235077) (lf 981870486714236956) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460881) (lf 1103492970520854566) (lf 12953460881) (lf 12953460881)) (node (lf 14698586323) (lf 999890383049900064) (lf 14698586323) (lf 14698586323)) (lf 3260721)) (node (node (lf 102815008792731) (lf 918834387595395126) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 6051207670890045292552) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 8191327243009885143088) (lf 122060489244874) (lf 122060489244874)) (lf 810733703893778460)))) (node (node (node (node (lf 286731) (lf 94565516541963) (lf 286731) (lf 286731)) (node (lf 15944663597068) (lf 918836586618650682) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362592287) (lf 972852292208558088) (lf 4362592287) (lf 4362592287)) (node (lf 1008928926708908190) (lf 1071971072872398928) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 106507) (lf 9060679766) (lf 106507) (lf 106507)) (node (lf 11611185315) (lf 123153356193888) (lf 11611185315) (lf 11611185315)) (node (lf 56630687948871) (lf 7969759128750899150860) (lf 56630687948871) (lf 56630687948871)) (lf 974931)) (node (node (lf 9731940489) (lf 954846691940007960) (lf 9731940489) (lf 9731940489)) (node (lf 26391299260428) (lf 1103512760656707606) (lf 26391299260428) (lf 26391299260428)) (node (lf 1062962225558880396) (lf 828752501456273430) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3326221)) (node (node (lf 84023517546408279781031942) (lf 918828890037256236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557179428) (lf 134702926594110) (lf 3557179428) (lf 3557179428)) (node (lf 1098995421161226388) (lf 972886377069330464) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178833))) (node (node (node (lf 1335435) (lf 98964099989511) (lf 1335435) (lf 1335435)) (node (lf 4228112407) (lf 105561170034752) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 972878683709308936) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564909264) (lf 8191327254005001420868) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95118293082253) (lf 9329115236) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282290339) (lf 1103486371437723656) (lf 12282290339) (lf 12282290339)) (node (lf 1630345) (lf 7969669061156398088212) (lf 1630345) (lf 1630345)) (lf 1108019663920054450)) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 134701985955872) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 7305766419586253045782) (lf 16040730831) (lf 16040730831)) (lf 3293463)) (node (node (lf 18143619751945) (lf 918833288083767348) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 1103492972534120516) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 936849888569327652) (lf 66526426882133) (lf 66526426882133)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 100064887242806) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293661) (lf 1008918474770874444) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441873584) (lf 7231790286609372577804) (lf 140750441873584) (lf 140750441873584)) (lf 56631493189671)) (node (node (lf 385035) (lf 6862963498122637312024) (lf 385035) (lf 385035)) (node (lf 12416491657) (lf 1103489670241091596) (lf 12416491657) (lf 12416491657)) (node (lf 12175202411205714526218) (lf 6125057704176870785044) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 991350)) (node (node (lf 83417800140907063963435012) (lf 837755300651417628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446959) (lf 1103490771363348516) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448525) (lf 7010501423015074758682) (lf 14027448525) (lf 14027448525)) (lf 3211559)) (node (node (lf 972861642219094152) (lf 7822257256844736544822) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 6051162634893771505672) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272217) (lf 1071957877524906022) (lf 15101272217) (lf 15101272217)) (lf 83571944112152))) (node (node (node (lf 1122439) (lf 112159515148364) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 116555749556308) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 6272586616372495335436) (lf 1613893) (lf 1613893)) (lf 130857051963562)) (node (node (lf 1695879) (lf 819738702581776408) (lf 1695879) (lf 1695879)) (node (lf 11745468587) (lf 1103492969312894996) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 8191327227616722354196) (lf 42336231399437) (lf 42336231399437)) (lf 3195139)) (node (node (lf 117110136348821) (lf 981870488190664732) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 1103512761730449446) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 108863999754272) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 120409073885339) (lf 954863183406465078) (lf 120409073885339) (lf 120409073885339)) (node (lf 32438948806682) (lf 7010438362724686807048) (lf 32438948806682) (lf 32438948806682)) (node (lf 999919527894007962) (lf 972881985465417790) (lf 999919527894007962) (lf 999919527894007962)) (lf 954848891969896476)))) (node (node (node (node (lf 548899) (lf 819754097288069172) (lf 548899) (lf 548899)) (node (lf 10537353364) (lf 102262635151418) (lf 10537353364) (lf 10537353364)) (node (lf 96111964126363120197550110) (lf 6493992579054663139336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 7305793463174249873470) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155211) (lf 119855828107354) (lf 1155211) (lf 1155211)) (node (lf 11611185285) (lf 8053981284) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 909828289194442764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 679987)) (node (node (lf 14026940553) (lf 83569729519640) (lf 14026940553) (lf 14026940553)) (node (lf 130303739076749) (lf 1103478676064174106) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 8191120063133374562326) (lf 5436465223) (lf 5436465223)) (lf 3260687)) (node (node (lf 6715326495144419672198) (lf 981879282807259180) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 134704134553680) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1071967769371164704) (lf 52232775720983) (lf 52232775720983)) (lf 3293521))) (node (node (node (lf 1597603) (lf 837769595577647158) (lf 1597603) (lf 1597603)) (node (lf 12819095707) (lf 1008911876358930496) (lf 12819095707) (lf 12819095707)) (node (lf 4362584112) (lf 8191210127429340741640) (lf 4362584112) (lf 4362584112)) (lf 140752589619408)) (node (node (lf 112710479093893) (lf 9060679792) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508069) (lf 1103496267042521096) (lf 12416508069) (lf 12416508069)) (node (lf 1777861) (lf 6493947549655459119124) (lf 1777861) (lf 1777861)) (lf 991351)) (node (node (lf 14161207443) (lf 7822230220953321111580) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 134703462531104) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 8191237156723686408214) (lf 14966972615) (lf 14966972615)) (lf 3244315)) (node (node (lf 396334361072549908) (lf 954862084565925940) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 135802102669463) (lf 1103492972668338246) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882073) (lf 7969849213937586257956) (lf 66526426882073) (lf 66526426882073)) (lf 9329115143))) (node (node (node (lf 10000375941) (lf 1008908580441292858) (lf 10000375941) (lf 10000375941)) (node (lf 87045020344130017658339344) (lf 981901273039814740) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 7969660049559096819724) (lf 5033746499) (lf 5033746499)) (lf 531485236082262054)) (node (node (lf 647215) (lf 8264916047727113371672) (lf 647215) (lf 647215)) (node (lf 1515697) (lf 1103500665357533196) (lf 1515697) (lf 1515697)) (node (lf 120410416455883) (lf 7969732111551181389844) (lf 120410416455883) (lf 120410416455883)) (lf 2105581)) (node (node (lf 117108257235091) (lf 864776898415689756) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126800) (lf 1103503965503078436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432081) (lf 972878684917268506) (lf 14027432081) (lf 14027432081)) (lf 3326247)) (node (node (lf 1269787) (lf 837769594302578742) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 666607513789169672) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 8191327237512327004198) (lf 52232909840411) (lf 52232909840411)) (lf 83569594793995))) (node (node (node (lf 1122313) (lf 1008922871206674443) (lf 1122313) (lf 1122313)) (node (lf 12013887651) (lf 119854821228630) (lf 12013887651) (lf 12013887651)) (node (lf 11953940561512599404548) (lf 765688905285763084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1957999)) (node (node (lf 7600842271574581133446) (lf 837753101628162072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816082649251) (lf 1103512760522489876) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336164282380) (lf 7010456384819777716246) (lf 42336164282380) (lf 42336164282380)) (lf 3350935)) (node (node (lf 7822230220957885309074) (lf 85768752889884) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691405347) (lf 1103500667370799146) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 122058139484192) (lf 48933972369429) (lf 48933972369429)) (lf 3260741)) (node (node (lf 6862900449933387776138) (lf 981884782378696758) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 8191029983444245594120) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338139) (lf 936856486981271620) (lf 6510338139) (lf 6510338139)) (lf 85769960259591)))) (node (node (node (node (lf 1204357) (lf 954862086109429812) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 102262635266106) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 7674593206973476683784) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332622901328) (lf 7969885257028256448574) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1155085) (lf 123153356161031) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 1103464381204840456) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 7231979437793722482700) (lf 14564253893) (lf 14564253893)) (lf 2007251)) (node (node (lf 1543675923) (lf 981868289704280088) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 1103490770692259866) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 855785094336987158) (lf 6375989323) (lf 6375989323)) (lf 3195157)) (node (node (lf 819742003734659206) (lf 94566053871660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098977826827436180) (lf 1103489673596534846) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 1071975465952673824) (lf 52232641372183) (lf 52232641372183)) (lf 3277145))) (node (node (node (lf 1409359877) (lf 954863185889493046) (lf 1409359877) (lf 1409359877)) (node (lf 14966841503) (lf 105560633294912) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 5682263784414951669772) (lf 106115691389105) (lf 106115691389105)) (lf 6913024035)) (node (node (lf 7526974222789667537028) (lf 7822122132363240767512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879637129) (lf 1103463281961631756) (lf 11879637129) (lf 11879637129)) (node (lf 14564335753) (lf 101165002129428) (lf 14564335753) (lf 14564335753)) (lf 974951)) (node (node (lf 46730922074131) (lf 810733702887145500) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 134705073340448) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434573) (lf 747682203089240090) (lf 62127843434573) (lf 62127843434573)) (lf 3211553)) (node (node (lf 101715094462613) (lf 98964100268084) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322663) (lf 1103512763877933126) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769369) (lf 7010555472807673069606) (lf 66526963769369) (lf 66526963769369)) (lf 774702707851493400))) (node (node (node (lf 13221666949) (lf 102263910498362) (lf 13221666949) (lf 13221666949)) (node (lf 87046201075363972919787536) (lf 116555749441620) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 675616912067182604) (lf 14161584323) (lf 14161584323)) (lf 15906463915)) (node (node (lf 1302673) (lf 810731503327019032) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 134700106776596) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 855785094202769428) (lf 14698520779) (lf 14698520779)) (lf 7919747166)) (node (node (lf 86321931657349) (lf 954848889621086236) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 134702523793446) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 101166210138144) (lf 1728595) (lf 1728595)) (lf 3309867)) (node (node (lf 85231410240267290920763402) (lf 864791190724673590) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 7969660047360073564168) (lf 12416622745) (lf 12416622745)) (node (lf 50033282596890) (lf 8191210146121038413866) (lf 50033282596890) (lf 50033282596890)) (lf 83571944390680))) (node (node (node (lf 1188963496369373188) (lf 116556286296075) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 29140078338083) (lf 8053882966) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 909804095509102604) (lf 117111747289283) (lf 117111747289283)) (lf 7449927727)) (node (node (lf 3288473613) (lf 864774698855563288) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 1103478675795738646) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 101165136347158) (lf 112713566560397) (lf 112713566560397)) (lf 3260681)) (node (node (lf 1237015) (lf 7084360466799689891884) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1103486374122078256) (lf 12148170899) (lf 12148170899)) (node (lf 46734747664404) (lf 936853181466918944) (lf 46734747664404) (lf 46734747664404)) (lf 3227975)) (node (node (lf 8043618172539877081226) (lf 100063612010550) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 7010456377123196321800) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376054863) (lf 972886383511928902) (lf 6376054863) (lf 6376054863)) (lf 810742500255236140))))))
set_option maxRecDepth 524288 in
private def p34047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7da0fec09903f93d060df8f409cd31acc7344e3980e638e27d9c34b1e311d663ac82e69f631b1c34c4faf836a09627d6c1a11f4d01e679f80789f570244090820303bd020630e80809f53190401c4fa78256066e038819a833b01c40ce47638652042421a83548eb71d8c3ad4fa584563ce479882569f4719d42844f39845601ac1d28f38893701d424d4fa181c618427cfc67306391db63d5876c8f1b1dbc3c647338f661cca7cec08f01fe0c1c02380a69f37047c0d181889f3300d42444f97813208e47c64f95825a00e27c9c36f0d313b2e01b84888e2f3b2c30142a780d60a9a06cc71701b13e4603583a51dcd3e3e2e786369f1b04647c5c52d01ed252e49980aa92832504205894a9f130d8407b47238f5e1c8a7c3c6830a913e1621a82569f07024c7844f818ef61be27bfc7350ef93df61ec83c49ef73cc412f4f7988ae134a773cee701b13b0e1968ec29eef04647764f758efa1e263da87889ddb026c19c80f68e23019c06c87110f661be403e80071d891dfe06c8eed03151c5606c87110e2a1ecc3d886f90efe01ec00484909edf036438887150f661ec437c877f1ede12427b9c3bd08613dc6039833b01ed02060408f0d04bd3da611580911ed13dbe004807c9edb0e943aa4f6b8a76184a7b4c1271ecf0e947844f65807a02aa3aec6fd0eb93bde28a80671ded3d8e03384928e371c6c06c4f6180ce06a40c54e5d8c3639727afc6fd0f253cce0d48f329ebb1c4406c4f5b81b21c443d986f900f93b1676282a69e9f019c7a74f598dfa1d927abcebf01013d560d48f5382063d4603380809e9f010403c4f4d8352040c19387549e97019c7714ef3886a0d6a76ac61b0a991d560338ef30f561d541528013000e3b52779c0670e021cbc7794ee79dce0aa23a9c0d90ea6097a7a4c72b0e6d3b6600c80d91db21bba3afc7ab0ebd3d1e0958f4580e208f40cc47758f621dd27a1c26f06393d060958f148f0b1dbc3c2493392660362389c71301b13b6e1f380d91db6077a72ec0d90a9a39743884f3f9e1a095a79ec06701f6029c03d8f3b8dfa1c2279cc12703113cde2b285f30bb50b9604982e49e6b101c21b4f3380ce040c111825703123cc639587409e5f1e643b7870e9e0b025c08883151e093cb62b185bd0af91c6638c80d89ce70dbc1c847598eb239cc1aa43ef86de0fba795c3d508913ca63608f278bf21b8a792c23708613c8e16684489e430b141e64f1f813e087278ec37508260faa38fc71f0f6a1bea78dc36f07d53ad675a899a9e3314bc07b4f178a76183a3a6c10f0e993aee06f80e51d753c56038823b0762065a789c36f071d3c463d987589e1f09ac32982aa8ea31ec43a84f0d8e821bf63d886fc9e1706a412b4f0980d20364776818e9e0f03cc21847078f6a1c1a782c05901793be63a78eeb8f6a1d6a773ceeb0ea125de0358ef892671c443d987048e9b025c02880bc8def24cc49d828312ed1bd63c280d90dee1c6a376c74d0eaa1bb437a86f90f063b9a781c71501b13b9e773807c9e03036424987151dff1ec43bf4efd80e20ec40ce4efb8eaa1eac3c14ef984d60a9a77bc45709253bd622b859f092d3bce03c800503113bc605383550e0e1d8e3da87629ddf027429480f69dd33ba406c472b8f621caa776c72b1dd71ec438a4ee98e2e39ac0c447698dea1da2773c00909251c9e3d987269dcb01a4020810303523b8e03c8ebf81b23afc37c47398f5e1ce2768ced10e993b8611481889dbf1ecc3a647358f6a1cd23bdc7b30ef53b760f080d91db71cd476cc7b50e253b5e39e82588ea73afc39e41fb813207ea396c72d0f5e1d4a76ac18900f23b4e3938ed18f661be2767c73f1d9b1ed438f4ecb8d821b82764c6f50ea93b1e08582569d8b1d5406c86f50e3107fe04c81fe9d8709ac15241ff826607fa760c35501b21d8475fc7b30e213af6166844e9d77015c05e4eb981be03842184eb78b561b3275ac5fd13313ace35f86e09d6302640ff4eaf8a6e184a756c6b90d9d10ae35b86e0885310ac07884289d571ac424085889d530d9c2274085810a074a753c24b0c413a9605885109d471ae43664ea183b2082a74fc6b70dc53a663598e989d3b0d3421b46d18b661b4274dc5610af93a661bc839c9d2f094c3104e959cca00e2749c6c10dc53a462b285da9d1f093c21c4e8d8d861b8a745c6b106f605a41ce4e8981620862743c6c90b6a3a160c185a49d071a7436d4e8186860bf273fc4df0a1139f6361840b075139ee2b0857a9caf118c72b4e798d660f6c1cd4e77825605ca73ac74d1ce71ecc3b04e7181be038c3054e6f8a6e08f43054e6d8f0239ae3d7872c9cd30dec1cd4e6781d203bc01c4e6584e209cc3574e638a7603da674ccef1962166467447a38f661e8a730c12b02e9397e2a3877b1cbb1ecc3c74e5b82aa0a4c01c4e59867e1a0272bc09d0a62139a315c62b0db5395637386da8c1b027422e8e548c13183407986089cab13ec29484e69ca71af42df86d09ca309d417e4e4f8cea1b6a726c6ad0d4a08d411b83c68aa7154c2ad80f69c971adc3674e498d7616dc3684e47827607e253dce4714d616bc53d4e478b6616e452f4e458d7a1b42721c5690ad600e2720c691071d38fe1a8868a9c7b0dd420183e89c7738ac71086531ba938e613a8341056538de2f98e358aca1762719c3510611) (ReplayFast.packedGroup 6 0x3fa60268fe8a20b026c1a180f6a20719c43345101820a01ea87fc5790b811c7e2bc871f00f543f608f8127187d1c7e38f8150a1f704e475850f98dde1bea3bfc0690efd43de03080388eb70c941aa875b05c943d6192826706020b9a879c68306b543c611a8133033d43be11b83f50686109a876c3f51d0113e605284f8a1d7044406050e988320e041fc50e788263a32872c33d08614386870844ea1c714ec72c50e1a02e18da2f7c4e50bdd437e2b085ad0af9437631d8698a1b718ec32450d982c20e7286bc295073543560b483dd073905f609681f682ef05f400f81769167392c45950d389021642868c091012a1772867c5671d5543361a1842ea197159c2c450c982261572863c6370c66113c80b844aa18b023c04990c385060c32860c113018142fe2b3858aa17b0dec1ff50bb8ace163a85cc37b073d42de05d821ca16b16e436650b38d6e3ada858c08b03a90eae1b6840b075542be17a83fea15b16bc2be50ab89be179a854c46f0b11429e0f785e88bbb17dc2ee50a58d6e1b32851c343085942862be868f0d99427e0b6858ea13b159c2f3509b82de0e7a84cc1630b15425e1a8830aa12b053410750938b5e1b32848c3e1089d423e17a8668a11b072c10b508b8d761b32844c6b10db5421e17a83f8a10b0254047907ea1071ad4366508186c6112283fc54309e941f6048808f049e083283dc5630bbd3c961a183f51e4941e603587831dfe3b24781800f054d41de04a85210f5141d674480f7012e0862839c05b017d41c6383877ca0df124c836cf8100f941ae034859f1dea39b40c7476d8412029a20bc329086a1c643b68416a0d3010c24990679f0201ea832c051017d418e11a813303ed418633a850e9c8f1784723505f8b9e18c2804c0a72012096282ec13906f607da82dc1bf032d416621a822500f1415e1ec819ea0ab08bc1d281888ebb0414196826b0eb9414e24484b70b1541460fb81fb0276179a827c6f900f9413611d8198a097010403e4fa98c863ea2824c5d30c15411e2968610a08b00d424d50438ba6184a232c46708ca1aba76dc093065e3b6a79cc3a51e721cb41525041825606f40cc4c2b85b230aa81fc4450db540f62f98258a07709947a790399da20a9281bc379073540d628c87a8a06701c411d80f6a06300f4278902f80f640b679d80a8a0571e642a65029837e05ca813c23d032d4096338866ca04703ec01e807aa0430cc4781501f87ce0cbc3998f11203e004c175501f87ce08ac0ef501d885a10bc80dc38107fd406620e80f6a02f0cf411f8f8ca02b08fc731501382ea05f4097839aa02318742a3500f88a61242806c12b033d3ece11d80711f65402e12c80a920131c1c39f5007807a081403c50058a763f9a801c5370935398e1a58e62a0033d447af85469fff08ec7b44ffd8c3a3d447fdcf0d04b13fe627880a89fef187412c4ff5831639ac00c4ff386de0fa27f8c4410db53fbe1ba83ea9e6318642cb82591e62062a7f6c59f031d3b5e3d48ed69fd700cc14e4fe98af205427f3c34b0d013f960c58f4903c13f8e22d849a9fc30f94213475d860600f43ae4fdf80fa3b447614fdd8dfa01f27edc6b307c53f66789814e9faf114c2494fd58ce60c6a7e9c23b1fa304ac0cb4fcf8f1e151a7e6c6710db53f2e0198135073a0a727e4c40108713f1e1f28433084d3f1637e8f509f871bf403d4fc18442080c01f80789f7f044c28180c09f7b1104214475d85ce1d7403d475981260c0413387589f771d7403e446188c2117c3574fb9845a1ea27dbc07b1da63b827dac34b085d3e6e1b6838e9ef30c9c778c0ff008e0c1c7784f69825606621e5c1a91dc10f0e1e186a707953d9617f84e901813d8e1548efb9df6124a040c06701011d6619287589de3023c778494b811e252a762c06b1d893b9e0358ee68ddb01b43764ee584463b9272dc1651cb53d8608385469dab146476a4ef386523bca7aec0951ef13d361998f689e1f01b47874ef58a3e3bd279ec08f1e791ed61118f9a8f67088c7b047b184463d323d7c5171ec51eb60478f6480fb019c03e407f80ce01fa03dc06700f5077e04881de854b01ac15240ab811e02aa173c09305cd078604881e083cb02440f2449380da124a053c08f014d133e04a84ce892301b4248449780da125a24ac06d0929078e04881e2855701ac15542a980d60aa20c7c069031d062e034818a831b01a40c6418980d20622266c0950999134604a84d08153023c05447ab8a8613ca175c09305d5134e04a84d285d3024c17446f18f621bc23cec7b10f391d263d887488e431ec439047a98f663d72375c7b30dd51e1e3d987868edf1dbc3d647a18ede1e823ccc76f0f311de63b787788e971eac3a5479f8f5e1ea23b9c7af0f3d1d0e3d787428ddf1ed437747478f6a1dca379c7b50e8d006637980188de31bc400c46ef8dde0062375c6eb003101e6081806700f13b0e0358ec29dc3049c0348ee09f5708847d54e8181363a02273c09d09cd031604b80c48183025c060439f8d660e7a159c07305650bf604d82fc9ca3026c728458b8d62162a0cbc071032d067e038819e817f025c05f40bd812e02f2061c0970185066603881988b231ac42c8458d8d6216322c4c6b10b11163e358858e873b1acc1ce43a18d660e821cdc6b30735391e04c8e4683f302640fc41f78132)) (q (ReplayFast.packedGroup 6 0x45cc5ed807100de45d60d18beca2e701c4655806f180d32ae8b981a9035e32aa8b9ccbf034a33fa8b8c2ab0e5a063a5eecbf303462f728b7c1a91aed2f86038806f17ee30440d18be0a2db102c7464cad83de085a3f7c1a9035e32b23f3c7e70fdd45ae03a807100de348c61481a91add45a6039807106f20f228b3c6c521b9459637f87810922002403d5163864e3b12376c6ed054d45861c083faa2bf08d40e28198a2bb09948adc335054d451624980d7054d3f762a38fdd0f25424e28a84eb099a11d43ba878a9ee70d1c7b9500789fe3e6622e84e69ca70cac07f8f029b5b17847584da78bae07926d1c229024e063a235c46b0d5d353606e80db08ba017c01c4d438bc6395a69ec32d055532d609b819e993f084c0be4c87843208740968eb0903f0f5422547ef8f761f340a687c28fcf207c3f3814b0fdd207e0a38145103d31be0ec85da91770294108488587a63a62439c649108f1a3436748458432085c02b80c09087137c287483f8c76191a41bc6d709b2143240cc37f02ba0e7a3e0c5f70bb11ef633a80bb06391ede00f8f988997102c21c43198b9642fa171c34d0d0d0b86017809701360d8c14a831883bb0a541d0402f805e20dc42f41db86ea0fa2051c14722a900be01791490f821ef43ec88150ffa1f9404b809910de029405188431135028e457886f01ce039404b8031003a35044408489086211cc2098c9e805f1ef43ec8819107e21bc6a0889b102a1edc04e8097011a007404d802f013222bc42287fd043605bc41a829d050635346438dad1b46076c0ee80a301420b8417184ca908b21bc04b8099014a210e0ec8c70907f027404b86710902143a41dc283061120663de87c106ea220440c883b013a026c338866d0c721a6436388b49077027404c855f0ac617b444d481981d2036c2ae87d90f7a229445d886f110200c400e8543115e12242398df690171b1c86e4809813a02642f547f58442401a3f5c5430c3d1fa62da86208f83213c3dec7d90f821ef48a48cbd0fd6211c3f4883f10861fc635d90928fd31b9c3588d41108a076404b809918e202947e6883a8fcb027404b86711a791f1623986468f7b025c04c82190f821f948a387d910121fc43de87f518ba1fa40b48e450b56022c0e847bd8f8a394c3de47c5812e026410d813d02de394c73987c48fe3452440491450fe1202604b809904321faa3f2c7e5101220fc6a0884503b23cdc42148098fca202472285b310e520261ba8d4108260fac0ec8e450b662212403c6810cdd1f962dc8e450fc9200633b86e08fcb16e436686bb10851f0640087c10fc91ffe65f8cb9040a312a3f2cd43100d1f0640087d9228e1ffc6a0880b01321f048a487e503b2202467a47ff8d7a1b342d587ed8116074a3ecd147196a1f643f6881910020f6c3ff83e10f820dd46378807194b052c1c84c6fa292350440583db0ffe0f843e080990fca31bc0a281d9194a20260c188089a871af436685af101134f62aa850c90330d8c04b809b10320c62660c5c90b11206613e83db0d9e1af47898818906f20dc65ec6bd0d9d32de1b68c6a99670db41c84c6f805a0074636c3e107b605ca40dc0970132086a3ecc7d90fdb20dc1f083db0f96206c1b691490fda31ae0a283908fb345241ed87d90fd21fd462ec2831e251f6601683e1003a0f6c0b982ff228e025c017809918de32f46598cb718ba31ac0d187c5053a1f641418c6c997b0f841ed802d003a05cc63780e701ca025c1f384311981132e26484cb1db132de18183050412350c1648d3c9967025c04c8c3f06060c1465b82c9196532461828301192131de64483031b4d31be04d8c6f18ee08141038cbc98ef31bc04b809b188e080c63b4d41813a02646a051558ac216c42be4cb590be32d48aa87fd03b2226c4278375013a02642f585ed112617c42af85671102455c3f183dd106a45660a68390a2af1b240c185b10b4945564278375012e02641ed88350436454e09e8390996b025c04c8cb504321ff28a8c27d1e2535062b385ec996b35048a88201012e00b400e809b01320f841ed87e302e620d40a28c3f19660c1465a51518402025c016801d013602641f082c907b61f8c0b98835028a30fc65b83031969350640a80970136350440a809701360b247cf4d4186c60c62637c097013602646378d41041232d241cc413080e20e28a5c3752295450e14a831e98e7025c04c8c731983450c660820718f531ce6398d46a29f0b2c227514d8d661b6a8a5c1d907d53cee2fb85da8f5b00f403d8f3b0f59452604b80990431451e01680e5033d45162dc8e449977158c2be4c739976082463951438406081462648538bee214a37ac6f5092145067698188a27f016c060513d84ee09e4357513b81260c9438c513981be157289bc51d08ae125c7ba84d2a26b01ac13286eaa267148422b8653092d44c63298494a25f049c3bf512d812a147c3d4512b866608cc78151298af213ac523512784ca0a1a892c3dd224705941d04e2f80ae44826c4cd890c2e18746c54d899c5e186c6c4512182220c44060511f846e0fd40fb511d84de0bf288dc5630bb5446627684eb189d445e1a88436a0cf419c248511598ae06b461e51138cde19c427351118b8a1e84381510f807a443627680a8a217175c266510980ba05e20efc229024e077a883cfc30e11) (ReplayFast.packedGroup 6 0x299a793c6c308163c9a94fc5e50d5d4a76141921ea53710041fc52998b5e26f294bc283071d4a5636386cea5270164062529185063e6a235c46908d54a3e0eb85e8a51b0e0420c83fa861b0294186528b80b202fa4adc5b312b54a261a6831aa50f32cc4fc52858a5218ba941c473029a3622940c5f91d3d49fe13e838ea4fb15bc0fa85e89b1336242bf524fa49e2a3a93dc5610af711cc2bd52798bf2188293bc5650d3149d62d78968a4e70fe411b81f8a4e302e418e4921849e0924490526f8d8217f437148fd91fa2552936c0f3085d3e5604e85890b1611747ca526b890e427a934c3d50785499e0968172a4cb0c4c18882dca4c73ac410c5261868608dc216525f827a39ca92ec1d707dd496e01a802302f10fa620383e894f316bc2dc8a78a4b30db41c952578b7a1b3292ac55701ed494e29e868aa4a316cc52d524f8b5a29fa926c6c308161b82925c1e7043149260eb8218a48f17f487352458b5615f2921c14d1ce549061e3923f846a04cc0fc523d8be6188291dc1d707f548e612782109f630db47d84a578bee17e452b47c18ac61f0291bc5f71d1948b62b0922c9e77158c79d5235a40e074a919c365064148c605d81ef04311b4635d86d0a45f101c50f522d829a42b2915c5550a2148a62418510a44f0534659522592fa053453a52238cf23aca910c27d0729487e0a68394a43b0f5c1e1521b8b7216b444748fd849623f290cc24f041524162d98904a42b101c78d5213a42a185c30e8b3e9c5b15f46c4c6970721361e2d58d870c2e18746c485791999361e9098e2d0c32361a90bc5b90b5a26fa90acb3d0c362f1a909c57919da18646644fdd820e3f72829c06120a5402607e9008a3a308f40cf4f31844e3cc276dc22b1db53ff60838ffc8103041c0404fcb82563f2a8dcc10923a1402e07e900aa2cb1afc8dc5093820e4592648c455212531de6488c769ca7023c72950f3821a43ca895c06b22553ebe0818faea0d708c48354f3986663ce28f8c5392089398e04b8e62a3d719cc8f551bf808e46fa8e4c06b2391369e1168da6a24f010489351318a4a44c27fcc1011ff1455e2b091568edb01143b65031820240c27e0c1af1f813b560858ed49de7042477951c78a42134a8cbc51d1eb93c3e1988f0e9deb01b477a515f8a2a47c2862c239232d421611c91dc9ee701148e34e5184763dca723c13322bd36b61a482b2914f08fc7da47b580d21ed244ec37b07f1222e11c8dac905b0584442481d8472391a407c3411ca113d627a88a7103a19cc4078283105921e602c829c905b023c049830d101d203632986ec900b07bc2f5480383de17a435683fe8faf024404983ee89ef14ec1a280f689eb1b5c40e8803011e025427b9085101a13d429e882d0ce618dc3eb8879100a21fc434c28310e520b604a808f100613d429e9085101a1b5c415c5c90c6d1f5e23985cf0fae2084445480d811e024c339880d21862272414c1ef23e9200e401867110d1200e86286730ce2200a412c381078920860a59154903b2084338881c9043025404784f5105620944168095011e19c440e8543105213dc237847324262082413c6c10dbd20964138091012a177c2b28824a427172486547158e2a000c0089066a227444c334521183524682907c6ad07914836769807aa41706bc01f9058a4130dec1fd5207833a40340ea52058226030a837c3010ec51bb683786ec9a7b09ac69e520380ba05ea900ccab185d47fe6558bed195606ac60351fd94e611cc5294f3d807a3cf26d6c13b1b59398e037810f1cc547ee30e854ca3f3099419982a4a0cb043c83251f780a604ac0de8174a3eb159c2f451f3847205f28f8c45509d613328f7c3ff0861465e29991969e2b04cc78a51ed8ce2190426e8666a20300fc880505b82560eb482d51eb85ea0c6a8f4c6790dc1479e02d80bca3cb16c42da85b714d921d68f288750b6621c28f2c5b90b5e221a8f1c36d0d31456e329915aa3a308248e8500b808a402a8f0c74f0549477e3139048a3bb178c0fc513b844604243bf475f85ca1d7c89d51db874643ba8ecc3d91095475e2058840a3ab08c48e9c59f03151d261838265064e3bc48e884330e121d243a89127054a0e2c1d183e2a3a30c1c05351cf86a210f28e6c22f2341090e1218354a3973f0c3a051c78412471a8e4c09304d61bba8e3c0fd015147160e787dea017082480551c3874a1ec28e0cffb00f546fe18380aaa37b0e8c77351bb84ca0a928dcc6790ca946de33c840b1d6518b631686daa36b09ac76251b385060e524bbc32d12ed46c60f79160a35f39cc42d51ad9c961f7a8d5cffb1e9d46a6348839084db09b434c51a78f023bfc7358f03001a062a8d2c7f9049e21928d1c7890e9d46861998f6ca33f088c69f519d807a3b8a8cdc6d30fbd466626f8666a32f178c30751958cea02ec288519384ca458a8c8c457099944be114912ea31f158c2bd518d902220c414188aaa3170a0c32650f9a1f201ea837c017000e41ba8c4c7470df5461e2008f28a30b01bc03881cca2e701c40379172a0e341c40545183829616028c0cf4f0df20a8c3d4506988a641a26b2cf5906ad344e20083cc984301cc038806f1842344c0d48d64a2ff1d1c23a4c3b80ea01c40378c3b17ee166461c517d881637528bdc6bf22f319e436f5177985e06ac5f651739956))) (q (q (ReplayFast.packedGroup 6 0x1ece0d490931cd61ecc00a800520cd015602a8e94a5b34b6421e53fb86ca0d7c07b53f986fe0e729fbc5cb0b1510ee1a8843a98d70dbc63545638ac6051c2be5233815e48ca9fac05b00be08527bccde31b62326c7bc8dcaa7e7025c04e850ea7e3167c6ff53ef87661aba80ec1910791009604c809b01ca039c80e8024a7db043c06053eba28e074a1e3c6ab0d460f1a9f4c2af04f54f9e39a86faa7cb184c31953898d6e4e22471c40711c54f2e2b3856b1d6145d69e580389bcf087410c812d2211377602f81789bb300e40f5930a995732ac603917517b50fb616f81d707d936e618084369b53026404d83fe9b4b37746f183031935324e64c861b18f12fd604e8bf4991f08fc1fd4c8b9916376464983051b51322e6458301060e323a645cc8b06063692651cdb919460c1c6f353e3880e0faa9d1c1ed27454f8630885eaa7bf0ce419f8668a7bb0ce417e53db846a06627fcc0491ff14f661bd839ca65308d40998196999708dc7584caf86f64ca25fac45d00712f7e5fa8ccb17be06a465753d7831600343d44d09823e062a5facc0f17ea06bc6844c0f83460694607446988d2139a826c3c9209a0f129ead2c714ee17e454253b38dc63a349d9537181be4dc29c4c6c127114f4e10981d487571b0c1d5512f8b3e44ba9e8c40708714f3e4169310a79b07a42f453cb82b607ac10b53ad9a5230bc6f18dcb0f6235d252bd3ad14ad4f2650e85f9142d3b6e0908edaa78f28ac2038a10a78b0f2409bc1370d5d4f0e0ac8038a7830df41bf8038a77b0e0c9de4fbf80b63efa9dfc23d03a54ef61c28038a77706d47fe4a57941a104c4f1491d94ae247247dc16f074123e647c88faa773390c01c815b0b154ede0b083a0a76b1ab41e253b38d7e28029d8cdef1bc610d46ba4a63984e337c0d78d6a923b29642fe8a629223244448e85fd12251c560368714a75f1b2c3574a05940a104c4ec53ad8816101c4eb53ab825e04c435753778d6e4dda9d4c3850789215642a85f910a14e9e2039222a74b02bc10c53a38ade17a29d0cf110e79406620d9018a73f19cc72a5399815e0d9418e48fba73228aa47cc8f90b5e23e42de88faa73b16dc48648f9945216dc47c539b94ea24b42d88a82a73328bc2d8890091a74e642d785bd11a54e664c885b711a14e5e13e846f0c994e564ca89990b6223629c9d0f1042d4e460f785eca71f0c1c79e534385060e541c7813d0d2a4d0c2c8538d8bfa29229c5c5ed0c254e2635f8a80a70f038406f842ea70b268414189caa7071424060538189d63f72689c6c11a253a162fe8e84903f106440f537f830634a29bec33d085d4dee9b3839aa5374a6c21b4e858aca3a12282c5050c694de64d1828313994dde36086c313e94dd68b689f0a6e71e243c8537181c6184a958c40b222d4ab62b192b08ab3158c95645518ab2154407b5353a6a63cda95fd2bf13fd344e2b285fd0b4a1b8c0bf8d12a6df11fc2c749b18b66485c4d8536d8b6616e44c8536b85064da61ca838f027a1a549a1858ea6cf0a4414c8038a6cb131c2ec5363a51a27fa79dc1d71e754cf699e8a7ea6c33cbc2a3535f8f0e1c123afc3250ebd4d760eb92eca6b716f42d78912a6b3445c46c53578aca17f42ed5355816e08729a9c1d7042d4d462f886e29fd701747f5534f8b5a49ea3f4c5f30fd14d360cc82bb07914d2e34785daa69316d430f53478b76052c716534582960e529a1c46f0c9524462fb85f9122146a68d486e2a6830a0c99fc38f0d2a192292ac54f24a915c601b8570a67b075c79b533b829632ca99cc46509354cde10b933584324cce02b8178a6634c3c2f6532f826e066a996c0f30ab94cae1ef90d8a6530f7486c53279d9a1df2743c5650be63a1a866c3ff219a0fea992c40124454c8e33c8686a6431b5c227531fa5da0e4298ec3e103a927be35e86b913dd47a636191e8a2c7194c8b1531b8a5a135c284402581320094985531980de074a98bd30707f14c56014827b05ee03da989c4bd03a54c460cc83c2a61f14cc30849bb8bf217dc4dd530d81820872985c3fb07fa026c983530991b216d44cc4e278132026c1fe4e239c46389430e8d829c47186430b8d7e9b033604711861b1c4d4c1e1c3838900714c1635d86bd13e54c0e2368038a60305447678258a5ff17e441352fd82c617342c84dfb9c0e37ec2778c9ca47748ec2ed51538abe1a5c8a9482588320e041e6882507ae066297dc5fd104d4be636b844aa5ef19e434252f59c9629b2979ce4b1515454e8a9858ea5e318e432452ef86a24a82976c13d042d4bae0529238a5870d4496152e98bf2187a973c40122c14b961a88688a5c70d4434352e186a24b7e2a1868aa5bb0a0c86d52db8bf23a9a96cc30707294a9635f867925494b5e0eb928ca5ab1aec36752d380ae02f2968c5f70dc54b3e125820aa59b082c30e84f2a57b0a0c95e52cb93ee102c51a52c9a522266a963c5fd0bee29f2962c0b7090e1442961c24f08794b0635583f8a57b0e4c95e864aa57f04f465952bd88de04f42c752bb8702108c1fc52b98b9a162a95bccb31c8a04f42d5858aa56b159c030805d0b1d4ace2058436a56315944c852af885e0fe2956c56514c14aae2b1856114ed4aa6239918ea54f11cc2bf52a58bf21b7a951ccb313fd4a8621e92a1061d3a762008e9ca54308241ca5251a4a2) (ReplayFast.packedGroup 6 0x50de29985e31f3150d611b83f520a1472e8e58260a86714cc7cc5431844606a403c542f8ba607e2a16d13d1d0150ae7ac8354a8531b9c226475386521d4a67bc22519ed509e19987a8a84b16642e05029825640a2a11c4570a3a124a65ac6e70b96075431981cf0b160f5c11e8cb4a84308e40fb541d847a0672a0dc3bd076a111aa0cc7350e7d1d6e13383010eb53dee1118f7aa82f088ca0a8f7b9ef60622a0ac1a31895503e6e283a51bd13fde3bc870e9c47042c7fb4d819c4636029edc13327b539de0298e76a81b014c0bc54098a62118c24d53ffa0f2124c9f3c011002e3b129cac4df0bd94a1630292850bcd4c660b483a09acb04146b2807c9d970184765829ca59b14542a452b780c20a7293ad3c1007205541ce521d8d9a1a34324521b8a66139a8ecc16f217d47168e288d70b7223428ebc995133a16ec46c51c58b7e16f44c948d391a64e523d2c60303c21cd43d251af9c8616228c3c5ff01b1461616f8ff2a2fb108422350c986c647aa84cc4e50bcd257693a895ca05f392c4ba4fed87ae111a1e7c3cf1d313e2e1e790369d83043428c8ec09f0f13f48644f5b821a3e1a742c21303f138c60338f5a8ed704341ab85490f321daa6ebc03f0242080c08181e127ce01ea684c2310b2e34226cec523201d34ee28b8599201d345608b806f047e3e2a689c51d08ae1242677c12104420782674c4ef205d09e617e82790ccd336e30c82271f5d30ee09990848e3f00fc38f4be184623fb2430c45310ab15e423a48299b960e946f74825820a01f2202c8b121b622aa12ac405086d050e12a90b3111e050c41280ef01d61844443940d00e22f844148ccd035232c2414c1a5035e342a0a1c255004e006c41281a102f205cc09e85ab01de03ac3088143110e20c442a884b235e01cc41483811a26225a42ac6c11e52104c42d88291d0a225a412c25501de03ac308888700e601c43ef88550396508c412884b230e0f0a412c1cb0b5620947948861074a5022441c1d71e3521563ef888710aa50341f0886522da4762430c5610d82169242ad1850fbd20962e6887c84ab392c443825500e201bc412888f0b6a4712412c25501de03ac308888f110e01d4038806f0bf230ec69d8ce9034a471212ac0ef01d61844443807300e2009c00d825502f2068441285f918764ffc6eb8d3b1b3a040c11191a11e51209612a813d104a21c2428c07126312096443921b2142223a12ac0ef01d618440a1888700e6095444188251046223c42888411d3e2154a0b8dcc90ab214442091d7283616fc1f087ce90a304f403980711d3e10041e683811ce62142412c2551106209442a80ef01d6184461d888700e221843ef85b519b634ea430c0ef01d61844430813d02c633bc68a486180ea01c44308d2a99df03bc0758611110e0f5c8d28cef1b39218670885991c0121563688886904b21844434255910e03bc0758611104a215412a88618da220c212acc3b0ace179c26385e92196221c03886d110c21fe412a90991a761f7c66dc1a91b3921860eb846f110e04f4013801b040205cc4308eab259a21aa430c887027a36748d28391243a0db442548558ace221c09e8823111e21542b388230bd2075c09e8027003608040b992b724322182412c56701de03ac30885e903ae221c09e81430bf2208c66d921910c220941c84cdb8ace17e442ace732841209644385f901d601cc013836d06de210441288548287221c0a1941d0286503c35288871c62336c8d24e3199de050a68accb3109533be447888701de03ac03a8071281a184468585991b21336e44782558b56221c9ff85b521321f7a0a1d4270da6509435a814304aa506443e42558286503c36994251c6203bc075861110ca221c03a8d9104a617343ef4143a81e1b4ca128e3101de03ac3088865110e01cca0a81430b9a1f7c1298d668287509ca1286d3281e219407780eb0c2250548be88b1091e0e8c03980711a2a38c441887b9110e21f467781a11e521004206840f0786072c6b38cdb04aa050c774517d81da03ac039884b085e45f2a0ad4250da65052718c0ef01d6184471854278da6223aa12c6d32847503444354218fe6429c42851d7a3ae21828b7cd2b22de30c2a0fc52504ca3beaa07d41f2106503aa0fd40f110e50762d98ead11194ade90e92b71081506e03980711bae0e9469d521d81d601c4037802707ae487420c81f702c6073290ec07300e2487295cc163257150662b085a2a82f01c41d28d2a9c6301d40398e3099df221ca0680ef01d6184444793ff10fa009c00d87df02f217440a58cee9c63375c71894158d6a1b7c32988b09107221c2fc85f71105504e2fc87cea82312342478ed8a81f503c1ea86caa81f221c07780ed01d622dc308940d11621a0433c8e14a81b17e444748a187c2074a443c8a1110d502e13e90daa81301d40398dc50b3e3732a03c6ab0d460f22450c8a10d761b3c450504f808244d482754058ace500e25b858ea803423c17a92c0a11f19cc84753ff90ea21f42d688a0a37301148dc50f3865643ca849c1a32125418605d9060a7fb1b9c31a4e63847e398a8dfc0ff237d210e33888428edb03f43b6474981f61d228c0c06b23013f0e0d38fc29dd301a477450c78dce431a20bc225082d46ae08191aaa34f01a48d34efb8ca63bec8ad509384463422833c04300f5)) (q (ReplayFast.packedGroup 6 0x299e0838105170d271634a838e93271dec3cd4915898218da423c1ef2519012e025947f0af2264c0a5891b122a211c32349a99f02344a4c9c6b3137e1acc2de88da92d30bd4874495f8a6e1842025c04b07c216ac09e81d507c21b5416c844e90170994279c327054d0e9e28b854682470b44556404b8b5604f404581d505a2048c01f804b1549048e04585ab034204f40e781d507b2451c27982c505a20b5c1d3812312be202c26286b100b6299c24489c512d218745dc8ab7290a25fe7c0807e92d3022c2d581a1027a073c0ea83d9228e13cc16282d105ae0e9c09186d50c6e04f4a378968901716ac36a86370942264ca408b35169a2ecc40582272355257e2d586d50c6e04f40e786b108de15e4262899314b2202e2d5921312fe2cea091c113094e12cc405804d0245202e5588b3516c62e045d68103064e20349058bb51f662e7a091c57912be2acc59b8b83169e2d9403f8103064e099481d86f90df61c7c76f8747002a049409182a7101611e24afc5790226114c4af84e909fa11d4569877100fe1dec6898ab492bf257c03f8aa3154e2a9455582651df6042455e8fb30a5e2abc2ae8225086a185412b85c10f421d124afc6f90dfe1dec3b9900f0b82144c430c6150ab90e9e045813d0b56075427982d705a20b141ec81cf228e06844af89a9022612cc4308b37166a2cbc5958aa3165215e40268105064e099477d903b00fe2d0437f8fb30ee62ccc2e183a70d9d21860898201228e01c434e86a10d3e080c56084e90a9e13f42368ad1046a418c0999315007200ec569807f15622ad455988611a262b563bd877095a71be437d877b0e8e21845d68d13175d21862bc886108ea11545db4ad1963a2a8458f804d10c2462403f4ac182261b6490280bf05fe0c6c01d90f1163a2c545898265158201fc5504ac18df21c043bd87691582344c59086631df62c9a4d4c08b027a16ac0ea83d909e60b4416b895f039e068435884c5135208f453387b7033d2b065c18b1f0ec643bc5d04a67938a13a427f8a6715562adc55a8ab328b2187428b8e5f1a25299e01f807f0df21dec5338d131772187428a8fdc94cf2edc5e0861d0a2e3f724e2c05b0d622cdc551803f00fe1be43bd8d13290a24dc59c49a98daa18dc10089a912d2093c9098b3a92bf16ac09e81cf0daa1b6425084a70c6e264c4af89aba81214224c9c69f1cde43c4a0485ec92bf080434f895f0bce48fc4c9820312fe2a845908b23164a2c7401f85192701264e34f85e70d622cfc59a8b3916222cec2eb912892bf080404f869f1cae17a40eb906323d608342d586d50c6e1ac4359895f12fe26cc5368a6710d2264a4bfc6190c3a2f124afc5ab0daa18dc100813d0d6615e40a68d87170225fc4e28351135524de27f84888def140c83944f38342022c09e85ab03aa0f6437b803f00fe1bfc3b986fb0e0e1be43bd84f3043a073c16882d7126e43c4a2249378db20c8401f86b10d662b042bc85c3126e257c434893095832b0456880fb15a92b465678ad30942344c5684ad581523e7456a4ac196a22d3468984a115812b565c08b850966128468984ed17711bde09e821d0db21acc5518a9b05a20b5c1048aa506422aac37b83071d5a24d2560cad1169e3e745c144f3898e04f404585ab03aa0f640e790f1034200fc03f86fb1d9a1c1c09e808b0b56075436a94451582048456a8fe90c6e14f458b80fb09e602a258bc4b3159d2b56a2281a1007e01fc37d8ecd011604f42d581d50e0e2b04090814f0df21ccc10e90b10af251c458b8acf158612cc1108ffd15a92c5e79e828305a22c5aa38d47112f12c5e5948f131f552b065888ac105a20b5c3b68b13060e2c5a858c03f00fe1bfc3b985ab027a1ac42e18cbd216141c60808d1309da41c2a42cd1308a2117424885171781520e15982dca9031284558547f8d6251f65308ead14b951ee7258a7ca8f3041c833547792ea05345364a6994d216fc485547591c20a0c49449238b7216f4491547392ca052c49f49258b7216f449254718d62257c2dc8972a8df085c0ea81cf07b243c2a36c5bd122951ae0a5892ca8d324ac0a589ca9453013443049698d621acc4b489bd029a29624d4c6b10d6628a44d4814d12a1519e36184130dc151960969084a513100c71e843705be4a22a31d3ab00715186358945f878a0f2411d93c5033151762f691f30bcd260e02b80c492ff25fc497824f1305201626f8804991f08e4647545b845208841168d0aa8b30414084810d1819515e114822117c9515630d825ca89f019c082832501b13bc621a83291de150aea158f4ea603047c1119300a16322fc4a283d921614fb602893eca53f0164860517780be16220edc41303b531c694f83fe8c7b513c8bb8c7088e30c1c00b80090e9e1c1c37991bf051618f42388646a8a7015c8605451825a04c42f4503787a240daa27c20918e14ed6540892b0b6229ca505c6a527692786505841313c12036292880ca89b1664849544b81f601f2a24c22502161c6aa23c3d5088d5116a228b1104122b02a22c20704062b0a77dc52508a63bea638cc79040631c28bbc2071a89346e4578815050620d23b3c7430ecd30968bb81b5035234a25f5cbeb036a06a468d4beb97d606ac6125443807a029aa20c127031550fe2598636a87b049c0f0543b83420662a1cd13d05f9) (q (ReplayFast.packedGroup 6 0x42f462880f323a63db47f18c4e9edb010c7b651d3a17a314410f849f2287313c0218e31012a450a898c07b0012124a85ed1d7188a42f461e823b189a0ccca598c551882042c8988bcd0a2e1bb43298c5b01e603c43405131a966315428b90bd187a08d461f8091043e475c622806b1882042c11d8c4d06663c0c77f823d18b203cc07884c318ae1654898868118b542f6a598c550a2e475c622821f217a315c620810b23a6167c62c823f0472313461f90fd06660e940488ee90352130c5e654bf85b650528e9d4b318aa310428b810b0f6652ea85ecc410b3252cc62a851723ae3114035821f021642f4398872b0f0a1e6424891312162004478183270d0d42f60d591d7188a42f48e994c0a96f0e948fc54b3a97652cc626823b046e08fca628c41187a43f462c81030966129c6278c51008648348ea54b3a2e252cca638c3d1882040c11e8c59043e10d4a5b825f0c3212f462b54b7a98e30f46208103046a30fc048823d18b2475c622833300d6087c39e87a90a4652fc62854b3a98e30f46208103046a30fc048823d18b2475c62283330a7a01ac10f94b3296e312c2558c510a461ea43b082d7189253363428ef2a98f531ca65c1a91881531e8eb8c45074a0ccc6208103238640eca6354c9859a310aa63cc43059a3122769ced31ea1531611d8c41035230f27b6d4b723ae3114035821f1dc6024461f8235046e3db2a61d1d7188a087c11e823f187a48446264f6d9eda3132a60c3a5189948469088c40a97f147c8a154bd820a52ea8e9c21f047608dc11f8c3d21fa474c62c54ad847608dc62094ad18790ebe1d78c4ca97746245e654b99882312c0da82db179952de62b81b5188152cea598c40a96b0b1462254b3835230f411d8c4d047a52c636e8c58a95f06a4a3fd47f179952b61e58c3e857b0af462554ab820e38c2a54c23b033d529e28a94a588aa133aa3fc2c3189545c662482ab85ae312a007c22f00d20e940078f031e121d4400982aa801f003400791709ceb1a0c0868323068e0d0c6228c4728b2310c4bb8e7528fd528e191833b067a3114626826b074a1cb6155872d1b453f1e7e3825e826f04d409b4ed19da201f2a50c43f114d3f1e0d081a9032e30f2172c325060250ac7e382e4a913167ca444e5d8a3239729c5c23f0cc64e2a15bcc4b056e310a966d2cd18854f5e3c9878f0e564f5aa4fc06f022a03daa4ec22506521ea2611c093065e3c0a0c8c1911846526e0e38c4a832307140c854999da20aa27bbc327065a31247bb8c46a8d714bca354191a92e064462a54978a2e525628a949198a2450ea048c529847144c55f81d5076e0eb40c88c550a2e4ce462841918322064c8a181171845450e0c9807103420e8c8a18bcd03aa0ed462294912927129c62854918196035c289851d0a4a314c62d809d01ee0d14623826b291f0a947688f50a91b312c1da8c44a1ef118487b548b864e145c036810d0a7614d462c8c53012a3104113861b0f521e3c28b854709764462a44c19f187934562918d1518b1521e00982a4a90b041c03e548198920b54625547f86020d5aa38c3b518950ebe1d78c4aa36b024c8da546f988e43bc61f546b8c4e1842a2cd3e12629511632985251dfe1d442499421802e456a9f0c10d27030cd44064d158a3a145c6298c55013a345298acbcd259b0b3c6254f6d987a44547b6522f98920cac086880d23f731148ebc2c518954716620822121e230fa8d5d15b18a1462616d8c4aa287070c6254f658ca6114c29284968a97043428d86830a963d941ab4f49862a3efa504cda31e92077a4f0c0af04391ffe1cd8e9900ba05d231ec63d0ffd277e9178a3c93a7274c4ef84131411274e205840713a527564f0840b080e2752503cd75180e06b467f49dd93ba104c5034ca7835a06cc0da8ca69e172d4c5a684f1158926060818f0a92632aac21a8aae925f28ac4ab814d1359232e8e291d6917b22f44658931029624ba465c145028e260245ec8d1117a05344654ceba28633ac2778c54a28713c42758c52a25347f454a50bd844616640c650b18a2e47ea840c11f1dd11eb607d87aca0af015c0bd493780b61ac449b503d89d63f743c8901b8f12133a7fec05f02f524de22e89369fbb13ac9664f81845239ac39c8743031640f40f04f7f84ca3ce277dc1070a9a3d7c03d4ef58efe469c4b0c015092124ee1ff823707f123164628961029624ea471c8e311c92746203840b13a139be3078bd101ed397e09c81f69b0f05bc40d4c2383aa415c0e74c178492082a60ac0970136450a5e9c5c90b152eb607380e508622eb25e8c0e901ca027404c93e0979f025c04d86d7063d2f1601e8f8128950b865c282e097831a043354bb99ad606a468f4bb78136026480d4bb38e720792593cb2717662f3c1808bd297670c0c1828c16975b1f645d6480781d2039c04e809b100d2ebe1028258975b025c04d8e27005e0d8c84086d706391f6604d809907aa0ff43ec4b858136026485e4b519dea3dfc6d34b2797a230541838c22964300d42b68b1f8bda50842f34b1d86220cf41ff823701ed2c5e17a91eb16270c7c08880be86e70a5418d414186e605041c84b11924e150c4814ac1958226e2569c6b10d662734a358a7495a31a8436c809b012e36a418e802e902f14d42f347c78d621acc41e87c70296205a560c473135d) (ReplayFast.packedGroup 6 0x194c0e18c3d023a009c01680cf20d646d407c8f6d297a419c07b8c5518920e942968529189a312c62c8c53087e3f845a851b58a56314429291d7188a194c0e18c3d0452024403482bd0e321c6c7648785235646d4624922f22b62f3400b8007092e060c77151b5838630f48eb8c45189614ac628852504520af404880690e323b2432982c922ba310a8d5c52b18a214940e18c3d04520af404891d7188a194c773506b8a56314429291d7188a194c0e18c3d0452024415e83a31dce419e2958c51038630f408e8027005a033c07c8f6d01ee3154296852918b241ac6294417838630f4048806907ce105c6205045867a0d0c6248c47297a46d27b8c1c3187a009c01680cf1ee114ae01a852b09353dc680b8119189a3dc41d28c448a57070c61e82bd023a144c29b85310a5631646298c55046202547b6904523561dfa822c52b18aa3db40e18c3d00d2144c29b8c5904620af42988c53012a1ea437c90450306165c62b849f095a313c8338bcca08b070c61e82bd023a411428985370a6214ac62c8c5318aa08c404a8f6d1e12165c2558c56a7ff52f47a852cda59a01f29e2c825259b001c15251aba3122f342559114a233129c62a475b987a0bae1118c40856f1cdc3a8826b074a0a920e1c1c3056e316c19f8c49069231140998c3f069631341a28c4707ce09aca5e82bd18960b6c5e6875b03423d4437c8f1105d51d6e0e182b718b60d24622875b068a311c76183a3019e06723adc1c3056e316c1a48c45026630fc1a58c4d068a311c1f3826b057a1d6c3a742b7a2321d3c0e182b718920cec6228339188e09ac8d581c301ea411288cc133187e070c15b8c49067a313419c8c4707ce0cec622826b057a1d6e77582ea856f44646228133187e070c1a38c4d0682311c1f382b7086a310215bd4bd0eb60ada917d4bd0ca6464c9665119a45e52f488c806b026630fc04882bd1e06070c07a803509365114628511982660d961b28c3e838700d40e191190936314288cd3ff18b600b401380cf038603dc07c9119188a04cc61f82bd0ca614949e253ff83861a029e2c36527fd3bf61d88c4a8387070c8c48bcd020a45c20e1c1c3189a3bf462583b123893bf62899119188a01ac0998c3f01220af438c8f030e363b2477f878d1eba316c77e853118a2194ca10851309253bf60998c3f01220af42899119188a01ac38d878d1eba070c6268c5318b6144c04882bd00d61c6c3c68f030dfa3bfc77e85d718b214dc628865308ae124a77ec51309a6115c22a8c51189e128c24f8bcd1dfa3d427aec5130a7214ec29a8c5118b23d7462941c3a23231140358133187e024415e822b038644c49e285130a7214ec29a871b18a23164629878d1ebb175c7ae53c58d02070a8dec5130d0144c6013802d019e03e47b680f70a5e31520e1c027005a033c62d81c301f23db407b8c550a5a52c20e1cc5b296248bc01a900318a2312c88c8c450ca601ac0998c3f01220af41158f030dfa3bfc8de941d0342070c8988bcca37b44646228653026630fc04882bd045646f2917c5250a42524288cd471223148361638da71799446601982b29b4f0b0491743658442310215ec32300660d9415e82b2875f0624a578c40857b0d9415e8c4906520eba268cda718a50d96622832d188e0ccc626836507ea483419a8c5b019e134462c8f77a71615bc30944d1988a0cb4623833518b6198c6298333189a0d941fa8c3f07ca0c9c62480cf005a0c8c906949f179a009c6208f7718aa035c08e85d71b4e1cdc39d86fd0f1a134c268800908ae4464628849f217a315a1b2cc45064e3124067802d064648341998c4d004e03dc1968c4700663a041b290a2a41b009c6228f7718aa0cb4623832718920ccc626833518b60324191811d019e2afc29d8c59241a10c421683a3070a3104219843f0cc2186c9e283c1282e30f2906c33518b614d4629853918a2115c29d8c59065a311c1998c4d01ae04741f283f5187e175c6d3873b0f1a134a7bbc33518b6033c2978f769dfb068406791151dfa312a8e9c227188139761138e5c8e5b0cd42cf86530e59469e28d83371e0543f6292865309253c6619f8f18a17b040c7c8c1b500f53dee3ab8edf0f0a1be4249800900fd0cc619882e69da7469c24847119d9234f2067d4b318aa3db4067851918b21c44a618bcc8e2342f462891d323ae3114a598c55019e146462c823f189a08f461e83a5188208e487e8f6d0c3a06aca408f7a819f52cc62a8f6d23ae311410f8ed318821c445e680cf1f22313411d8237047e30f487e8c590c364834a568c570b2e1dfc0c583350e621e8421585c4a95b1c445e690bd095a3142906d0bd18a206ac8e94f91a96631547b68ed30e222f340678c41217a31448eb8c4500d6087c19980d90e863e4461e823d18b2186ca40825f095a4832a40c43529014836a5c8c569f23475c62294b318aa3db4067821f06663e42067d4b318aa3db485e8c5123ae311404880cf187e08d411b8239187a313462c800f0b2e474e2568c568e233104a598c551eda475c62287110122000c0068c3f046a08dc61e8c4d0352483482a4711988252cc62a8f6d1da6475c622821f29861c4462c8333064e186c62694c51ea21bfc3a1843704bd3db608394ba9da742f46288ed3095e2f32769cf6d23ae311419982a3189a531476994ac9edb))))) (q (q (q (ReplayFast.packedGroup 6 0x63c62694a107461d520c7c0cb01aa01cc8d08c448277063c067813b067e3e320c7c09d18a61474a4941818352032c06a800f019e01cc62287b123860e8c6268f51114e1bfc21987431f8e18540c0413b98822f34624813b23790606289861082770d241a58c4523863132007c0cf005a009c01a81c3187a14ac62881e5187e003c28985250a46147428b8c5b18b2314c62a85e309ce4314620855106920cfc1a58c45189231348c491c31799003e0f28c3f038630f415e811d004e00b406782d518b20cec007813b18b6134429d80f7030231547cb8117188231245e681a92275060600782d518b204ec62d84d1082e0cec2958c51038630f415e811d1882088c3d9877f297e2f3209dc52b18a204ec622865305aa316400784170676070c61e82bd05d60ada007c33b027631142958c51038630f415e8181031e0ebc62d8653001e313419e83431892311c73a897718aa1d5c3c291331eca314c3068c4e831f03d419d813b188a0b5462c852b18a2070c61e811d018e3db4a5e8c5518923dc419f8339031e316c623872f0ca61c421d7c33b027631140e18c3d057a04741a58345189a311c11783a51f05060619d813b188a0b5462c81e5187e070c61e82bd023a178c629809503020ebc62d834b189a08bc7b343af83ca30fc16a8c590bc6314c2e9833b027631142958c510ca644da0c0c0f506760b5462c81c3187a04740638f6d297a31546248f71031e1ca43c48180867704ec62282d518b214ac62881c3187a033c2cc8c5706763db4a5e841718aa312407a86271ee20cfc19c860b18b6311c3298d3d2346060219dc1c3187a0bac09d8c450a56314438d8c4d06760cf41a1834b1892311c62d809304d6458a19dc3af038630f419d818300d20af478186fd1ea252ea19dc2d518b20cec38a8c5b0a761a0238dc1c3187a04ec6228069057a0e9438a8c5b09a23c0c37e875123f24b3498a8c428e2b0cec09d8c450a56314415e86531dce0ebe16a8c5903ca30fc013802d019e025462985330bc64dc407b433b85aa31640f28c3f019e03d419d809518a60d062f18612867704ec62281c3187a01a415e8f030ea20cec62d83451d86311a19dc52b18a20af432982a882770b5462c813b0682311c04982bd06763124a5e81c3187a01a41a38c4d045e1c6c3c6818101ea033c309418183ca30fc2958c510ba6178c8cb8c5282770b5462c81c3187a0af408e8033082e060409d8c5b09a20acc1d182eb1e1104ee09d82c7179a14ac6d38c50830304ec2958c510302483462d4181838630f438a818103060b5462c841700d20af408e84d101b239ac1d74715a8fe070c61e813b05aa316420b82bd023a00cc39682eb0e291cb616a8c5903ca30fc01a80cf012a000c629807b0a66178c27387030c1613a43cc86150a8d1c5677483a3056504ee16a8c59082e079461f813b0a5631440e18c3d00d20af401a8027005a033c62a852d188203dc1118117179a06a438a859918ae189c30585d30bc6314c04a84570e263d2c3c48043008213346278c4309d2414a38ac52b18a20af438a4417804e00b406780f91eda03dc2968c5485ab47ec6208417189214ac628872d18b6194c0e18c3d057a312c5a8810305a92d46118859f056d1cb62688c41082e312419f9131038630f4118852b18a2167c15e811d0efe06a4a0a82d585aa2f3220bd4bb297a070c61e82310a5631442cf82bd056e194c62d841709a3024c04a8c47092f198c6294417838630f415e82310a5631442cf811d29961dfa15bd07927ce125a0f2c1e50e5a316c8eb8c45038630f411480910a56314415e811d004e00b4067833f22620adc07b949f02322f346208c550352145c625912f1dd231641d183a52942313215bc72d18b6070c61e8229012214ac6288069057a144c29a853b0e36314c62c8785056d07963968c5b038630f411480910a56314403482bd189252f45a8871b0f0a079429a853b18a6316415bc4570b3e12420f2cc49038630f48eb8c45056e0e9462683a303ca075c01a801f004e00b40678417038630f406781d70e5a316c62481e5056e0e8c8eb8c45074a313468a8c59297a08a415e809100d22d443898735023a033c218866307ca134268ac02d004e00d400f8431260e3ddc1ff4b51838630f48eb8c45056e0e9462683a3189207943968c5b03ae14ac6288035003e009c01680cf0a3a314c331841788624c1c8f742b7989207948eb8c450a5631440e18c3d056e313420b8d15179a1ec4620441798920adc62694bd0e5a316c0e18c3d045202442958c51057a0474013802d019e3c242cf859918b2315c80a946b2312046a15bc1e5297a1cb462d91d7188a070c61e8229012214ac6288069057a009c01680cf056e1c4c7a684170f12167c6238c591eba03dc3318c5308ae134c2e99370856f14ac62881c3187a009c01680cf0a26145c07b8c55022e2f348e18c4083cb52f43968c5b23ae31140e18c3d045214ac62882bd023a033c07a834b068a313462383a507ce0adc20b81e50a46174c3098c588e5b475c62281c3187a08a42958c51057a194c2928b510e5a3124a5e91ab074a4114626472d96a203d42958c5123ae311432981c3187a08a408e80cf06720cf46238c4d04d6528c1f383a50e5a166478791ab18b2315c3a78f6d0e6a31548ef81e496a314ac62891d7188a) (ReplayFast.packedGroup 6 0x6de0c181b69e9b0bec13d4f259abe34440d48c1c9e3336ec1f38dc09e1f0b741a3c34705653c260c18d1e9dfb18ec3e24ef5a7da0732773cee70b7216b44cc4ef18aea1a62774c46f107d3b9e9b689949da7145c2a44ed1809211d47fb80a89d9f18e434688010cd13a160b6858726051ece28b87b29ceb088c12c4dd78362388a6d3c1b11fd134f60d78dd69a2b00840b949b5804200cc0ba48dd87324422462c8c5136a051c0a688dc936b242c0a289b499d70f749ec4c5b8b821e6c3ce877b0e82124406a80cb04b1316629186190b2a12444c985c098af14a42734c5599b63c3485e4c538362388c7678fe898a3048438f4c4f866652aa626c51f2215312e07991389893086402b8216988f017402c821a988b41b46894c43825a07e2620c057017d06de0a281b6987f294c8db89e6987b19c48cc4bcd806e0bf41a291ec96a319cc17a831e936f05ac4db4abf890e163a534c2490871298614a903694b319d419049b7853642e24b1c035004605ca49ec963028e052c49e496392c605144db4a07934626742a1898e92ef47944bb85bd0b7e2962491c92314d1278636b844892ef479453e91e50b762982483c67925f523ce4798927121e16b448d4905a3fe4802479c8f326b6241a479c5b91209238e373844a8f6308cc760478d984a281a3bfc5f11d191d6e0938fe48eab4e4c0e6474ba14e4e44647930e8e5f08fc308472d8ce60bd4336471b82e24ad485c471589be4092376c29b02e20e7a295c6d7076f1424287811301790eb635586a307890d9628c82330f510cee0d0817719550b960968e84857b042419d42b791c6102c20988f28557082477842a7867e0da2152c10b2069079602d8bf483231a0429a866c827713f406140cf89fe44fa007c00f23f5033688f89e121d9003e625800f064e0b5c624400f801e03346289497223103360c88c3d2312145c292852318aa316c09d8c58801f47ec15e8191187a0aac07c80e123122f3400780cf075a310c13283b70df21bfc7888edf0e860a941d181e506ca31241728c47019a10cc620822313023b941008091056d03368c48bcd019e0eb46218265055603e407082bd076e1be476f82a507460794788836518920b9462382a7032230f406690ef230208a461f43b7875a310c8c48bcd0082064461e82ab01f2532c03d43ad85a2312a066c191187a0aac07c9189179a024c04880cd188e30fc8ed875486cb0af40c88c3d055603e48c48bcd1882088c3aa8c4b074610fc1b28093012251ba1b2c191187a0aac620822301f246245e680671ead0b5637c8f50857b47ec0c88c3d189a08bc15580f9231248445e641e5832230f48c494cb1799064600780cf033e523416a82bd18a20aac8c4819103ca046a0c8c2d518920c9c8c48bcd057a314400780cf033e06640c882ab01f21bb216ac00f019e067c16a8efd18990b56155800f019e067c0cc81a1074603e48c48bcd05aa3114199903b29910b5600780cf28e2067a15ec00f019e0664a4d800f019e067c0cc82ab01c6462455f81d5076e0eb499c42ab8556314415e82d50a6e474c62c42d5857a1d6c1b28c5505aa0aac628917123ae31141939189179a003c067819f03320e8c0d087150df23b7c152800728123f8c629852b189d1c568c48bcd27fe45c215ec2d5055631448b891d7188a0c9c8c48bcd297a450c16a917123ae31141939189179a52f403382bd1e060aac628809518a614c47f142bda3122f348b891d7188a0d9462a86fd092e313c1558c51093e0af224bc04329090b5616a8c5506cb0aaca4942d5855652520f2c65303c90aae1558c5505aa07960f28c5a85ab46245e6917123ae311419394bd10190aae245917123ae31141939189179a52f406793e105aa145c62d82ab188e026c1a280f700e230f41b28715012a125a38ac0670f523c0c7188f6f0df21d440038f5103060a921b2c22f0e363132155d1d7188a46245e6917127c2316c24582d50e2a31341a582ab0e3630f4819809906c91c6e118900518b10aae8eb8c4504d6024c28b9189179a45c419394bd00ce003c06787a91e063dbc37c87511ea20a940d0818305551c568eb8c4504d6024c28b9189179a45c419394bd00ce003c06787150f523c0c37c87511ea20a940d083a505551c568c48bcd22e2475c6228327297a003c067822f187a1c541528edf0df250ec7a84715845e30f41d191c48e230bfc1ab452b8a7a33ac22a94850df21e1c26744d184ca0104a42828b0e961c0220bc0411da10cee1958f028023145c11181ab0b320cec0088ef4867706ac19d43af9e4a111a19dc2230b323b4a175c5171fad0b566288c4505d6310c16a8c5b27c252ea175c32700da3db4289800f019e516462d85350a76314c62c809508ae474c38c87a91e063b2437c8eff092252241d192cd26290b56193853518a614ec62c80951eda144ca458bcd0082474c71842bd864e52f400780cf0dfa1d447a893c5034244541d181968557066461e41e5989652d41558c4918963104a5e86770a7a033c035832705b60b445e68c4304ca12f462b81b520763d3c1d186f90e023c443b481e5299a313480282e518b2311c0e18496856f447c61f41e58cee0d2ca668c4c831f08940c741c3844e44b20c7c43504bd060608c8f18827731045e681a90196035406b813b00e606046228c491896)) (q (ReplayFast.packedGroup 6 0x7462e6816903a1109e21391ad0fe2420c9bf888710461b44438482380e201bc41150838fe201c4037887d104717340e947f1884e01c403787f10fbe420c3f893ef1062109c3ef807100de208c0b081cc9047221c43287f11046469421c482380e601c420083c30816212a3f8c42710461fc29bfc5cf10a1208e03780711046221c841c5cf03a5208e9bf85b927de420c8458822a6ff16e49bf53ef884e4fbca0b838b0285505e09e94170b56173c8cd541d844e0962a0bc1d10fbe1fc63f887cea7df0e2c2b98427004e006c9f7941710a21f3c0bc85af19c5505e21393ef00e201bc0e987dea7df16ac850888f0fbe173c86f8886884f01c403780270036068421393ef0ae605e465553ff996620c29f7c42710ca01c40378e4b10fa45ac61293ff1096223c43280ed01d60e8c205842f27dd45ae2e48142905320a46944f09897a18d241ed155111d109e41e888f22d620f443e8427027a455241ed16b107a1af4784483d8342109c09e916b107a45a435a8f098d9a216e2de85b710e120f6420883d0b623a6a213c0eb10ca03b4038806f120a4f6474c85ab084e4294038888f10b6212c2038f08a2d7219407780eb00e201bc3c6916b0b92221c1298cff282e223c2cf861122dd505e038806f0f1a16ac9bf9083a10645a2a0ac16f0b1e503e356839ca7ff01c40398fc907854fbe03893ef1a3e16646f753ef80ea01cc0388d2fa81e34ba432ce4b10c94fa661e86a921554f9e356922b278b0bec1ff539d85ea42bc1fe86ab070208fc7da908ea7271abc1fb9438996b43540378cb502854dfe36693738d761af442050d58b9a43520e8c06f00e2074286ac16921aa4db6356858aa6b7199c336834528713bd607a84309383085c10e90f11de926f635893ab0b0a38124ddc9bb137a270298ac6d5089d4c3e1fc8eb08387186c0e1530381ca2e1421652cd8a4a1252797c51509da151c79780aaa4e317242c852539c86163a479c97711e53c0603685251e0148be357922b8ade15b401c4e139c261a0c6f152118cea48aa907c17f0446516c1188d4aa41b0f74223519f8446388a6a3c51b0d061532680c72d0a6a423a53dca7b15262a0c2d68a7499ef09ac19682e699e733cc110822919f933ce8cf8cf297c7515c5fc822317c533c6339864305e619a2115c22b0452088c1178d46845733c4110822b1a0133c667b8cf0a4030bd47cf51ff8b5e4e7227bc09b09ed3ee60488fb89dbb024476e4fcf8b2e326a0e1c5150216070c7e751fb846e0fcc72f51ef820a019c19585251dc5479e07d880c937b17f44de51e58c82190c0ab51df80de014ca3151db9346488c4d048df8c82139433748c7927a231c0a688dea3af1ad4371465d8d5219742f651d3a2ae2a0a2d8d1d30b6223c42d788e88b6316c42de89f4a3a7239c4f485b713e147169de93eea37b03a427185eb0bda4054354866ea36b16646894e6d9cda326a6ffc03f020606bc03d4db181260c94781429f9c2636c47058dff053e372a8d5d00f008625fa7bad0671eea344a8d1c3d11d31468635685690ad64d9c84d519d8be245ea8ccc50d23ce14228cbc2f30c864fa28c8c56b02e544be2b5912ea3131734869518185e6190c13d51718d7e4b428b1c53509cd450e0ec8f1c97ab06ac5ea4c7398e61ff289bc035004605ea6f9d1370e8125066f98940a2730a3c14b80388ecf04241aa876704bd44de3958c9a9be7101c20989429bdb37b4a398147028a26e26f6c90f119205344704ca586de32926f0cded1bc21a0c6f95133952616ec53a5131897a1422897c0b902e50cbe199832f1b75446610193d0a22b093c9e8510b826a52a2884c13903f9168e2b285fd0b4543b685993d482af055c0b38038975f08845d750e184a64f4269ec2211a7902161f08084a18f010c62a401182160042858c10b21612c8626d8b209303088c4c050798126513a835c1051ea13d6e28d8f5aa0cf14748c8505589d6529a829c6e70c6541162ad905ea077145c807503582320a9a73bc1bd1ced3f2e01e944a9f0f14a47c34d09834e34226cec5951b3933be1018cee804b00c401241ff846a07fa37bc1130ded015603780549def3a7c9d94ec58b96431a040c1b501013a5600f8fca981f069c6074025803a0092702c05d1d292ebe07e8bae9bf305cc0bb805f2195326e11494409167147c275861b22be4dcc7b047af8c6e1b5c28447118e561d44a4390548a970c0ca21429f8a960a7c64d454b84ca456c76f86f9008e5214617828705b2378a14fc26522b61d5c3c2865305d637e43a88765066a09f414f854b1c0a13fc81a8de305ba0434341871127d9152e132915b0eae1e1432982eb1bf2016c45987510eca1e6419a852508ae3bdc3d78c2f1bc6043c08690f30a963b141238d749167194c45950358ca6457476f86f90f5e0024a4290348f5f194c8ae87570f0a1ebc81ac2d9185d3fde11b91049e6306ac7984f63866a3d8a7f2c6a5241d3f861a692529faf19d41fb9271260d3f1e2098f289f071b9c87088e29eef11f42c44f7187aa238a7b7c40724dd3db62db937e9773051c45d420b829a082a3a7cbb9184d11c6047806701f64672143c26500d60c1c023808f0e9e11c438386f30dde3e740a082869ec714943298f629ecf02941874f6589be51742b7817500be015c4214f5d8cda199c7abc3450d01) (q (ReplayFast.packedGroup 6 0x3be00d937a81db006c14893670c8248ba075c6730db50376021810321f101d600d8803214e0bc491540738036025c82b80391c8601c623f858880df0fd40fd402b803605ac9e14029826e0662013c5d10f19006e075801b01de03b42028027005205e41ed807100de0a8425b878c805303ac077802b00361224039802901d603b43dd81d1043a141c81f407380e603ac23780ed03a20d8c2029173028501ce07681d100cb0f6c3f840298d6607440768363080a00a421f9173101a1f7a014c0dd03a203b41b180eb0f76087406786b308de1014039807100de49a4032802900ea096c0a1c7bf0faa462c3e1407595be2ccc1d287c68053006c35981d101da0d8c014829d0f760804219807300de01d2075c1d105ae03aa03acb2b154e2d0c020943080cb01d4039807100de01945838af915ba2c1454f8b03012a1474081803f035e0894771833315f903ae0e880eb02860b34038806f1a1e30640d48d5c82870a840a140eb81de1f3c20285d104fa050c07681d11cd23e2c07590e511c51f3e0a182a100de01c43c642a181de10143ef87cf0541050e0a185ab0fb6006c20280ef004e05e48b947db880a466a0a1c01b080a03bc013817903a20d3403a807100de1314482853d0d161f6a077c0ed0f7603bc07587f30ff250548b581432196184c82947f383a20b5c07687f322d612cc0a188118dce18da3f9c1d10f7605bc3f847bb8ff2006c01384050f7605cc8b987f3080a1eec0e880ed06c620363df87c310d21f523fcc2d703a11fce00d8027080a1eec0b981d105ae10148b987de8f77074407683db0f761fc616683a08f7703b40e887bb0fcf0b347c547cd866a479a3ddc405004e006c0ba857301da0f6c06e81d106c602f403a807100de208c3ef88110ff2223c42581831a462fb4631803d1f96029437d886b0e8e120469087b988a611d2216c453283d1016216840521662142216c7b910fa223c2b0806f00e2074416b81cd027a491421647b98f7245ac21647b9885a16ac0e882cd05ae0e8498c813d10fa3a6c447442d80e203b403788a0884f0f7447141d1885a12f40e8440587c203b20e8c1d1084e208c202442781da0f54213440583a21ee421680ed01de037420283d505a222dc458884b0f9a4634420855d233a414a3dcc1d101da01c4037802700361ee43fc88310f7605cc3ef890507aa32dc42547bb81da0f8420247b981da01cc03787b904fa0b741ea88228f730744216802700361eec3dc8173096616423dcc7bb0fce1ee442847e7996a03b23ddc1d10036009c0bd842d0a7a03b403a807300e201bc3dd83e105a21f9c5ec8cd1199e335466b8ca9020a0c9c0d6880d0d0a1f6a3ddc0ed084f169c0a141d181da0f6c2d380ed07b610b444387bb097a074421347bb885a1eec443806f01da0f6c29e8071097a21d430f8625184a2284a0942a185421b323e7c6b522d24dca216ce4b01da01d403787bb106210141ea884b11561f3c8c688b10c761fc4262916b10fa1f14435919508591fc64558ee911611f3e3dd80ed080a0f5442587cd9f3620c2202c07300de0b7413e84048f7722ac45880ed07b601cc037940b05b91ee60768027003631b2364d36d0739169e373844e885b489c3fc442780e201bc3c687df0da21f3a151c16f0fe10986339866884b706a40d18a9c818f0984063825a8543216c3e785af0f9909460b7858e848b3b7c37c8824839f049c09f41b98a2e12420a4c5d309cd04fe2e981e081db052409f80ed0b5610b20a4c0ed0d9204fa0a3c095012233e209fc14701da04fc2e4916b02de221c447821703ae3cdca028896827f219421388b1039e1f7c3dd887d029204fc0a5883107a2212c122807300e2223c0c18cfd084e03b445881cf0fbe21f43dd814b10620f44425888f0306158436385ab0b4e109c07688b1039e1f7c43e87bb029620c41e8884b0542060c4328149027e09143dc85ab00e2019424686ef0df606e4a42882505ae12f468c42458f7201d4039807100de01940d781a304a209145f88be905420a8ca08888e8f7721f444781cf22aa1f7a0a3c1470ff2073c0a387bb1c921fca2fdc2d12171051e0e780ed0b56466c2fd80ed0b56051c43d8ea310f9051e07685ab028e20f40a390a08bf703b42d5842722d60f442fd88491c8a22c22fdc0ed0b92221c0e7916b0b56109c03a807300e201bc1e8888d10961f7c3dc888f234a060c67e8be51a060a8c24782d1097a33ec6838621008217eca55488d8d723adc07647f1a1361ab42c746c98b563a8a10ac0c1042903b607688b101da4b54446442da1162232076cead039e109c3ef82d7116e03b4364881081db219475688b7084e0b4416b81cf0fbe03bc07680eb00e201bc3f88beb086a19cc8f5831b14b21a0421686791c512966075807100de06d40d590a317dd1fc675681cf0fbe03bc07680750fe230846c786530d02367a3f8c1cf0fbe03bc076807500e601c43f88cfd1a06194c438c6811a191fc603a806f035a302c2cc888e8d932194038806f06a22fac8e74403880636e471e41cf884e0f6436487f110e2109c1ef807100de17340e7813d197a4ffa438ccbd10f9210605d8a588d93109c1ef87f1108221c444385610d921b44418836d1162437445548718b9e01bc03881cf027a158465990ad106121064478823997a1fc642092d51095) (ReplayFast.packedGroup 6 0x3bc624090ba93d7485488c8e7293b33bc4366494593b225144e789eb03b24f8a8d7c4c50cea26aa2d7ccbd0b5e1b4a8bac5f10c6145ae3238fb18d2615fa686d05d22d532a62b28fb0946f502426242f1870e0bc449ec3ff1276310a490cd0d1081243620190da918f231c49e890c842b042c6fa419d833a43c47d380df04290946654825091fb35d4461c8c3124223f451b4ce981f633a252fc6ad14bd04de1bd81369b0f361c8ba49b7970a26da03ac80900e9351e0868d468b471b042d1454b81f6152a4b9c10b12e52576085895c8f67040c3d951699b0e45a27fbc6e71fed01be11b806ea2170eec88551ad8ad24dba5f8c58317e1313e0208c4ea07b145481e4749807a1d223ffc3790ffd3e060938f80a02301a49eb4fc38a764e2a7b6c10323952c7604b8b1c99d3012467447a5845a1e92713c03f1f8531160218c4498a306cc6284b1782125272152c22705492c163398b168b6f16dc9da4991820a50aa4b9c5172021257611394548e3f06cc38f49559c4e2c12461c9551186094c4b9495b92ba16e44ad498782c21d52468c991130e3db446851a59f4e4fe40cd51a192764aba8cec05f0911466e8758cc0a32b281420589d121c2273a151cd870546459c84d512581ce4c0a79ace6f10f60e8252fc37d1cde2afc44648e98b5618dc47946bd86a23cd235dc3df111a297a077c3db0d5a15ac2b480ee8b7f1b4c36786bb0d7a4c142df88e8a1d7121423e8e6f0fe62f4a3aac3e10ea907a606f81e894bf296401980ee93db17246c74315862a43aa4f4c19b1f4e15ac2c549b383a64654a54413787be04dc9ec491985324492475c5cf1021239e8ff8a5f0b7a24622d9c8eb0b7216fc47345af8b6616bc4f645b38b7216ca4d8c9b1233626ca2d9c5b313d1466e2dc92989bf30d8c6fc519583aa04ac0e941ad9a3e06b4613518d846e3ed28bbc4810a213dde3f9815702e600e423e8cd682af17342c585cd1eee055a35cc6bd0d7227ea4f9ce39063516be2d789f293df07cc4f785eb0d5a323a4f7c1f30bd91a3e252846c8af71b3434786bd0d7227bc2bd89e494f329e4928457b8af627ea475c8eb0b7a27b28bac3db22d145ce8fd823722d705f41ce516982de50541ce9167890a11f44465139a20a0a6414890f8a20b0e6c1d0816b11190e7e015839ea1f300ac446839c936b0df44da50f78b9a432a856c08b0ba1296e52d831aa1470f844e04fe19fc242fa4e0c1631381427e0e5844aa1334eac0ba508b80b2017410e508381e200a283ac419088d29ae1b185a6924b249453585bf121941462258633106218da81fc0e101ea157280ec193084a0f0a80cc3d70842064c1e150179222384252ed4090a15296e945831c922f30bc67181af1ae9242e98d861092132424a368a5a8b6f245c52e85b71215245e2de85af122d405623e888ea017007c06041e983d2211213cc2790cd53fde2e586369fc3159ca2e4fa181be3e827ebc423084a03da432cf8910c939be0b88e6e9f533ea42c5858908fe055a7d4c5690fe6055c24385909f2f184411c85ec9f2b057c0e64f8d805608727c4d1770b153e0e81981d29ddf402c1874eed847e03da774c5530c6d3b8e09681fc9d8b0e0420c924125193ade242909e9d0b11ec2844e6f82ba00e272dc4190895181e31b86330c0e154a484c5b70b5e2422637c5650bfa31ba724d37120890e161c2901c9c8b1814721c4e30bcd387e09583c88ff321ec7c543d386f222141e987f90735386609681749c2713742954e0b9c26382a702c3e11831380e44b8b049bf30f842d34df78492132a6fac1a3260126de1bd89b7215e07ac3ef4dd9882648da6e9c4e50ccd32a66c38ca89b1f05bc6c38d8e9b6f02ec10c4d9f88263a342f88fef03ae47d26c7cca90b1530668a48c1920a532667148e191ba636dc2168e1e836f092c2da81b6992f51446fc4add83ce2b7264acc99192e13b42758c94992f37d42788c969933326470184ef1bed357602080789a3305bc9ec4d0d9fc2465267dc2d30ea926d64da839e97b30d9c5ec4cf98222030a00dc01b27cd26f600d89bc99af006c92944f7803613da66ac01b245d334600d922a999f006c8f24cb580363812654c01b234131b600d913882af006c0ab4c63803646f2612c01b2389308600d8ff69833006c7c14bf580363f5a5f8c01b1d092fbe00d8eee83cb006c0f24beb803643da0c0c01b03012c7600d8b1c97d3006c7374bd980363e22583c01b235d2c1600d931695bb006c9fd4a59803649d245bc01b1bb122c600d91749157006c5fa489780364062447c01b2771223600d93c08aa3006c2a8488780364ef243ec01b24a921ee00d936690eb006c983486b80364c2a432c01b1f29216e00d8eec90a3006c882484b80363b12424c01b20e920f600d90149063006c80b482380363e5a406c01b1f191fe600d8e5a81ef006c07b45538036154a01cc01b00711fce00d8e428fe30dec1ef90d68fbf050c84747dba0a217aa1f5d28f07d51f569ae8f1a8f9f1acc727431f8cea02ec18f47c788020faa2b8c0330ae1196e32d86da8f8715848b347bf85ea4b0439647bb8cca0ffa283c50707ea4e52283c67109be40143354405a15620143548404887f14ec308440589be1c54a1a85ea8543006c91590990071096e0a186ae83a30e241bd81728287006c7d4413782aa)))) (q (q (ReplayFast.packedGroup 6 0x139427081fd0c12090407784c5207e0ad617e925281df070407742418dae190401b8e810cd20d2c0c840efa41a09045ec402f87b60d1c0ee802f23ca0e8414c86b3079e4f641ce82b5017a0a4417080ef234a22341bf86ad119e21bc22487ff08023a048ed84d5120a14141658da50b6247a42db444984fa112485248cf89ca2c7a437c5ab0dce42943ff840109aa453c65547ff8dce3c8a2b1ca75125a25f42b18a8a8ff3295453a8bb912f919962db88aa8a0b479c53a91d314050d1e1ed802f0dce0d1c22744498b6e436c4844347859a0d1a077d0eb01de33021a3c02f0dce0f6c3598e79206e39a435686a70d560df45d6919b056a42640418347206e0f6c2244347805e0f6c7349037175a1b9c82883db206e00bc73486e7068e439411f8f0889ab232448f88f1229623da1a3c3db11c600ba15ad1e50b4e0d8c37388e30b4e39548728237047e08642828844805f0f6c15a839d06fe0d1c14a83cf005e0a6444693d905221fe47408ef51fce13541ed82b5073a1fe48fd93d9079e0d1c14a802f05320a4473091a50d5a17a43ff858b0cc91ffe2e884b719ad1fe61ed8f8b068d199647988cf05a6241226ac8df1996085a15ac665068e0f6c3ff81590ff2106426a8447056a4f3a3fcc6650ffe05bc47985d102b20d1c733829505223a0420f829910de0a541488e8105320f6c40387f91e0a18247258d869e0b237c80282a09ccf0f6c7c5488185a61312437c14317a2234433890a5110221bc44d92a9115d2346320922f1cce1a023ffc3470cca23441ed8397148e1ffc09681311e0a10844798c4b202e0f2435a9104a02f0aec1a34f0587b6405c1a348d191a2199420c834707b64c5c98148d19e0a0574332834705320a4446886a50d46162423e8807007123461ed88d0a227137481248d191a20d1a782c5830b5605741ed8665068e3c1435a8f8b084245cc625910588021b349ea86e2a02f0aec1e14f8b859a111a782c34707b61994468c397263610849a6474b8a6619aa332c347052a00bc1cb829905221994468901719a21d2a468c347052a00bc1488665005623441cb829907b61acc80b8cd1088e3984365846b0bcd335685293d49977190433743458c82199c336834524a929b65368a4f151e3bf45484c4ba66217a2332c8d105c20d1c1cb829105320f6c3598cbb02ea04c409686cb202e33547c583ff0cca17b2295c52b10fb312c8ed452b91e64292285c52b10fa3c14285501799760f6c47985d1068e4694467901385a61e327c5d30b28a21cbc2234d87a7aa384265dc15d05c20d1c14883db1e6a03bc1cb86b30d9619043574ca3925629cc2dd8a90991744cc4964c4b989624949ca8c8a9897265c9ca8c4a9917488c4bd892b14e6158c5444c4b95322a2c8b88a92924b488c492499794aa2a5c54c8efd14e92496529830d12f5235e2398a7491ab249449648d1859a0d1a26ac1e709a922ae5448cbb14e5135620e9208868f135445586b307b60e841cd86a70d560df47c582e1068e477c04186ad09860b1c26084bb095e11b44688d8711e64c8418d8663053d23462c4901289ab23546c383db07361a9c7c591a505c222ac35983a10d560df41a391df010602243568e69058e130425d84af08da139447985d10c1213547408bcd105203042bd898913ea27dc4fc85f31945135626388f30ba204f43e0844709aa3f9c14f47c191e617440608c8b11a21f0246ac3db07360e847c582e1068e020c356901322ce130c2c448ab85b20d1e1ed839b1f160df4455834705b92346468857d0ac24ab44cb48ab87b60e6c7c582e10d5a0e841b0836706c6444c6c39105234a174447988ab28121284253849901ee1e3446a85090a161b5c9828213089617b420089111d3d23563c681e9119f182480b48aba226361c1ed839b1f1646941d082e106fe39a41be910502d623cc2e8836106c60d9c15982fd0d56494c33888cf115619bc72c8ef5105215ec4f38a0113e23bf44ff48cf8d561ab4262846d18962fba466c8cd119e235c6ec88d48f8326744cd87c11329444e1b183db1cd20e6c1be836105fa3e2c9b780230d561ab492986d7089647ec7308ef50bd23964889536f87b60e6c7c582e10742404c8b3888d06c20d8c8d28e6906fa0bf435586ad26de112c8fd8e611dea47d472c834d23da16242d592afa14a4abc3458b1127aa45ba9b7c3610dae494a9b6c67124a50a6e8828293053643e29b3c979150e287c8a189fea6370f1498bc2b5088d4c2e77a8446868f0d1c22353079f323d72218cf8b1cd210c2982c44b0f1a10044938f291235495688e9254a6074a3420c9301a7b60f0a960c6710a1d4a3e285928ea55f24b48f3916e805f2e140175299923617f448f4f059e0a113a947cc9513cd471644691c48b1b503c2c65275813a137435d5255a64219b2929c1910cd149461a282fca48b48bc72c81910c82399a917c6690cd602740a143dd87ba48bc225444987360df422443059b4232341828dbaa48326cc2255237a0260e82917c39d22160732915c03f007a003a787c10304bd11267878448a3ff29fc2fe8a86a3cf2a0c2fe8a8aa3cb1b9c75451cb9d5202f2143c265050e13ca8e2ce6f073946f64938f07830627e277ac0f51e0d398611f8ef50e5d291e1cd839d00ba3982522ca450bfa291a8d7d3710c6144660458555235d) (ReplayFast.packedGroup 6 0x9062e582408b7f2814203840b139d0ace356837f05650fae65e8944848305a436442078532448a0f8c3a10736059435686a70d56081a0eec65d11a103be017802707d60a4414c81dd1c96295c077824083bb0fac94981dd004e022c14c829104fa00bc2148e4b14ae07c443785bf26ce213e32681fda1b647f20f8c1f114b2213c452885f1f8e224a0f8c1a1006a16fc0fe93d50c1207c46ad8c371942070407d803d1b0634d43fa916d1f6d16fe01a80310b7d21be9f58a588fff00d42dfc4e519a22c7a077c0ef164200b452c45b38ce24094928866687d7392c0178a57004e0e6c35683a102ca055412082b3963e027427286ba840f1acc93a867126b507760178429004e05a498c839d05221ab41bf81dd14ae31cc79a91ad09364a4c88481f1a7aa18246ad8ce71942081c4b5926f12e10776013816921661b22013c02f0566009c0ee837b1cd24f6422490d704fa0a6470c87ff07f60ffc647840105be07c41f5892d11b238cc48043eb805e0dec86b86d311a623e488b88e683e339a414c93d902ea49f4200813d03e20faa282c52b09ab12dc31843eba02614142d5886e83e30dec86b802f216618c429e86b70d9a234c47c8e3f11cd077601781f121ae1ab41b581dd056e392c47b88f11192450c36186e3123e17c41f541dd856607c414a81dd246e020c01785b283e300bc2df827d05220a640f882b71c9624b446c8901119213543f1835126ee1b8c6688f670be242ac48147f1925a488c49547d1a6ee1b820f8c2b3005e10a42df827d0fa20b4c0f847d193a6295c90e88f9081616c20d6c1ad1bdd16fe1cd82b3246e00bc2df82b701061ab44da87cb1a1a1f442f485f11ded1f4615b84d5214a239c47c85b1236e16da2dfc02f056648dc04183a10b6710a47d387d30e9d14ae2aa86710a2107c63a78a47072e298a0cbc24b049228e2013c5b305320a5413e82b3005e0b4c0cb837b27b21ffc224817503e204c41fd83ff08020b7c013852b0b7e235491187f08b7f21f490e88fc8a5716ac295419784fa065c2df87d121b61fc6491892a8fa31924852863b125516fe15b85be832f10a43e8839d19560dfc994819701be02f4531863d12811f4609e8397148e1e342d587d08b670acc91b8083005e23343f888570d6e1b3449192950b651fc63f883a0919b0acc2e8486fa44622aa2dfc4290b7d215e49588f1120246dc49647d188521d3c52b90a123291f2e07880df0861109e3f9919a8567109c159829905220b4c2e489e90f1a1f448cd8d410f951f463f98e4b0fc51f2e2e48589233612cc07280e90c2618c23e4c6a9100e1fca2dfc8c31ad516366b581ab1a3d109e15982d3084e0acc14c8291005e1acc2c6839d02ba1f245c287f30b7d1f260ae84290f9239bc23e90cb1dc6066c304878d056e244470d8d5b1b0630dc69a810300863a347db458d86f60e5c3e491670b19109e2618427073a160c0ae82b30fa22e143e547d1884e0e742c1815d005e0acc3e487cb85321acc2dfc6cb04b5109e1598295005e0dec1bf819b072e16ac26187d119561f2a159c39b0d5a0df415985bf084e466c07280e91a822f3c9f248538976162241cc927049e24022dfc39b06fa1ab401784271982466c06d80e7097610c2213c39b05660e84213802f1cd210a425d84c121963e9c30488391b0216fc3048a7d27aa46f469a48398b7e295a213c02f1cd210a43e4916721961fc421347c9885235043e442b38b920acc3f3c02f0dd219cc8a642b389860e847d385c9073605c43f380db01c2037c7d0905d23ea16ac1be82b305ba0d3441c47e787360e842e4802f02e202f47348fa70b5610a41be843101ce03c407a861120ba47d441c834d05ba203c3e8874f0fcd20e603292ae8fff0dec9ec8e1921991fe6477922311d91f4e7258a568fa31b4c52b47cb8da624b49ac89008f93451c07480e50c1e1f243a7916f1072214c42b47c98f921f4c3e58dd90fa11fc67d3878c8fcf23344888c771bbd01961bd888d179a01922f7c47f1c264222285d3b11052239224dc035119d113e07880df06d111269948fd307f510c61b49482884f0adc30489111be11076955857c87bb126c26243db93461fe449640658d56444c446402f87b600bc04580650b9e109c2d381d306c208ec166843081df2c845e8803880cb0f6c0328e6901de10647c54347a47e074a077c0ef07b60194017834581160b864d9837b07f643c40e940ef87b60194734827d170a00bc09b8641195e1fc41bd90d512321acc077844f241a1b5c200841d08361b2c92984b708d60b7c2858e4b23b624944cb40ef80ca0f6c1668e6880cb00bc1ed80651d32055481b8291123203bc01c809b01ce0b3422788070dae2342077c02f07b6019481b829114c21904077844f241a1b5c740841f24a503be3f38065805e022c4c380ef005e022c03286d707b9019603280ef005e0b841ed83a103ba246435d8037068a3a042234345868a138432086691fce111a032c06501df0f6c0778ebd01de0e5c14a802f12320b8435d83db0d661b5c16683450d9611aa077c02f01160f6c07783630ce627cc16e40ef805e0b8404583db01de49041ed802f12320b8435d8e7901de1ab42d5909f080239848b985ef214a09069ea8ef681df39e435386ad005e246435d8641006a00dc04586b30dae4d6c93a846308ba)) (q (ReplayFast.packedGroup 6 0x4e6a0d6c96513e228ac6fb890e833b28f41a8899e82c3267c0b08a3d081627fa0b0ca97222e28f2077c0b9007103b641c88c880cb190c03240c5a77e48d2032c14303ba026c9174031901233442f4402780620dec3598027170a44e406286cb08c211ac232802f1cd24f6414c90d921ae34641d083eb01da0fec1fc81e705f2154c44085ab00ca429442b4065910216ac261844900ca1d3a076d38701de03041464065827a10041fd8213192a01948528c95251e45b4513406580ca03b47968a4481db3ab45254065a71a4b2a018c02700ca0e740b781590736436401780c5033600c489c87e502c100c60ac90d90d9605bc1cd802f027a0a6413e86b3006203b47258241033a436c2db419da1b622aa0b0c16108520b4c0ce81ad054f392c3f8419d82c210a42d5874f02c215ec3f8416194ae1adc52b85bf24ae0ada032c02702c2009c35588072272008c153806509ca0dfc1cb819b005e10a43e98cdf033a392c3f881a71a3d0676013839705a60aec0ce890510521fe20cec4ab096e0672153c0270d56201c89c802306fe0df406282a70ce60dcc15084e50c0a3d721b9c6ab004e201c89c82a70ce6164c1bf819b005e10a421884c309760b64163819d06e6198c7258a5719321634217443186fe066c01784291c96295c3a7842f94ae142a153c0270d56201c89c837d0d4e1ab4062802f0d6610bc272935b0dae0a9c2618914854f0a9c46f880f27ba0b72153c2b3054d10be01388fb06fe066c0178429085e392c52b8431098612ec25782d9058e32642db88f90b62234c9cd8d2f06a24b8c3298dbe886300bc7258a5706fe066c21484310b5606b4285d299276510c6017837d0f96009c06288fb0d56201c89c83eb085e392c52b837f033610a44cb8431035a38a4233c679125510c601380c50d56201c89c802f14ae0df421484ab096e12f40ce84e10c2610c41608de088630b749ee86690dae18d2217c027018a1aac403913907d60dfc011837d005e0acc06082a7097612bc0ce85350d0203c493142a7854e10c41a482dc80cb0e5c14a837f043a019410b80c101be3ac21f5c47b0ce213742aa850882c3058467d93b6874307bc2b684e50bd90a3665d90ef043107c607a926c818b031473482bb05a60b34013837b170a44e40f891ed27b2436468c802f0d66174447986cb08c21194262903f051a4e1c996842e851b11243c6850a83e303141bd802f0d661ba4077865b07f103be7f3834b24d903160138575018a03bc8f640c5804e031423383eb01de12640118035006200dc3338cbb0ce60bf407080f103e10a261448007051903160118035006200dc07780270c8203143338cbb0ce60bf407080f101ea07c606092630c220a82062c02708ba03bca0a84e5005e10a41d080c521b24edc045836b059a0aec44085ab03e2182485293d51c4237546f28e2b186e4f8471240c5804e03bc1d0845d282a00bc21480c5110213141cd82c706d623cc0f88c988743138427280351f0e157406f9262818b031401340ef804e03bc1f58539229244e422d83a08a73009c29c8575a29244e229cc0ef006e36b42338023004e0fac29c86b3056639647ae84af0ce61b2c16e80c108ca0e5c10e43eb813a118c89c43a18ce24fcc83091390c820d165e6911281df00bc07786b305c31ba47e642b381c2038c34041dd8286198432c80e711a1067635686ab03b903be01380ef033a4edc0b082d303a9067601380ef21b21aac356819d096e07762368807227103be0ce802701de020c25d82d307361ab4355837d08da201c87c40ef83ba0acc237802f004e363c21488f301de37ba159c4c50a5e0aca0eec02722d217420cec027033a43641b5809d22721174a0a802f0cee07c43e8419d8fce198c29a81dd033a0ace81f8680833b009c04e91390046067422e9415098e220426283a101120b6409e84e50f810776013809d2272031622e94150ba1009e01380c503ba173c1a2420789ca11b20eec02f004e03141038e69170a04dc01a837b0d660b4c0ee86cb01d907769ec813d1d160dec35986410d960b84357855f0b5615f448e90a526ea28aa077c9d3107e2752062c0c5052a009c10380ef03ba1f3c5e786bb0b9e11ec88c41dd804e03bc045802f018a0a5498c90d706fa1aac3568429040e1acc3398c1503ba1aec1f582df056638e416e834d0b26392c2ba846f0b6620fc12045b39442290471e8a008aeb38e422885cf098a11b429e862b0cc615d48948e3b0d16479a2c9c46309323d722bace171b6a3744a0f8e1c85670dac0f8c65d13a50776589831a81df1f9c062c02701de031410392750fca07c435d82910c8216ca062c02f018a274c0ee8241943e2a5c51e93a71529077665e89fb244627f2062c027040e03bc120802f018a09f414882b307d6026404d802d01ce077440343eb8ffe1aea159c64d0c92436c346869523fa1b342ba83ea818b00bc0778027040e031412083a1073604f41b5837d05663b8c32e86c90b2645ac2bac57508e6175486e91fd197a27922eac6b723fa1b1c4f345938116197430a84290342251477b86c30dc217c4293904508620c8c2ea8593107e32f453945d59912353c60d822d08e1164e322804f0d32164c2e0879b0ee61e8c37f807f17fe08b42ea86028d9315ec4559223132d197652b89d50b7e1adc31d89d9107d) (q (ReplayFast.packedGroup 6 0x1c62b4807081bb019c06e457f82b62fc2039c05700e515ee0858e5c8a0f115481e42a190120a82202c507080915d60718c628ac70ccc388453981322fd2295c1111639132e64b90be8937087c30544678ce647ac5a89233012e02d423388971a021aac0a181eb215d0a3617a8b05051a15d400f80232176126c3559273215d126e3968d0109cd12661eb8e5a88d71ac49cf446785ea1efc1fe94010a6a2b72232c67305ea494a224c4c720fd10c60808f2e884f069468144259e420f1a20ec2af1e990f462e48ee886bb03dc422855327fa18141ae439b8b163e24933435d99960d168058c86862b4ea47a283c2861b08f48fa42f7896e50fa15bc4b3096e18ba156c6e707c2173c0459240853344f4a1693dd088d0a4e26f8c3d0e5a3d7429d80f30fb50a4619484350ecd0a36582805b16a1094e26f8c3d1eba0acc297919884a3414c25e93fc84830bdc70141fd8b6a4b6a0b8cec31df233da02cc059062905560aa89f082d7493c53841658d52199a0aac15513e90586376839b052647120aeca8f12f2093c51e41558b5a27e209bc97512ca16b44b5402f8fe64fda013c15502c20f445c28027005e1acc09b82b7227104de0aa81611c96298481b8299052209f41e88e9906f62e14013802f0ce20ab40ae813724ea19048f68f5d056614bc05e850c82bb04f40ba8e1902620ffc1fd939505be10048ed81fd06120a3447c415985ea24f20aac02702aa00bc0b08a6107a220b48d1903702d60564148853882ab009c338802f02c22984725865d02ba05c40aa816500ca201c1a286ba82e304f47b285630cca45ec33c92991d6a4b8c2fd415d804e05841e88a61005e05a40ae81710a720a4481b402786ba09040138d191cd2392c1bd90d727b204f413e932b005e10c42bd81fd11a64e6c2db835106120b7c1fc90db08022a1c9378a7e83fb107453990db14e1009e128835d1c9600bc01391a3206e04f40fe425184820d748b44241861a1094128835d04824f6409e8e6905320a4413e837b21ae2e147258253026e055422482df084d112678283f8861b10941ae82411cd20a645c2829104a2334413e837b21ae4f64725802f061a04dc0aa864109ca0a842f6860509963d7444e86d705f2173c303430d9c320ffc1fd82df08020c32212c25106ba09047348299170a0a4466891c509ca17b474593d902ba0dec01384cb057614aa1edc46712590d1e773899c84a700bc725835d048219341bd90d727b204f447985b307b629b4129858c861b15ec8ed8e330c490946725835d04820dec86b8e6927b224f416f813d04fa09442138e4b06ba009c1208e6904a20dec86b802f27b224f417c82df027a0a6413e8b850af60c342379129089204dc2e78e49068e3f5c212849908c9112670c8625264a0fea213c30d2252436c32d42519c960d74120837b21ae39a401793d9052204f414c8b851d16109c2d9860927aa09441298d76868f39a4904923f068e0ae41e1430d8afe29444bc830d133d09061ae84490cba11ac725813d005e0902235c0270ace350424d815d10f640da224c65d027a11ac0178e4b048311240fec27d03fa0902235ce4b06ba009c53086b306f219740b4817102ba00bc23581430d161ad44c1813d08920a4421393d50c1216cc1288253190616fc37185d5080e0294507468ba8c21abc15787c88cc30abc15882b48cbb0d7474c80268cb729fc53890df151d07f60fe857e8cb3235c52a457f8c961a4c31d857f14e5193651e8a27145e28e49a78a2a8c932a0453985ad152118961ed892c8bf728bc8aa8a2a8bdf1fbc5ee45d584a625ac4ba87e912e116fe4cc899b133a4c2491e45b38b6624021edc97d04920f6a2d9c8d91206232497589268b6342ec25b90be84a309444c6458d8c4a473c5034563a736158a2bdc57b147909464ab8a2704a222ea2c0c485217515ee5208a271dfa28aa2bacb0500ae2d4229cc46b0a1514ae98083fa840f3344103450b82860d1401c4505a45e026c0a18dd30071132e1fa8f0488d70394892880703320f1a232c5531101112681b816088632e141d09138885f18ec32b43eb8a763d721efc67925c50df651b850886bb0f440b042ad970a05c473786710bdd094e129824912e90a564e889dc832f065c128825312e90946480819712ad06b616f83e882c306b40178161052a392c1288a570ce6488c5218a032512288a128c673148228049448a2082c306b40178e4b14ae05841be92231346290c501890d144506b65c2837b06ba06b41568251213611f4242829111610df65208a9914024ac44d042ad805e009c1ae8e4b06fa17ec017802706ba06b4725816106f62e14359813d073205ac0ac8143055a00ac15b842e86fb265453a89f1256228aa15bc2b71f990d761bd802f052a0bd48f5835d23410ab67a682fb055a46820d6c37b170a009c1ef802f0d660b4416290b9035a20640b881431e9a1fcc9d741ada1720dec359837d07d604f472581ad02c210be2178a991dfa2952217c42f187e11cc7d887c4885f290477e8a2687d715541ce8e19219a323c75d8504873b017c02b852a86fb04f41708e4b035a0df41ce8c8b1196328c33c92e3120216ec51c439d932e160489484730cf2263c9718a2686ff29c453f80a312f10df646189ff099628f21b9c0a506150ade1f586e8851b0d449cd41dd91ce) (ReplayFast.packedGroup 6 0xf540be86e70d62172460c81fd053e0efc7c4817302560f0c20f82a0853f05f415886e7053e0a8621083d0853f0b0447641fd97a649c4352856b090a20ac7bb417d87aa0e8c0be82a111e617440fe813d281a05dc098812b025a08046948d57058e0f0c2108c4b0c1238444dd8e73095e4fc450441fd82fa0b641ea82a10ba223cc6718b9902fa07f41df844711e60f542e88421061a022420f80f70772080421982d3098212bc7bc829f1cc6205a1dcc4011bda2314215430d8c12242c70842a187aa05f435881fd077e081e261885283fb0b1c0be41958fe6335c25c858a82fb0f5421983a3077205f447985d1185e06540bb820103fa10847b48d7511a234a20fec17707864f6c366419591e61744617843319c600fc6ba891711ce01e410086d31bd905f60fe83b907aa1ac41df930312120654200842102fa0a841ea82068543110c2d982a0832b0f541b3836307864f6c7b4830d01e608f472c819502da08640608eab0b5612ac66a83eb986235dc6e68e151c02040c9c0419587aa4c0c725819487730b040fe4279a8ea23620cac3d5032a09e20fec3d50746511c21083b907d623cc2e881fd1ed24eb20fec3d5185e378c20c841f086607f467183c1007e20ac4128f5911c90fae1ea83b9288e1064210841f08021ac41df89091ed2501c990846510f6327c72584010fe21e3425e811b01ee138c1f544659c9616c21dfc6a5111d0ee6a23841907aa10cc1d18e51077223cc2e88c2f1a5207f40bb820111a235d20fecc2f1bc6041469481fd120a034c1188f511c221c04397852d0a761da4705835a8773511c1df83b9055e1ac4232866f02da056c3f9825a8cdf1194a238419084210040be45b18c124f548b787f082fb05f443d8e4b0cdd1196a2383d50832394421085b1042e119448445b187aa10cc2d881fb11bd07f66948c2f074624146719101023e45020cac3d5032a07f2486ce4b27a9242e48889bb02962472484d4030b152406725893491fb0f542d348fb8066007c14e48f99b8a148c6e648ed8dce3caa473c223044234a49ed8d5691cb372c6f18327185e0b74082835505fe447443c8da4918f392c6f648c5918e19e446248df8c1232ac4888c311aee35647e08ce491af0f54160844691ab2a3c54a8a7f254a2a5a469cb111259234679980052861233e2978f5c919b17cc6c841fd951e29fc4bc81fd125122ae0ff8f69042d092e1258ea08fcf4f7c9224661898e19b22c0ca73029a25ea232ce4d2795108e4ca814d12690f1e1c09087215e108c232864103d6050c63680b516a107660ec8f1a875b258c8d641958fce108433880270b02065433083c70582506a0cac0f1075a282c1e182b50b1e065468a4857933a236412589348cdf4f54337427984f21f9e1b1917c84f303cc078842125f21a0413c84e7006e190415a466fa7121b8a2c0c46f10ad0fae1f5909c851f0e0c14742a186c60d9c15093cb199604b475b930c8a0b05b49fa858e85430d8c1b38844853313642844207840e108420f884710f616040f68143053219bc339925305e60a8480285048cdf1604210887b03da050c20f87e709c6139407b8039055e19ba3f3d09d26420faa337c0271d52022436b87e68533108420085670d620d8c5ec84e3213a17c4802866f23ae0a62103c567040e49ac4554207840e45f41b181e8840f0c3443d83c3078e16040f682068c0b1b9c30247e98ce21b9c2d388bb1d060d845ec855109b21fa49fe46058b4e22ec1b0860517b122ae33888ab10f9230e2e490d3073a206245dc421089511b6338859309ba11b2103c2af00720a8423e895f040d1f9e92987e705b916060b6858091574e540f68064911f1aa4356945e861b4f6c186887a890f01c4447848702da1642452c381210d22764e392171371224e0c981d28f9b302463d8d611af61f346c248818bda182a147c28f232d21f68558c3d0e2a4e547d0823909ed215e42b883f134121ee2b38c4a90df19c485584df07d5215e8c5883f13951816302855327f91f9e95a87e68aaf15543388509098e45d42ec43dd81c6155c1ee441d8702107241cc40114151ec619987b080c702d414b8083090a05b4031482b80660e0c157904c9053405458348199d56464486948098b92009c2408eab21a6484488c912e8f9307b43e4447f8ce24b1423f862e900f19c426e8e84900b0b64613447f8ce211fc26e85088fff3d7c7a847f9816e48a23f7c2f3063d1fa6338850d0cce409405884f68fcf09bc14e47e58d52050c0f6939487d70fac33347db89ba00e23eac1eb245d1bb690082cd16a110fe37686a9087d1f4633893f320c2137414d42a1a7460a823e7c5571d491f2e0f587c982a6085a3e0c67109b214bc284476782163e923a7d1ed22060bec01c471182be4d52376c4df272110fe26f8c3d100a27bc21f46cd82564cda364c61b172d1aee9cc88968d6f1f54739401b83de429c624801a8c5f18bc45b46939e823c5410b468d91c60b5ca144345908a0d14758468b8b9a3ea22fdd0cf0b9217ea332c2f523d62d442c68097017221d44aa81f10a5519761b5827d0ba9193617a91a08c5f0bec4aa46258aaa20aa202c4df0e5a1efc35484048bf7137c3388567090242749ca8239121517568438e9d23d516fe8bd859522c916de341876a8ac70e942b145b38d623f322c6c6412225)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ac063861504ae035411082250df21e1c76f81df06c6094c22b86090ba6134a129c61500ee0f8411783a3014a184429b8de91aa62e4c1de83c1111650b46e28ec31bb508ae1f081531ae206841f0814708323d4437d8707040208ac8878253054214ec5ec809718f10a861f08d7884a708040d083e1028e10647a886fb0e0e08ac88782531ade31e429b809717b1094e1f093810582357a117d00d0ea908ae1f08d7283bf051c03b815307c20d8c1b381cd02be077c065810301f6041c6c98c81012e03045ec84e90a6e14ec6c68d9b08ae08ac80d877c845743f41608d6283bf0f8403b81cd028e054c0d0820106ce3d4437d870703be08ac117809904262f6441e82a10a6e35c4129910f1ae5094e63e9381058231d2117c219045606847a887030f320f8403b81d30b5607340af814702a617c41b18367012e03045ec84e90a2614dc1178d930c42151a117c36307c201dc0e6815f06ce03040d08f510df21e1c6b784e908ae133a115c1a11ea21bfc3a183e1040210cc12b8981044233d40d08f510dfe1d0c10084331302077c37d870707c201dc0e6814702a60d9c04c821317b220f429b8d25045631a4633938105823182115c03d015213b469341df83423d4437f87430df61c1c1f08077039a051c0a9820106ce0d8421988e317d214dc29d81df0456084c1178981044a3194698910f1a6508be129822f1a0a341c8878c5e84a701dc16087cc83bf0f841b0814706ce238c5f4853b0a6e144c0d08f510dfe1d0c37d87070df21e1c03b81cd02a60804219825703be084c15082531afa35ec6bf8c7b08ae13b426742a19b2e321401e910d1b35094e033833708e241dc63f41df8342080421983e106c2051c1b388e317d214ec29b815304a60b04150414780ee054c1f081a104020d8c1b3843301e6087c11f8239047a112c0e98f950dae08640608509093e10647a886ff0e86095c6b584331ea21bfc3a182570dfa019c1b081df028e341c8d3887083bf10cc7a886ff0e86095c37c87330e4e1bf46b78d711a8a16cc770841103bd094e12984198206041c6b942539ea21bfc37e874304ae35ac19991cd1a0a16cc681415387c20684100836306ce10cc04e853317b2087c11f8239047a238c10c8217189203040678f8702a6094c03b81d3059a0b04255860921c6136c01c826308320a8420f91cd1b5635746b5441f820618140838f391a910a861508103020e358a150c0671ea21bfc37e874304ae35846b18d3f054235a220cc41f1ea21bfc3a1841904ae33f220fc103020e341a20ccd2d1a1e348c2168d2084a70b6412943eb9c96280a129c43304020f8404e853317b2087c11f8239047a238c10c8f870582068412983eb17da10645fc8bff17fa3b1c2b18740883305f47638c091efe30121f5cc1f186a2fcc7bf8c0084a70f8404e853317b208f4219823f0472238c10c8f87058206846168201059a306c6098be717f61d9c601417d8e7e1cd409381e1005b174c304401d804e05f40fe817d004e0074016914902e6025c04c83d50c7a392c3fe417d804e02946fc817d1c96217c68d8f13106905f67b88421083e154c47540a588320f544718e4b08660e0420c8da907aa029442384470402009c0fe93d5034218246f88d77059a0b641128db31aba30c2052c41907aa111c1e183d512d24a3420c80a51c9605f41298e0719f232741f58dfb09da12cc70643eb94a645ec52a417d92d2009c72580a506ce0e046d483c321d20be417d928d191e207440683eb02fa23540ab884f26f245ec9c243eb8ce24662129c7e907860f541f582528847108c4c240a58be20d9c1a683c307aa43a417c82df12d2106422586d707d6199c33b829f233233e472580a51346281c34440a5804e13846498817014a24fc41d8978902f17e452444e192ea0dcc52743eb8d521a8c2f38ec48787138416084e107d60f541c08da9251a10641e144e187aa41d21f5c3811b52009c20c8817251a079c0f58847070236a440f86e7218a43a433183d505f62f6429884e100720b0416c930302be075487683ea902f3fb40fe43c3a6060f0c80e923f09c62f623f4d23f058249a2369c16d0fe51b3611f88508d2b3904367424b828a092a340c401114919be915807a826f256c09b4605820e040c6bf45b380da025428e8f028b630c9c8dd44858dae1442232cc47088709bc013829c8527225c1fd42538ce20a4c129442ba15e1aac39641ad8d2a06b476743f3869a27821e8c5c921a50c5e94f83170c550ee628a84eb1ec10d761f990fa868b1c9c3bd859f0a4625848ea433b808601eca3c81031ac50c365ef8ca7061a303c0d88be4861b329c5ea8bd685a7332460681a51a0d0b1e4b18173110e387a153c12b0f190a8604891a6853f14bc34041fd87aa05f437381fd053e4c0c150817714d6181445d8ea90fd20d12150c17d05420b6447e42a187aa0a7c981817d1ee2100421082a10c0a22ac65582a6854305f40fe829f1ee210841638bd906c6107c2a983d52606392c2898ded15ce33645ed8ce1197e0efc169833b05410b4e57393db0782066474a8cb92872334c048822119ba010419694aa858f0f542d3817c853f07f40be86e707aa0ac414f817714d6238c45d8ea91cb61fa41ae429f858e0a7a150cded11ee39cc470429f91ae10641ea8e4b1ca2100465587f083fb) (ReplayFast.packedGroup 6 0x1d567fd902280df01bc348d4091b8d106e1028d5080df02ac6e4851901be1a443c987910dfa1e24383806f1b7a044408a8c8d1abe30742768f730836408a037c0ab1b920ca41928dc11b761d54646806f1b863f2c2518c1c80df457c7fc85d30bae08040378d508eab043c60e8d5f20d637fc0d08f251ffe3362348c0ab1b9203e42a384eb0d1312846e14665815637246e68611191a043c60e86652812371c25083b91b85199660e80671abe02ac6e4851901f21e3c31ec63d1f7206847928649a7b6354231ec0670f261e3c37e82a5000601ea310c49f1b9518466af808f015637246e685190c220a940338089183918460558dc901f21be43c7854709e2370c24f8dcb0946307401e8f908c0b01a4688458199b215f62a98dc68ae335447238d10838b07146884563888636ea2a9c201040a354409691dc8aa342146a840ab815614e61598dce89c307047b44471983a357c06f81168827068479281af1e8e3362055c0ab079f12f46e54273983a357c08cd023022f068479281af082502ae08c8dbd0656045c60e80670226323401e808f1abe03e485e86f90156373429382270f5102ae08c8117022632346af8c1d007a42f437e80671b7a02ac6a882211ca61494121c4a71b8902ae37d87070df2090c6e181191b7a0cac08b8c1d00ce044c646803d011e357c07c8273162e1ea46e082231a2204cc05584ef1b8e178c61d81ff0402152c1fa8dba815702ac05483030402447c6dd427381be038406d85250a4237146e38d430bc615447384243823236f41958117183a019c0898c8d007a023c6af80f916be12746e28525079e372c85e86f90df61c0458b87a90e0e1da46e082270442088c6e68d511a2209cc6d08f9d060e090a139c11704e607549ed42738266045c06f80db240e442c1e08beb08c209cc73289bd0bc215c21e7c49d1b8a149408c8dbd0656045c60e80670226323401e808f1abe03e406f83cf1ca61bf47a58dff0837068479284139ed233621e7cd5f044e37343138fa08727357c60e8f25035e3f4466c421b8826519c33b877f27d1084610d82df24b9082e0f782f5079d07b60f6856f2729076e11e904681eb48944e6407580ea25ec1c98a73083603d452081db14422a541058027139616046c4846f23fa1554908809f0422083c12481d712564e7482f420b804e272c1c980750b0203d4520897b1522093c53981db14423a3c659820b080228040eb91608727138420d80f503b628841c984710cc90e4e0ed8a210702106c2708405210e2a24200839289c3106c03a81db14420a34238c27d083622d454a802713964da42b484218ad631b220dc0f51482268420d83511531106e01389cb134203d4520807512f62a549c292a0879f4e7440140758842076c5108075080203d4520840b14020e041fd81d7079e181454443cf8802076c51080f5148246c42058a0080eb03d452081db14420e4c54481ef1532445c4d08cad189204f403a83910d224d421c9d26f15010dd692f90b683b7108407a8a41080e1adc2a940f583b628842b1837501ea0bb42b181db14420dd41afd08705ea50043df858d07fa14d472c853885db19cc17a94010f7e14d41598e5914b503d654c83750ac60e4c1af94291522076c51082ed0f7a294c2a183fd03de2a2407a80e10aba0fe435586ad01e2009c223844d0c1e1b5c2fb831d04264c1c2c78ced07c251a4539439386ea076c51085630ce6421c17a86ab24a50dd654a81db1442106c2b1867305ea11c4978925283b7158c1e78a0103b62a2401389cb06ea24ac6ec8a9108d64cec539437583b62a242b183cf140237646fc8a9083b7076c53983cf1b3e28020edc4210afa0f3c50081db26ba3c720edc3cf14020dd42b1839309c2076a2bec5730b02158c5408821125637e454085610ae619242be45639342009c4e583cf14024a4454a43cf8c2202945108563079e20b44e58f13270a2a52308c0a51442158c1e7882d13960dbc1b1931f1fda075c3e343cf88420f3c0528e7314410f3e09e83cf116a07f2302d3571501158e01389cb014a28842a9c36f12f60e442c08145125604f42e690bf151231bc54044e185be11c613e83631fa9108601389ca883f497c10b44198c9a421c1a589b68823040c76b43bd929205344f842a98bc6486a150c45509de31349af80a884a714b4776422b8392077e2c38ddc802f14943298f7b22b6005c003897f0925054e0499020818f0f841b38361018e208c296815311c615740458849047a4c4a0a9d1491061051e0818f3f1ea5031e0a380c707c20b646034147818e0f840a382d9185245240a94147828e031c1f081a1040210cc871822f2846077c3c087830e863b241158ec7044a2012117c2d91866194c1608c1c83bf08fc1f0814721c6115c06381a1040210cca1187810f061d0c76481df04563b1c11182d9045e2fb2115cc2d1c1e0afc1658dc922ba36ba0efc1a10746077c7638c2d1c1e0afc7b18dc883bf0e8c069822305520b645f683bd1839054e0a983e106c60d9c29b8bd9047e08e411e844b03a63e5436b8219093e4e0a0a3c0c702a60f8461540c782a60f840d0820106ce0d842198077028e077c20c8f510dfe1d0c1158257044a08840638d551bd60264819883d0a6e38246fe9381045e0ef46e340c783420f840a384191ea21bfc3a184330402)) (q (ReplayFast.packedGroup 6 0x8040008dc30006357c17286ab0d4e02ac6e480f901be2d7c08a810f1b7a323402484f11ff2063c385870d0e1e1d0c3b487991eb6373c8028dc1086a0ca412e825706b206842a080290c0a252a000c0cd183a000425c8dca8003033460e810f191a04546de80031abe0b940558dc901f2037c30e8047040208142308d511b8e063c72f851508620f941fb8001000e1d7c6dd404783ca033460e810f191a000c6af82e50156372471187450f320954023845b08ba37146e384ed12e509560558dc903ca357c00182e51c461cfc383861d019a30740878c8d022a36f407c900901520954276845d1b8d0b9611282231b8201568858d10808f043c64680030d4e1ab406d8b5f008e01146d08cd9025e01520f2cd5f00061aac35380df16be06840d580291a2103366af80ab1b920b9468880cd1b9607942508dc488c3082439d41e58b321eca08dcd3d1aa103366af82e51a22088c03b847100ce000c0558dc901f2127c6e28517023604446de8f530dfa36c46dd8277019a02540488dc71aa204e40f240cd800601dc6af849f1b8a046c0888dbd00ce0b9468882230156372428b80f908e23d4c37e8db11b7609dc35680df08c2370415e8dcf07e23f0c09c8c9f0199118603b8d5f093e371408d81111b7a02ac6e4851708e2019c58b86f900dd0b9603b847100ce357c00180ab1b9203e406f910b026a3d140cf8dc107060b9466c81d5007e127c03d8dc50df2145c08d811103ca36f46e38095162d0b9600180df026a067c1bc83830702442c6e08f451abe07046a68dcb05ca08047fe8fe126e10b9611280ab27763722138cb5f034200a479242558006038406d82ff060e0c0c6d08dbb04e2018443a82fc8457174c115418f80061aac35386ad01c22d7c17f8303031d08ae8af8dc6831f4e4c6dd406f9ea63072008c02702f50026013812f0455000e3b38dc304aa372c0048c1d0afa32346af81b50156372430e81111b7a019c03780f901be036c5af86891b8a145c0c78dcf06561a0c6a380111df61e3c6888003007e010458b87a9240e33646d08dc1044204ac1e08d5108c232d42f082e4831f09546e58009183a357c0da8f53015637242be8c8d04aa372c0048c1d1abe06d430e81111b7a03e437f87430efe063c6e0477f81c63f9a344c6890ecf09546e58009183a15f46468d5f036a02ac6e4861d00de0acc19d87030f320ee46e384632005160628a8dc68afb357c0048c1d007a09546e5806f0156372430e90bd036a1bec37f87030e0e1d0c3cc8baf1aa216046e1857d09d213b43bf457d8156372407c80df1ee602a42a38cd90a2a15f22c0c009183a09546e5803d217a1c0c3cc86fb0e0e02ac6e4861d00de037c2788ff907723dcc2c0473b8aa63362004c009095e3712209c4a31b8900260878c8d011e357c08a8dbd04aa372c03780ab1b9203e42098dc3001213a42768dc708ba50cc15485d31aa20814110873b19de078466c811d024e34440de8f448e77145c036861d0e761ce4399879901b21cf4858834f04b900260558dc90a2e357c0878c8d04aa372c03780df12e61e4c3c88eff0f121c1c7b98cd90ece00242488599208234423b3c10f191a357c7b98cd901f2037c054876704021e2e10285d318863542209cd5f021e32340558dc901f213c402489730f261e4477f87750e0e34ec3dc8a29015234442b98cd9040247da12ac06f095637142098c8d04aa1f1c6e180ab1b9213c43c547c7897209523c5cd5f0156372428b80f901be3e849b886150ba6151c3c887350f121c1c3b390671ee600146e38cd90bc6154c0e48f471aa233cc0f0425580de104c2558dc51abe046e6468c1d007a02ac6e485170b5603e408c811b04e61c2439b87410f161e4c1a690230df21c5c6e182550a8e2ebc27484ed0f0735443bfd4371b8d095604780ab1b92145c03680f90c2a39c42e9876709da371c2f18d51040a088412b81e304aa1ea23b3c0f901be3dcc05490670b011c5e81186fb0e8e1be43bd803d09e240ec7b98e9b0f7119ee30a8fa0882701bc255810f04e60acc25b8dc28567357c0888dbd021e30740558dc91b8a145c03680f9008601ec37c87030dfa1e1c3cc82b30d06373c8028dc1044a308c82a867b1b750ace0558dc91abe04446de851700da03e47ee854d1b8e18548628d510122088415e8db10ecd09ce6af8413183901be03780ab1b92373430d8d5e80df37340378dc5056632346af808f00da02ac6e4851901f2089c13982a51e061e3c08c8547183a13c431ec4bb1b8509ce13980ab1b92146431e8c1d022a36f419483251b8236ec38b87930f223bfc3c486631b8e115c2768d13189a13342cf8d510ba634441fa81fe8e2f02ac6e480f90a8e13b433dc6631b8d18f611382730cee02ac6e4851901f2038c08c87930f4e151c27484ed09e2371c6e18f990cc6174c1978716823301dc06f811884e7373c31e8dbd022a30746af806d0156372406f82730cf63b543c981198dfa0462139cd5f011e02ac6e480df054a1be4139463d811e01b40558dc906561a0c2bd8d5e8a7306849ed42b380de37140368dcd015637240888dbd1abe14e46e380950566373c19586830af514e631e80ab1b9204446de8d470a7118f66af810f183a01b40558dc90a3203e43c7863d022236f419583250ecf373c332c6631b7501be6e6806f0cc9) (q (ReplayFast.packedGroup 6 0x357c09a8dc32196114c62c8dcd0a9e182c10f8239047a354468881270b32062c39887a1022d04d66af80f91b9615cc00184fb1b8e115c09a8c5903b6373209ac4fb1b8e357c07c8dcb09d215cc688859908ae000c62c8d131eea37343c085d30a5a183c73582391936354208cc9a9204503e627485730b0e370c25f8c1d01f2357a08bce4b0b8504562608c1c81f3040c0218003094a01ec6e280f38df61d1c3dc40f192223732001c0031abd00a60bb817302621622003c7790051000e0018c1d000e34440d580aa819b13c47684007800630740038cd9036202ae2618dca800f04ac0d08003183a009ca068fff0336282c1034003834201dc0d781b51e4a33646e5812b04e63734001819927b603cc6a88fe32812370c6e384a50bae22cc6e44003800601dc0da8dcb04e637340d78cd91e4a04ac08181a11b8a02ac6a880f9000e00242b9858723ea370c0218453004e05cc4b18057191a08141508ed109e2371c2748c571b9100260138176800f009c11d83fb0256077c6e1819b078a1ad499a8d5111f2373410c8573040208ec6e080f11b8a089c081806700ee0334004800708a6010c11d8dc10122089c0818067022a124c08b86fb00f9045e1378da108a637043a384790c8a1b7432b41158efa3bfc3a38f030f720ca42748e2f1b7903366e280430206033207cc077022d0336836900e815701dc29c8f24806313b42a3400380ee06d46e582731b9a06bc66c8f250256040c0d08b5f0d4e1aac0018c8d007a02ac1dd838107060de40ef8dc3019a371447c90830c9200f46e68227020608141508dc7013a075c6e0803d1b9a019c01880f9001336ec197800881f3023c17e866305fe373c0538337126503369ed8d51040a0a8434840ab80ee06bc66c8fad1e49021e0138178806335446e680311b86017c2c38179111a114422e84911b8e1df42eb878909a500c62298bc5092100a63818fca800701dc13981af19b23c9408180670342000c7d382351aa2024411d8dc101e2015c04b8dcd044e04ac1c0838306f2221c0b98451040200c40038dbb065e0f9c0048a130bae371c2318dc511f21bd2004c5fd07ce02440f18739230d001e93282fc80071aac35382708003036c06f80030d4e357c2be8c8d021e30740038201000206840d7839319b20de402b82c6800315f4646810f183a019c0888dbd000237346af82270156372430d80090a32000c07c80df008e36ec01482ff1ea60a4437c86ff0e0637043a1879906ba097c76a8d51069e3ee2023c067044e14646d886fd1ea500a62be8c8d021e307403381111b7a00046e68d5f044e02ac6e4861b0a32000c35586a70d5a03e40708b5f04ee0bf49c983f11aa2370404884350ea5001e2be80071919002600080030d5a174c2f48009040202ac6e480011b9a146400180df027247ec0fb8dc107ee0e041198dbb005232340878111183a36f46af90790c3610d43a18f0f03420e4a014c003001208048fd8dc10272037c0fb83f71b7600046e682330156372428c80f9005236f408a8d5f183a019c08c8c228053000c00482010272037c0fb83f71b76024c8fd8dc1065e00046e682330156372407c8047183a357c30d8029086a082412f8cd90342014c0e84047815637240008dcd0a3200f4a5540099abe001c64680ab1b9200046e68519000603e430d8227008e37048858d1100aa370c04386030f4e1dbc39587452126096466c8f25035600246e54087800237342cf85970c42371202ac4f126c23fe2023c0011b9a089c0558dc90c36001c646800301f2037c014825912ba068421a8dbd022a3c9409a8198805300046e682270156372430d808f0a3203e439e87450f32151c36e84ed1b9e371c331832f0c221ea40368dc4800f02ac6e480011b9a146400180f9021e044460e8dbd1abe019c30d80072216370422384350652257439e83651f72218c6a8905f27b5001e0558dc9000237346af861b021e03e46888f251cea1d0437e806e8003000c0558dc901f2357c17280011b8600a460e84710676010c37c86fb0dfe1ccc3838743010e35440038ff900f209646468615022239c46de85d3086a07846e0812700a9001e9b88047191a357c0438d510406336402b8003025e00046e1802908e20acc0558c1d06761be43c380071b92036c2e9915f1b8e118c446905721ee05ca043c0011b8602ac0148471183a0cec37c8787000e000c6e480df027207e4842822a808f00046e180ab005211c460e833b0df21e1c0038d5f0006372406f820508c235446e3813903f2174c8af4029800e00046af800301be043c6468029040a08246a88cd90272397c82e81f900a605ec0e881c9219500a60008dc3015637240878c8d000e000c6af82e51ff21c143998029221647ec9b88d11039e3542014c0ab1b92043c64680011b863fe43858743022a36f400380031abe0b9435586a701f2037c5af8dc1088e10d4043895104ae00a418a8d110306250a003c007008e043c10c4047800e354410080011b86000c6af82e50156372407c8c1d08e20cec02190310df21bfc03c8c8d0e661d0c08882591b7a185421a8e711b82174c88581e1024e3442003c2010002370c0018d5f05ca1aac35386ad0156372407c80e116be001c60e847100ce0cec81886fd191a044415980af016236f49c98d431b76371c28a8db0800f) (ReplayFast.packedGroup 6 0x16ac0788d1101f2049c60e8087037a27a41df8588824f354400286150006408c37f8743022b2ebc6af40f981e234440958201000208d46af80f91b8a114c08a84f109de37246e38bef024e30748638dcd0bc63ac417c92bb2019049e0de93da822b012400181f91da230742b9808681f3357c0788d1100920804002861500062d7c07c84e901521c2c3a18259044e08946e68dc10a6e43c488583c1267103e66af80490402001430a800301f202a4382870b0f0e1d0c12c80d5044e37346a194a51b8d03e627884ef1b92049c6e340f181e216646e280050092080430a8003022a02a407c870a822b13c42538dc881e300142d58c190092080400181150f021c2c0788ff9015237146e484e909de371c72b85d3024e3544114875a824f08046a18dcd1abe431c0c741158402001430a800301f31d0c73a8d5e81e3114c0248615000634ec2488d131b9203542928dc71b9e357c80482ff206a36f41818664800b000c00280f91b86049c0788201031613a427e8c8d009204540fcd02301f640b20c5c005024e14a4000855c82f726c444e40f1824e001400080f109fa3102078c0f102f630740bec08b001105ee07c8dc3000a129c6e28c8d0006408c37c877b097a372c6ce8dcd0df61c1c03b81270a5203c4000817b1b42157427487ad237e0bfc1828dbd10b6113c11e8027114205da0bdc0050006049c29480f100020174013817b0aba00cc274829d05fe1eb2093c005024e0f3a09ac12b004e415a093c0f1024e021c60e80f91b86371c22a80050006129c6e2851d026a323481184ef02321be42ca87871b9a1334296823d209104d66e38005094e371428e80f91b8600040788127010e30740218067012a025c09a82010426357c6a88103217a431c11086f91b9a1ea4296823d02c70c8c07b413580ae03c4093812b0021049e6e380f91b86001468884bd094e13046e58dc5183a16640218d130f0a1c0c85e8d5e80ff3074001807e81f312cc002cdc9026a372c0b18004806313b46464005800a37340788d5f0062021c0be8d1080bf1dec3938491002a062a018cdc91abe042c0028dcd024e370c02f81350006307407c8207191a07e481181e503a61c0c11e87990aa6371c28a8030840f042c00180011882081627484ff1b8e145480040f9983a37246af80051b9a049c6e1820103ca03e464641e58216000c01e90230df61bfc38387430152443c5d784e90f0503e61008c1d026a372c6e482131aa208849dd4005826a372c6e480f101f208040028d11010e30746af82272775001607c82011b9204d46e580030462165c0f28c1d040a1c9c0c58d5f000a31520f2c0f9040237240938dc30006128c6e281e51abd0816001810705a903e609a80f101f21fb400441f981e2000c70c841b118103e60938dc301e204ac07c41c98216000c3ff4127826a372c6e480f1000607246e686170a32357c0938d11010e3074a3c90c70e0608043cc81e31ec1049e113810b0a32185c0018597040a180c2e981f91aa2049c7e78f310e6208043cc81e30a8d07e6001812d040e078c0fc8547046e1e4c8088dc10e5610540c642078402084c02a8c8c840b042c001879f0ede1e543a28547040a39d20e4cd5f08de04d407881c91a2208f4043895f0989021e0958053037a021a0e4c1c9183a05f60458223026a372c6e480f10006009c0bb940d040204b4711817d1aa107260bf8dc9026a372c30e810b01e2000c03b947903a61bfc3a18e750402002209ac1c90269081610081e2839312dc0e441db983a000c7e241c983b607046888d5f1b92072460e87b30b3e373428b810b0b56000c0008dc3008651e422990690df21bec37e87270e0e1c5c64682051aa2084c86292d31f463102102c7b30b42088c033810b0122049c1e586ef06ee18fc32b91a7075107de736903a83cb042c30d83450e7a39d20f1c00109d213c40efcc411919076e07885d083a3130c60e41b1872e480a0cdc619222242f207cc0271ff903c607c8dcb01e237240e88dc303623714262819b02d316640b481bd1a2106c600184af183a51e4381879902c60ee4348419b81f207446e18dcb01e237242b98003033637142578c1d036251e20cdc1d11b8603e46e580f11b9215cc001903b03361e020e8c0f91b9603c46e4857300060004240858508fa12ec2508c1d1b8a073c6468c411abe4ae430e81691225073e00190230dfe1c0c3a18799039e16546e68d5f0c3a2ebc4b98d5109da0aa46e341cf8006408c0d8c6ff03371dcc0b185c082d316542cc8dcd1e8e34420b1c61d1abd03e60788dc90ae6161c2c18dc301f213a40b18003008651e437d87470f7204d62558dc481f303e42d580030b9a429448d40f98b0e370c0788dc90ae6000c2558dc508a604d40b48c1d008603e4a3c41698b06081a09ac5871b8612ac6e285cd0b06000427884eb191a31046af82010426354409a8163840e307209ac2210216000ca3c86f90dfe1ccc3a182590c3637347a38d110b3a1764a1e40f9a2fe1bea078c4b31b8604d46e3845501f215cc0018001097a372c078816902c63104646804909de11d43b887790ef61c0c8118c1d095239dc6e291b51a2103c625984bd219603c20c7c4a9183904d609a83ce81e3000c30480f0826b03e429484b30b56432c2348588822f264c2e140f9848603e46e585730006)))) (q (q (ReplayFast.packedGroup 6 0x174c3068dc300ff36749938fe880ab167c02a93db1a2101be000809b107a37340028cd9000614bc6af8c210212089c6a882030bae0964a0c8cee80ab16542cf81c51b95002625080088063001466c8003047a08e46888d5f1aa2080c73a400989560022008d4791ebe0ee2004c00519b2370c0268dc91b9615e40048d11023e357c31882230a6e314c1018d5104720042004cdc31b92372c0028cd90af201343188537047a002410b80118c26174c2f18c911b8d00266af8dc31b96001466c8579001212bc0ea4009800a336400193db117e080c6a840058002001402a80f90062370c0048dc500223444095807f1b92078c08c91f7183a08ac0378c8d0a32145404b805725a6415c6e68dc702ea118c1e980c48233432c318823d1d5d01fe0048242802300c46e18055000a18540018001002204b46a88119183a010c0938dc900fe1bfc3a185551882357c5d78c8c824f046460e8011001237140188dc300de146c8f88dce8233004407c8031026216240be411589523712008c17f00aa00446a88115183a014c013808b02e504566af80311b8603e46e58055000a1854001800100ee021c0e986ff0e862ebc646809700ae4b4c620817502e601c452f8160802300446e6823101f2372c2cb80091b8a00c46e180050006357c31884a9183a010c043819b0df21c9c65e818c802305fc01880f900aa20748f98589022a074c0298010822b05dc0ba805d1cd1021e02190bc801300c407c8dcb00aa001430a8003001215cc2c48131010e34442cc94250f361dec39383451a26326c6e685511b8d021e0028009006203e42c48131219615cc6e184531b96015430a8003000248fc6af8d5118b237347a281bd183a010c081807b0df61bfc3a387430f722ebc27481de801301540438c8d001204d46884009822a000402a8087191a4b4c33a800501f2372c0188dc3000616642aa8dc90a1207dc0048d51025a421482f4087822a001404385551b91045607c8dcb0062370c02a80030002310464681271b8e13bc08a8d1123ee3074674902302321be42ca87871b9a419c6af823d0f1504560938dc70a3a0452093c00100aa3104646848b01f2372c00286150006049c6888599022a23e46af816928ca35420b4cdf3175d049e07c8dcb0062370c02a800323ee307481186f90ef636746e68c3b024d045607c8dcb0062370c00286150006166480787810ee6392c2e2408781f2372c0188dc300aa001430a851703c604040378547183a1e4c0438eff1a76344202fc4b51b9100c601884b31b9100c62508dc501f2372c02a80030002145c0e780310f261e3c37e81691b8e04546469023183a021c6888d5f0b32088c02f411589fe3102018c4a11b8a073c0f280f91b96145c00286150006081c60e8107045200c42a38c8d1b8e13a481186ff0e861dcc72585c50b2a37341548114840f12840e7817d80aa05f20f2c055004e44da018c0050c2a041c11480310a8d05a607c8dcb00aa001430a80031dfe1bf46898169183a408c6af82071919073e07c80550002073c01a845d00e2371c8398c8d09da08ac25d8c1c839f15cc6e284bb183a041c0f2810701f2372c28b80050c2a08a42a38c8d09d2073a115c00320461c0c3cc86ff0e8603ec02a80050c2a151c28c85151b9a371c8428115822a3542114c0550dee37240008c41000a18540838098840b000c2518c1d020e08120f2c1db0f2503e600285c900aa173c004406f80aa001430a800303c651e47af8f6080ab001430a80030402015464682131abe3544110806f1b8603e46e4810b04b21d0437e9479183a02ac0028055191a0794001806f1b8603e46e48d5f0426354411086150402042c12c87410dfa51e460e87450f323bfc39e85ab0c6208ac1148dc502d240ea114c2291cae151c2758dc68457000c0378dc301f2372402a8c8d1abe084c6a88221000a1854100810b04b21d0437e9479183a1cfc39a85d3219650f40438d108453146c28a8dcf0452371a0f2c00300de370c07c8dc900aa32346af82131aa2088400286150402042c12c87410dfa51e460e87450f321cf427481e50c621ebc2a3851b1b9e08a673186631b82407c6dd41e5800601bc6e180f91b9201546468d5f0426354411080050c2a080408582590e821bf4a3c8c1d0e8a1e6425683a71b8903e60378dc300aa32346af82131aa2088400282010c2a000c2608c1d0086040c8e0406f80aa32346af82131aa20884100800500de127407c81c1896a307207cc6150006040c12c87410e861bf407c8f4f1b4103e67df850316be3d2418983171b7a36ec47c907880df01546468d5f042635441108201000a18540018dc9021609643a086fd097601ba04cc4e909fe16042a34055800a080430a80551b8603e460e8d5f013237240c5c0fb0006408c0f286ff1b9a1d0ca0e4099831635446af80f9183a01546e180050132063e2588dca8133026407d82010c2a000c00090230df61bfc383874304b2336c1128dcd1b8214b461088311b76152c6de418b813e492207cc0550c7903c625a8dc280ab015407e8d5e80ab0804002861501e2372c07c8d11031612fc2568dc91b8a145c02a418b840218540018c1d1abe062c73a40f981e2372c00282010c2a000c09581c11e8a373407c8c1d1abe089c3aa418b8e821bf481140f98b92021a078c46f16be) (ReplayFast.packedGroup 6 0x80443080f8820f16540028cd900061bdc7258dc30af2045c6ce4023800a33640068d51024201846468dcb004613f427f8dc91b86046c60e8107019a1c7a08dc02300c2323427f8dc309fa37242748dcb000a33642578dc514521dd43c989731abd03361018d5e8047001466c8533001a35440308c8d019a008c02884e7183a174c69e8d5e819b046c6e18061191a000405f82011abe001466c8dcb001a354409080031fd21c841108c531b92033411e8126823700340308c8d000a000410b90728203007c1c490af017900360308c8d013a000408d8dc9001a373429985e3047203dc1918101040242140fd801f027202fc05e908709d20bfc41e833d1b9e36f428d85b68203046c6e48dcb00c232340068dcd0a66178c8038dc3000a33642bc804d020234446af861d042904060068dcd0472178c2998061191a02740008c3b026607fc08091d127a63f5c988410180c232340068dcd1876357c2f181ff026614cc8038dc30472000404e80f7023637246e58051020213a4280813f05f218bc41e922e827f001466c8579009a114423184751b8a04c63ba879312e504060308c8d00a200346e685e303fe04cc11c809d27da3dac3ef400d823637240308c8d1b96131c0028cd90006185c01081311abe089c09f810b04b21d0439e872b0f3a34246888235026600346e184ff02020274000816101ed003608586170006089c12c87410f3a1c8439e809d098e001466c80011b4e002c006810102c60a92098c061191a131c08d8dc90042372c30b8519000a3364001820120ca13a427f8dc30af204c42a387930f3a392c2e34131823637240858d5e8043307408380208237018464684c700022d7c27e811b1b9a04c41009065183a00840818d5e826304c42f28b5f00020184646811b1b9a13f46e58175279a419437b8d5f183a431c6e141758262001485f800100c232346e58cd917de05d437b8dc31c9615e44b2417582622d7c0008061191a046c6e684fd1b96027426393a31abe089c09f8161183a040c0104161864601449f6803905fe0bbc1318cf11b760b9c9d08134827f18640028cd90006114422e84631b8637142bc859518b504c65af800100c2323408d8dcd09fa14a46e5800519b2000c8038e5709ce370c6e284511abe15e462c411b89fa178c11c82a9006a008c3208eb1018219cc847862b1e2d01866e5800519b2027c0228d5f01fa082403080151b9a046c6a885e30c1a370c2bc81311a2237d430a90c48263087461d411b9abe01846e6800519b2082400a8dcb02420884093823d019a1c846d381311b861cfc3068735027d03363a0816080c3131c030800519b2372c00180fd044e082430c801504b212d43a08dc31dfe367408a4061983a03ec010cdcb1b8e02740028cd9183a00fc0338003000200846e486170a3201ec37c86ff0e061dec39387730f3234242a38d1109d204040668dc30af236742e08dc51cae174c85f806101ee0c8c300800910ee1ea2080c77b0c2e371c00185310a6a37146e78595259a194436785c4819b372c0108dc90c2e307428c8003000a336401f807b0e061e642a384e91f32174c60e8dcb1b92001466c8003007e01ec37c87a30ef6185c28c8efb094237142ca84950c0608cc9114061800a336411a811b1abd00866e5800519b2307401f800300f61be43bd84b31b8636741214015819a36f40cd8c1d002a008403080031e7a0bfc1818562819b0b34010c19b004230740018f3c804305f460e800519b2008408f8d110242354411a80151b920404022809f00060004182885b00f61bec383910f1b8e14cc6e681751abd008600a800519b2011404f808f000600040668dcb031611740cd8c1d00ce07e48118f3d09d21be437d82ff1d9a05440a785730aee0e2c0de8dc51d9636840be8305071a0a0c13f83390dd60da422c848900424f741e181c50d721a620e2d31d125106f62508014833712ec00a418b819a3724080800519b201140018dc709da02a4384872102a20054001800519b201146e48dcb1b8e13b40fc8c1d020202a438787990a2a151c2d69071082503366e48101000a33640228003019a30740c58dc7220e443a0c5c0cd183a16ac6e48101000a3364022809f000619bc37c86fb0e663b340a88d5f1b92001466c801508de05d40c58dcd0c2a43148c78cef1aa1033625c80159b92370c7fc87090e42000c8188c1d000a336402280151b9603340a7819b095a37120cdcff90e121dd477f870509e2023c036845305d611dc375818d8502436a066c00519b2047c0908570802b3fe43848721020215e47f48015019905f660e8da100064e3c6de4175800a3364104861b031503c60028cd921261ca43838f7309de03c20b4c0051bfe3362098c00519b2080c09080031b9604c47f480f1183905860008bef0a52001466c87371f5605846de885b067a3c620b0c00519b20484110873703c2174c0008bef026a373c001810904b205846e58169094a37120b4c221012201b429282bc82c3185429486190c16373209ac003067e0d2c6de81191b8104c60028cd90442375c6e4810318a2370c30685d31a79049e110800519b204846888127183a040c7138c510e6e370c0f085d30c19049e0028d1119b2048400184b51b863fa438e8727289a045208cc1091f0903e60028cd90242148c00185950f4a)) (q (ReplayFast.packedGroup 6 0x42f47868fae801b001466c820104121bdc646400b8012371c005851d0a2a37146e4800d093a370a006cdcd004600246e3800b0a2a37242908dcf1b96001466c800d183a00fc85e86ff0e861bec3a386f91e22035428980010af2115423a84e909de13246468d3d012e354411c84f701ee06046dd81351b7a080487a928b1b4100360048dc7001614746e28515014d002e0098dcf001a370411280231b9637340048dc7012a001466c80010016307401f8103217a030c37d86ff06520cbc38387431b7a13dc02280310472323430e8d51062237241018c511f7e370a005c00d1b82016c005805f06520182005c0231b9600246e3800519b201a4005806d1a22371405e8dc90946370c2bc84eb00fd02f6036811480bf37340098dcf0a7600346e082250012371c04a800519b2000438987190f521c1c3b4873d008a323404b805100be080410180bd1aa20bfc11c80f7067e1d8c6de405f844a00246e380950f521cf4001811900c10116112800519b2000c10480150eda046412b82ff1b7a10cc81a4013801a370411280231b9600246e38095000a33640018677066e004c6e1805f191a011407e8209002a030c24e8dc500da115c7809077045e1cf408c8dbc8187019c061405f801a370419b82250046372c0048dc7012a001466c805f183a019c01f810301873afc85e405f8026370c0068dc1066e008c6e584a31b8a01b402f82250012371c04a80030002042c30e94491dae1e6404cc201013241ca009c00d1b820cdc11280231b9600246e38095000a33642bc8059183a004c034800b00da34446e2807f09d6029e2548dc880ff00246e38455000a3364026800308ea1dc43bb87870e4613340a885d30402080c91f8d50802700246e380950046372c0068dc1044a0cdc02c8c1d0026016e0848060802700246e38095044a0cdc02c8c1d08aa001466c8579009a000c781871320ee1c843ba8eeb0e7a11d427484ef191a014483293ed04020bfc08c8fe91b7a004c89083311b75016603381031d7e021a006c0231b9637340048dc7000a3364000823f001a14b44288dbb00b2370c026857908aa016c60e81d500ce040c04386f90df61bf43c3874708ea13bc6468097107a373c0a991c70442088c2e98d511a2207fc0998fd7204d016e260800c80b300340e08103000a336401f8dcd047e0004006852d10a236ec0118dcb217a1bec3838059191a0824053854b060a0b346de40598df63b3437c8f11000a336401f823f000214b44288dbb0006025c7df86f7107a094c41882ff0402373c1918dbd06620ba487a80131fb100360118dcb1b9a00246e3800519b2000c0008dc9002a042c30e8c8d012e20f46e7800d183a00fc00890bd1df6370c37c87030d06016c78887991b7a0264060912100b20bfc6dd8da104ce0cc2006c015191a008c6e58dc9021637340048dc7000a33640068dc50976370c275813109d628a2006c001012e20f46e7823f0012371c29b80f7067a36f434185070019008e0118dcc80ab3bcc58b8760802b001466c82090029008e25b8023096e370c0048dc7000618543138dc900220742011c4bd1b8600246e380031b92130c60e94790df21e1c016915e80433e5c3044009801232346af800519b208240118014801300240668dc48013357c06184fd1b9213a40028cd90042370c00180091aa202440908221040601fc02a80f9013a000419180f7047e370419b832f0cc6373a03fc51708a601b4085804d0f523c0c76c871d0ee23bfc0a78477031a0baa004c055018614040048b5f0db618a48624055818613f46e480211b86145c6af810b09d2001466c80031b9a01fc113861b04b2151c10187930392354477f8c1d00aa40ea07cc0c309fa372428b8d5f021613a40028cd9000614cc26b8dcd00fe089c30d82590a8e0804101878f1aa20d1491f8d108187357c0108dc30006008c6e4810b0186144c29885330a6a37146e6807f1b9e089c30d82590402419460e9069039219e476a40c38186357c004800519b203e46e28e571a86174c2568d511a7a307207cc0c300122d7c07c8c1d27da041c31480ea820f03e460e906501860014862821681f3008c6e480211b86030c2f88d5f000a3364263800328f21be43bd8733207603e430a90c51aa2048411082031c6a078207cc003004637240108dc328f21bfc3a1851700da030c6af810b013a001466c8001006203dc19180f90682354207cc0910442080c20840c39abe008c6e4810b0042370c0028cd9000600046e682270c3601fc12c8201040641940618d51183a51e40e48ed50df21dec0668dc5068a0bac688922320c61a0487840cd8956002203fc0030042370c3a086fd28f23074261800880c30b646de4023897a0022010c4b70013008403f8009001b128c6e140098012080403f84630a6200346a880231b9a08b40028cd9024201846468dcb000615e47f4871d0e4a1ccc3d081e10ba6139c27e8dc90c2e17f42e0400980fe0184646802100a200346a88dcb000a336400080bf09fa13fc2c88009019a04da03fc061191a008402880231b9a372c0028cd9000237142ca807f017e13a427e84ff1b92370c81d8ad5145101fe0118dcd1b963714010800519b200346a881210006080403f863c8043008c6e6800d1aa201846468dcb098e00040108dc90a5213f42538dc5020e) (q (ReplayFast.packedGroup 6 0x18ec35f92f70cae45ec96e87b10d0d07962398137938a192a047c075011e240c01381e5026e1f8c49490db107e3bf413e827908de243c03f828d00c616220ffc67303ef101c09a408f811e079409b408f925a023c33881f7123e009c0ff890f0406081446c80bb1bce0c7a102d11708020ff41fc81d70d56198483d4203804e0b7c17a88d906a209e418441ff925219c484484330dd207fc46c8351004e09e4358808f0ce2004c3f18f9b11e2080c17d936b090e18b496287f284070e0494d41ff811e0bd418f858d04fa009c00987e308424da2047c02700261f8c46481ff121e24b403a892901a2436c46c827d011e17520ffc8c9004e004c494929d11b207ee8ac865d243d002609e800883ef009c0098929125a07dc46480d111b2079409b840512064a0c487856726d207e613e828c83ef079409b8027002610cc10582791f3623c48d884010fe10796013801303ca27ac46441e5880e009c35b8012812b01fc869408d9c960232049c15b10ea4f1401c40918ce213643e08666811f1ab41b58391027a46b455f8874811b0254046886701261fec048808f041e083483e813d0492228c3f0831910fe42540fd409383ca204c0468867011e024c84b88b883cb07dc046820b012907162e48828812b2264048809503c9019605a80bb041607ac17a91eb038a01943f341e583fe177a046c1fb071613d40468e5503c9023636c86b110fe02343fd81e50dce02440479095229a20ca046c1e5011a02440498203040a009c419939f0d3a07e4104cd01040f19cc17a86ba840b204c0f288ad004e007441992911099080e0f29429069a023c04983630616204a0ffc565112107960ff81e521a222620ffc1e5112a22242b28091012a177a0fbc02703ee20ca0f2c1e503f7009c41941e583f6079440941fb9146025404788b920fe21b40488093080a07e61f7885c83ef1f5c42e41e5811e024c86188ac80c715ac2b38569038a018c01c41e386f610620f0c6710a12144405b81bc83bf2bc4572868315ed05860b080d483b7026c04e80e701d22f020ead28701a907464ac8a27049e293a0e7c5ef05a507267a18320838b00dc33986430389065e04d8196838b0bcc0cb41c193fe2a3c5438dd9143d06f604e87da832f19a48b1866c81db065c07641b195ce1b6a0d6ce4b1331014e2c880530051066e40e839a831f129c52e418d802639cc09b418b80d6509a0bec47b08d905d62a192f682d3270c635891e82c7009c08d41619ce603220a9c02701a9054678d82031ce5053e368813fa54a01d209dc1eb0b1a050c3388955231a19a209cc02707c504de47b92d511e900a60148590826b10dc789834d04fa461418d41318bee1b9207ec40b256610e41a980fc825f190c20e4113822604ea093c12f0361046e72589cc8233015c8e5411781ce090208ac6410b25042e20381ac820f010412285b081fb0db4926916d1f3639f42938227232503e61af82ec81e33f5c45240d59c96271a068c28325dd033624085551982172431284850ace46bc96940c9943a4b5450a40c5880e290a061c8d9130a052c4ca40bd942e23dc0c189d681573c1c53e40a7a6f22a5a04cc14512e901fe85985cd1236172449385f900fe42cc2e685c90b560264493861f11a63bc409e8027002609e41ca409980fe42cc2e685c9124e16ac339861f0a7a234c2408e7e80ff42cc2e6891f216617342e48927123615942f985ab0bb2187c263853d11a61204338850880f7210c2b390bb002a4e52037c985132a108c6c44061835e109a02fc5cf0189016e1de89a480a3262c203898c808b1b6c35083f880633e9c997858e80571b042fc85610b5a49e474d92e90dbe1b8c112810b0a360cdc84085a48047075c973401580ae04b410981728027236c96a88e0801b02ec10c83e106c60ebc3de400ba0c213743e883990fde00aa004c0bb04220c7a002c10521ea01047dd4003816a0c72000cd5f001600346e4861b021600246e3851f000a336400180311b8a00046e1804d08aa13ac0088547183a1e4c256877510aa372a000c0311b8a003400a8c8d0016372430d8227000a3364000849f0946372c60e8013040a008a018c00d002a32340058dc90c36042c11380091b8e000c00084570062370c0228dcb0b2a06e43c08eff0e861e4c04c8e22806300246e38457001600346e4861b0216147c00184eb0022151c60e879300623bfc0dc4045801a0054646800b1b92186c08582270006000425c81db0e821e4c04c825880470804839400d8016089c0048dc7000a3364001800d1b8601340118045097e129460e8dc5020601ec37e85b2808b372c0048dc7012a00346e1800b0a3e089c0118059183a001466c857908aa000c2548c591b8900c600585950155008e011800b094e37142ca83ce804703240118c1d000a33640068dc3009a00246e3800b0a3e000c03d86f90dfe1dec3b9900f1b8a12946e5861921fd008e0118d1100c200041948325065637046dd8dcf01363eca011c0d10012371c0068dc308aa001466c804d0016147c11380950006047c8498ff50e521e240118c1d01e2323402280311b79011602880091b8e0b2c6d082671b76448427484ce8063002c0048dc706520c941958dc11b76373c0378619097e372a011ce6b0dfe05a2006c18f000a33640058227001a18640e08013807e) (ReplayFast.packedGroup 6 0x13a425e84a701362ac45518aaf15662a940848329044a04640368453153613f455a851d2036090202cc09b002e129c25e804f010e004403c805902062ac45518aaf15662a94498806d08a62ab41628aa704ca03fc3b28751045a47e4a5b811d07462a7c0df902681ff0ca43b180ff05fe514c54d4103894e14f4082807d0e021da40818113969e2d2c59482251de606d415086848207041403e86f91dbe004436a844d02062ccc59882c51656041ca5b83a315f206fc7ed4103820a01f438087690dfe1d0c37c8727094e1a840da8103173e2e842298b8f058a2d840839381064e099c1d18bab023a3f6c0df8b030456061464d851d16362e8c2f182390cc64c3a081c1b5020a1ac41948225086a416412f824301fe080430a85b9022605740e886450f89021e5aa8ab9174e2eec59e81050652089403e82730e02149428e876917922f0c837866316ed01e603c8b5515722e9c59e8329086a0aac90581af1322040c56b407980221b5422680170d62021c03c8ab1154615e44988242810f004436a844d0d622d345a58b290af210d41214079820a012c00886d5089a021c59a8b370b32114c5988af9058a08f403c8b2a810f041403e87010ed21bec38381b30d6246e40898579010e090c21a8ba082272e7c56790590ec6040e10082ff2409021e0258599020a1ac42298579048610d45818b8f047a0b145b08079820e099c1d1811d033d016600b8ae115d62bb45748adf153a2bcc1948225086a06d402c899100f2147417f830704022bbc089800e809f004436a844d097a129c04d8b8117062aac5c48b2f16fe2d1c2298103010e089437c877b1dbe2df41628b5d04ca47e4a5b9145011a0e8c57f848f1fb6012c0df8ae4802f005c558804f1549046635880110db2027c18391bf06421c2437e8fcb1572232c1a38aad07b216ba06ec69d0db2233c333409b85a2026c2598b9081a70c9ca4c882481372ab404d82bb0002129c0088b7d020a2e749c08b928137004415d84a70d361a845be8aad00022e4c0828043064e114c41284bd0df21bec5cc877b1b3a2e6c80283c5171e026c3318b711fbe47241d2811d23a22c0204dcb99155a010c0088b7d020a2e5428e8c4504e6087c2cc92071601017e1118276802f010c0208b4c8023004404d86d90d3a027433640118582051c06e820d03421b540c082d70896017c0699241023212dc25584bd155a2cc40008b9117262e5c00b8b9d200a14d45cd8b950c360042069c20d03020b5c16680dd2032034c25b84ab03250606045820c82d729e40b5414786c2037617e82cd0582083404582d70342017c0c084b7095612f40a3819301ba2cc40008aad16922e3c5c98b97044a145c14e40dd966200045568b4917222e4c5cb826508a610b428b91ab01ba2e7408e88a7033e2e6c2cf8b008327068434d86a10daa1b6434f83a31efa0f241c28b3100022ab45a48b9117261384081826505da114c21681b1065a03745ce8b71024240143318b190bce0fd466541478d361a840a38f7d0342064c11e823900022d2458c8b8f1efe2c020a3c08b034208ec0a34193839a2e6a0c0c69f03a6034c11e82350476064c2f4890d03e5034e1a6923505b20e8c2008b3100022ab45a48b9902060bb40698335173a06045cb82ef886e020202fc6d50b9e18cc02f88931dd10b6634d86a1078a48d216ace4b0025083616b82d91c96004c16a8aad16621b5435886d90d660bbc0d78235036204ac10642d596621b5436c8aad05de06bc7b481b0852b0a4437c42378d3e390a0f9c6a1171e2e6c64787d2839b1a840e68b8f052a0fec0f9890c839b1b245984147847e08dc35886b3155a2cc45808b9b16322e5c0818f530c361be437f80d525ea1c9c7c08ee11936080491682d482330f841b3836306c210cc0d086d50d3e2f6410f844b0e5e40cc11b81cd0bd2243459f8abb164a051c3fa820102322b62177c2ef16010c0e36a86d9035e06a40d88fd116010bf634e86d927bd0bbe55681a916610bb6132903920950ba65538ab30ca62af212ac2ef27be3e7a0d1c6750176136c23d850e824b1afc31d91e3249a32cc20583ab22da10e495981250cfe19f40d1859b04a902d633c86bf0dc21a1436f8233085e1a1c1998270815f02bc05a88a507023f5c8578d0103d6050a07ed1b701f903fe07f830706a90b9e1628b9885cb0e1c9e242d5a44e25d204cc09901a90b4e50f8283134d031e0639090858f113422587d917b10af6777839484af30e469c81a91b21089e926916d0a4e102c1b6843708723e6c73e8109044e095a159ce4b00e9090e7258a2a8317090c8f0408d811a062a07ec08d01f90156046805480b3023402c402b811a00aa06ec08d01b90a960468ed6854302348f7429d811a313a148c08d054909fe046836484f302342bd4277811a3b62139c08d1c6109c60468ec084cf02348274257811a464a12ac08d2275094e0469134848b02348954019811a0062121c08d0ddd036604680d8848302343894231811a1ea2117c08d1e0508b604686f084570234772422999560734009422194fe2a0c4cc835101a20a0c4b58395061e04f478f421580c6163a108c6d5089a3f6a106d33702ed065646e83991fd5020e0418194840b009c0fe42038686026c7c1408f83ae3a42009c929011a24b40138013011e1f7403a83db2446))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac00886d51546070c55d9005089a24c45128ead144d005e00b94091565005e0258ab108a6008455b851700be1b640278511011a1a0c55e86631552048c55283010d3a0114350827b00220c6c00b82dd154e09ac193806b021a1ac43598087153a4ccc00a811d02562f8c13b40878a6a004434d86a10d621b64359813d117a1fe410b8fe7037a04cc1e6821080bf012c09180170022011416e8aa7011a008455b8683157a198c554826b15620c9c035810d010e12ac0e581c715662a745518a9f0a2e114c08f805e810f013c01086d900960df2027c021009628dc027808d00422adc3418abd0cc62aa40918aa50602004402282dd0db20c6c0258ab1154e01ac2d584ab0b9e2acc5038ea30205013e027808d00422adc3418abd0cc62aa40918aa50602004402282dd154e3f6c1d18170809f048c552808d00422adc3418abd0cc62aa408684330eb1012e0918021096e2ae402586d50d6223a2025c0450022128404382e9154e2acc0108ab70a2e12dc55c82dd011a043435886d9009624dc331845d164e0c8455480a90f223b9c2a384e9233a087402740a99dd633da025c3d900422adc28b8ab9011a0114553832700d6043455a84570152012c0dc8a9d1dfe06fc07d822e81532ae436a869f0b32165454f8abb21e208f429d86371101021e02284a115662a9c5528265011a13cc143875715361e14043408d804200445c38aab14ce041437f874301520234089820116fa0b5400881cb037e2e2457f919f165d044e046802100222e1c555804516ba299c05486b10d6605dc0088b8714ce2df40e581bf17122bfc59791cd04460bba046c01115ca00845c38aab008a2d7453380a9020a1bfc3b986f90d621acc08981191c96060407a805b030a25945be83e1125e064c2a08e8f081202320c9c0110d624bd42e38192830b00840088b87155601145ae8a670152061435881190d66016c0088b8714ce041437f87430daa2df41f0892f086e47342048aff087a071c12c8637029a03520c9c5cf1711061635986b1004200445c38aab008a2d7453380a9030a2e245be81c707c22bfc49791cd086d06067258119004200445c38aab008a2d7453380a90daa3e3c8488201020a1bfc3a18181147227e421b840904b210f20c0c01116fa080401f818115fe47345978437286106162d6804a830300440e38b890c3a2cba0a3c6b10b5d046600883d916f9044e16a80a9820a1bec383801101522b940d78b2e8153068400886b10d66496c0bb820102262b2c01e8ff901522e04274919c8227068435886b300224ccc0958b2f03522bfa082c0110d621acc24b8b8120963f2c03e8f51168e2b2c01f81a115ca2df40ca925b02ee02ec8ce410388de2adc086848b0a2e0bac2628eff038e36c407dca9f04462a8a053c0450042004455b8b69170e2d4c5338417101501160108045058a2e5a022c2c505760044010804514ce029c71c8b7d169200145b840a79c962d2482587030f321be43c3804100222df415782b10d3a1b5436c807524a6029c07d8683173a3d5c331853b046e2e545cd905517220adc9ea40fb8d6229d407d8a96814f1a7436c86b305fe0ad405280ff06a2029a07fc6b301fe28f207dcd6501ae3bf42a4409b952e1ac436c86b3256e21e45c885110cb1021e49b9423156901e65ac8b4b200a2d5a027caa500222aac54d83070db20c8435887b70d663ff472584231539008625e869d0db201e402780210136021c5aa84b3094e2ec407d82e716d503ee02080111712209437c877b1776114c37e810500ce0c9c083842d04a60e8c5e4811d200a2f1c29194a9045e403c0c38b0a81bb392c4ce40878566008404d80110d3a1ac436c86b31fce021c0b5817b1c964b741a383211f0e199a043c0211fce1a7436c855b010e08fc4288668810f1b54319404f809e1a7436c80798a5214bc333404f894e12cc04d80211fce2af40a38045858a2ab2010c021008a1b5425e8632808b0084022903f053e013c5578abb0dba2af2027c09b0966005c25384bd207e0a7c06e8f8701f601f437c877b009e021c19b811302320b145cd40458136004436c804503020c82022c4e90daa008404d80110db2153c08180451eae12cc25384bd002e061403c8aaa830b0044358818517022e0c5c48b8b171a14942ca897723550616082807d0df21bec3bd8707009e021c194811916ae46fc56c81819f0e037208cc2330a4e09ca081c69d0042153c36c8f5d1f0e13ec34f886f09d2026c00884a7097a040c0c0936d0cd20d2408c890d171504663588119154a2d545a28ac512ee1d745a1411982322a6c0028ac8830300447ab8b8d16b2046456d4103802e1a7436c86770cd2203c08181470656044a0a3cab115662a942168aa6822703ec03e86f90dfa1dec0278113177a2d9429382448227019c2929381046208cc5b6410380222e045c18b47085a2d7207dc011020a03ec5654087977e2f245da8d9d1795016697b8074809f2e7c5d08ba71b3a2ea2010c09b0966005c29e84a7097a013c04380590aaa01e4082807d0df21bec37f87010dfa1e1c38387430ed2044c08284e900221b54226852d237e00841948103166e2b0c27e8b3920ce16cc2e9849a804314b434f8acd09fa0082081c1b5020a1ac43598225086a1d8c82c825f048608042dc815d01ff0a0c4d640798aaa) (ReplayFast.packedGroup 6 0x1be43bd800100ce18ec41f865508de122c28b903b098a08c40e3818715f1013e3418b411652004436c82ff06361344331863b167241543234005808e1ac42d786b10d6601d4002892f236e016a023c6d51f1d0016341813d0022299c0d08f510df2080410b920b000a43bc5b08b4b17560c9c3318ba30a2a08ac8788b02800b1a0c0028b6f16c22d6c802804716d900163418067064e0a44027800500f1013e5b98b7b200a2de2025c011008a005c09e802114ce00fc0d08f510df61bcc37c87331e2200041f083d9007a02345b48b3b16a6392c0258201042e482c5d290ef21ea2dd2025cb5300221ac436c86b3125e0d4421a8423224e2e9418d90ef164604d47d5403f800200f40108017011a011435886b3009600fc168804f16d22cec5a981af020e004c1d18139118e16bc21982010c2a3db2027c01114ce00fc03e86f900ce1b5435886b30d0601545958b2916820c9c08383a30422231c3499005009e18d40d285af002501560d782d4809700041688001007a0044010801714ce023402286b10d66012c595805516862b8c03e81770df21bec10087270e0e3e745639333002a04ac58a8afd079606a465e80128097012c0088a6700ce1ac4359832700d605dc0ef8adf15c2412c08386f907460a44108900515e901ae193804b0d060044533869b0d421b5435886d90d66026c5948b5915c202a4226821116960f3411284350256020499981791bba1fe4785806b1d46289a054cb2900ce1a4c8028afb16ae0a547aa409b84020c9c03380110d66412c08387490df21bfc38083a30e861da409c821108661a4c1aa8301009e26045a08ac3165a198c8028b39167e44b456f8015241d013e57c8b0f05224014586404b80221ac43598b6916762bc45a981770082041c10083a302720844219869328622c22000c04f0e021da437c8021008a023400b803d00220b745cb8683173a00041938a6700ce1a6c35086b300962cc41aa829105fe2e6c47d9005171e0f148e891c31601013e0108045011a005c01e801105ba013c5cb8a670daa1ac436c86b300fa3d4424b803b007e2e440d884b7054e05e2027c01114ce06847a893150e021da413e801114ce013c3598001064e0d54035809b1d5a26b204dc695268228f2035c07510e628ea027c06700970d3c1a887010ed21be45cb8b310d060a443b18b9d173640145c7403d8022008400b8a67011a0114359811b007a0b7413e8001064e012c3598011262a2e5c0338327166209e45cd811b009e026c21a8b8f047e0c0c7cd88ee809f1ac4521824311fe28fc2de8ea2807b1acc08d80110042005c533808d008a00f4193804f08660f541ad83eb0eca1bf4825807d007e4962027c08d0042011400b803d009e3f6c1d1810700d602a404d80d39c96290a054c2d11651026e1d18107064e019c13c84351d3e1acc08d8ad3072901ae1688b52809f02340108045002e00f4193801114ce06841ec8f510df21c043b48357013601ac59d8ef301523a7c02740a98d66046c76f85f120be3e6c359811b0d620a0c4058a6f152e2a3436390b480d702340108045002e00f4193801114ce06847a887010ed20d6c37c806700d602a413f843881530f640088a67064e06847a887010ed20d5c04d801114ce0c9c0d08f510e021da48b6835a809f0044533832703423d44380876906ae0bfc359804e80d70044010801714ce0234022803d064e06847a887010ed2019c13c8ef300d5026e359811b140621a44fe406b8022008400b8a67011a011401e832703423d44380876906ae0bfc3598e9f009d00f60088a6716d22cac035809b007e010c01e805515c62d8c56381a1039624dc7a88b6b16ce1c0c30e85152055026e03e86f90e021c0c39387690f323bcc76a8b6116da026c1ec88a716de0cac28d8d4721e6091c139409b8d66046c7ed83a307622bf411181a90f6a0624094839080d72cac00886d508660f541f0844d15a2015403e87010e061da43cc835b21e63b5406b8b6f16da153433d883c80ab1ac4359803b007e010c01e804115c62d8c5638b4302f205dc00a81951b6e1eda027ca9726f21acc08d8a97009e015494880d280ab00fc8d9404fa1b62a5a025c1a11ea21c043b4835705fe392c54b809b04c64a44a4740178096013c54e801700421b543588f8f155a072c53d8ab88097013c54e801700962ac40468045154e0c9c0358021156e043435886b324b605dc10080a91576015455e851b01f613a427584f1156a2a6c90d82a92666174c550811d0256515c76e4055802e1ac402a84ab03ba2ae202ac021156e0114553806b011a0c9c00b80a915762acc28b9005155e015455140fb955a013c54e8017011a0114553832700422adc08686b10ed6152417f87930f2e06543a88769154a0d6c2d8843307463f6a054c2791545013e00b80a90b56013c8528ad28153005c0258ab10d622ae42bc80879c9629d2027c04b1562008455b804f09d62ad451b804b027a005c0108ab7008a2a9c035808d064e2a8c13c8abb009e2ac42758ab50d66046c35885cf218a085c02fce4b2449013e00b802115461b54358804f156612ac55c863714f5013e00b8021156e0114553806b011a0c9c13c8abb021a145c76980550f262abca2290051579005e0108ab700962ac400b8ab509d61b64284808d0d062af40228aa7064e)) (q (ReplayFast.packedGroup 6 0x114c3dc87710ef21c9c3c387031b4652142478d99099e13f46ca403b9b16010c274850f190650247e580f31b21003e2408591095619c40238007009212042c7856b004e4fcc0fe83d101da0014009800f1816331403080990076066411e88cc809312042c786ad0b224fcc25f82cf0586020c8bb91810e99003e03a84810b22163c2b5855f004e19c49f9804703fa0f440768007000a004c2b9800f013200ec71b84c72261003e0098cc30092114c2748bd700861ee43b887790f0e1c0c7e5807d290a003c06581cf099e13f46634049800a004c1d183b1076a066411e804927aa3332024c45300da0264026803b0be61b147488d831ace0484199818b0c9e09b201dc9bf028a25aa003c005004e120433893f3008e07f4009857309d2001c2c883d10b1e03b4352856b1ada32fc4158099009a020c0258cab1ade066411e87b91aee1dc42fa85f30ef6403a003c027090219c49f9804703fa004c2b984e9027a00ec2d585c901da35b4003805702e60474095804b1ade012403b81ba8097120425289aa8093301c0218cff07461ee43b8872717c218248b74007890235b42b984e922ee31e425f84a50092301c0038d6e8077009c02384810ce24fcc0fe857309d22064029803b00ae0e74076818f1ada35bc63c8c07000f001c3dc4047890219c49f9808b07b217348c48ccf02ce3ea42c48071008e0abc1478a0b1fca4b4c1db917709b23ecc1018668808f120404483dc808b19cc5db88a505ea03c441e874a8083015c00a886a807f0c041f4403d80024e7a017c21907da0c72010c4070d6d002675b81c4800b392c5438027138600bc1c8813d000a00fc5438009149a226c010846f08e60854532402f805e009c01e8a3504fa00fc4e1836b06de175450d403d805e009c4e18009149a2a1c01e846f0c8a11cc5328a770d82010450d836f22a61a62020c03f004209f4233403d800a2a1a017c02f004e270c7898a1b007e226c1e3802080132a2c0048a86805f27dc7cd804a8017153c14c400991360084004803d124209f485b813d00160e544e14009805e286c020802f143600849cb80270012270a017c021005e011402380bb133611bc8c5804b804e270a023c045008e008c36b802111361434025883700aa0be492580f680ab008c36b8045008e20dc286804b16a2266c26e889b00664b8c51a84831c05012e01186d70042038402582fb0c86494a025ce8903d6353410e40478a7a0162022c0211242266c01980230dae226c010868525c614f451a84851d4a142405b84dd09b2225c31740338cf201d2017c0212116008444d802f088616343178401244601d2017c0230dae226c01080bb05ea48042c6834d10ea1a1c85786770fa900260048e72804700047e640219c96012c01189f7151603f401040239c9625c40258033149a008c5329283150d008e7258a871c9600844b8804b13d6286c545889b00460114068899b070217541478159052e00ba019ce4b1516226c4b8804b0042008c02280470b9601c47d4803307060abc54380d1133631b48c040479c962a2c4b8804b004229944f58a1b150e03440fd899a80430084023402385aa392c01389c3004228d44b8814504924f4450d8cb713ee29a40118c16809f049411340479c9628d2022c045008e013c50c8021146644544b7404f8042013c023814f1459013e0238045009e25c40228047009e2534203928112cd013e12793d11c96286a023c02701aa008402280c9146227ac4b64045808e0114010804f146a32f44ed404f809e102c65e8e8f1509013e72589f6808f01144b780271272251c01080fd12a5011672589710042392c51a8e4b150a392c9798047008a266a025c0271c96270a023c021146a4b0c5424045849e3f2445240219c96011401f8df90042286c4b8802702d101165428a8b029e29da010c03f12d20082020c99b004e31744e1403f9336009c4e18a870506436c03a4021804e392c4e189f7150e4b24725802114ee4bcc235813f150900f601389c32682266a010ce4b004e270c4b88a65244e27da00bc0cd07a10046321803305f60e1c172871524e5000600882db0001004600086b1002242b4000808b17321ac447940118022000436a84c30c6d00462608000800b20fc03a4001802e00440108a67007e06847a887010ed200041f083d9007a02340228047000a0104025804f0d061ac4359805506aa0c9c1948ae316de2d842d781d50396401490940559c9603fa027c045000200fc1ec83e10042011c002804100960044027801714ce06847a887010ed202345b480a7064e041c1aa86c70d9e03fa020c011008a013c002803f0042005c53381a11ea21bec37986f9007a019c046835100b601045b481071966449a020c08d007a008401f804700020f6400b801114ce06847a8800500ce1be4725834f0d6601040ea8541048e08c2020c011008a013c010803f011a00f400b8a6703423d4437d86f3000a019c37c805b008201ac725807516560154083406b86a20a2414582690721016e1a78b2916a610d4341829100f1013e168800080971acc0a389ad24b2278a002c00105a2008401f8047002e004453381a11ea21be43c3800107c20f6401e808d008a012c0a38075000a2cac5948107009e067402ac021007e00f404686c7008a2cac1938683002e004453381a11ea2) (q (ReplayFast.packedGroup 6 0x14e4bc814500a9012e96c92388093009c00dc01b00922a3c01f8a3d12f227240258013028a32cc4ff92d7259d012e00d8979139201240258a71029a196a025c5cd139200fc51e90bf027a32cc05289fe809300fc51e88af0096014c4e4804900c2212c1eb92a280c300fc51e804b115e014c4e480490036172465984cb03364d8a029c5670dce466c38d85c9250a181c01b80e1022d012e025801300360dfa025c03f147a1b9c24c803f055a28f201fc03f00ea012c4cf83df152d012e02580271392012400d897903f629c400381f90729012600d804880970f94219801b12f222a4547815d0096103c2068a7f004e27242fc86c10ba649e431186df0b5605ac28d843d217e0504086813d01b22ecc90c404b80362a3c7478978807f287c00d8979004e27ac4e4401b94fe005c51e86c1007e012c50f801b0802102c8d889fe803722bc37185f10035012e3608017147a101c37186010bfe005c51e84070c2a1b0401389c9040222a421c84370dc2042419582a503423c6c2f893a3004e075c8fa9336807f29fc00b8a3d151e01847944017804e012c00b807900a627fc1eb803f0e22272421f8a1f115e137c3f281ed0a16409413a82df10fa20e47f94053809600fc21f821b143d012e3738027004600fc219801700e601da01fc017115e2a3c01f8a1f03de0e8417280790f9200be6248038802f005c013802e802f22bc05d80170cea014c02581a3088a07247c64053a462287c1ba89c88097068c14d402f93922944025806700a600f45478a9706c60f84223932108023c6c01781d7013e11242f64067807a2a3c5288a970a86159c53f816b25d1012e00989c9115e019c538814b00960152033c03d151e294454b806700a7014c50f4079951e004c45780590ace01e450f81ef0a0a085c1d0809280f32a3c01f80130bf6016203bca3d003a005433889c913fe0db4373801303d24cec1c88a71027a159c65690bb043a39141638eb9227d01ce2e78e04803b007451e403f807e28f403990e1125100fe01f89ff1f8e29fa01fc8af007e0812039c99f007e28f44ff80271392100c789403f933e0f9441689c906de3c4c0398a3d13be00fc21b4073905a29444e48e73027a2a5c2a1821d27da4c742d592e914fd018654784330802277c20589ff070246c403083fa80e317dc9a592d080d727b49468217257e2722033c56700d616ac3f585f1213a131c3d5846f0b1e04f40b7806680d7159c2c591d9027a019e73989c880c34cf4002405994e2009c9a389c880ab39cc50f4053915e012e0f782f504160ff49d28575112d01264bc813d028a0534494831914e1011e01389c88087392c5174001800203aa020c00104b500ee0008ff0806300046124029800231c200bc0011c9d00560008e54801f000436d400b80021aba003ce4b004e19c42fd8005001600c400b803b0026001c00785ab19aa010c00a8ea71d0e2522007c031007617ec00b84810b12434c014855f00ae143c263800f000900ee3388e4b0bf600c4240918902ce00ec1db84c70b9a16242af80050bb2005c2fd93d4807712049f9868b002e17ec240890d0b9a1624354855f000a0bcc9b29024802f00c440480168063002c003848125fa00c401d85c907a2155440889ed027a04e421487d31ad6347c6f781ab031900ee240803b012a001c97e80310402002c2fd80050c12243440d821d016e335c02082a304de392c021804726a627d2023c0471bb2285a023c1831f8e3cdc4138e93269232c468b88591446146c2a28eda808703244fc924714f901062fd800b0076001c486821d0176392c00281c10082032487389f880834d4c4df8a1718ba266201dc48125fa002c2fd80070c1224340208e4b0002120400385fb121a05bc09e92fd0062002c0028fcd008e004c21986091a5634dc2228fbd1a3a34d4685803b05b62fda01dc225065204241008043036a01f413986ff0e021d0c3b4825d1de6150401d404188520102023c013017a02ac73989a51d0e26fa020c1390fa637c2005c041008e120433887cf27e6001c2c791ad0d5215ac9aa8cd7001618bc172874f112e4632023c481008219c49f9815b02da011c24386d30072137440381430d1d011e0b684810ce21f3c9f98007006e002c31782fb05ca225c09d40418bf6120402085c907a2005c66080710cea4844178856b008e01ca020c6710bf61824002800709024fcc72593d50082012c09c80ed1aed01060138040808f4fcc0088e6e808317ec72593d5000a120402980410b12434c014855f00ae4d9496040418002001c72585fb27aa014c0098049075a1b6c24080050b560154222844100b2163c0209177240214f4023861f00b74dac06a40598abe1ab491d40558026001c24080310bf64f5430484c322dd014e24093f30bf60014025c5cd2312059c345858905e2157c9b283b6809327244ff8a8f14fe06dc4bc4047835a215c93c899c80774f5430f4015937e25ac1258a16801f4f542ec40079c96120433893f3000e4bf400a85c90aaa330424386a5001e20aa00ac027090219c49f9800725fa07f400082e0801f120416d837c800f009c2408047118601ec03a800f000e009c240867127e6011c0fe8013074603b430493d5004e120400a84c300a500562408d8b0ae613a460880430076005402b8d4b005240a402582571a16) (ReplayFast.packedGroup 6 0xe4020845f012100c615986ab012211bc0c54025a51a000c00291490432312401284c71f0e00c406f80b1021e41240a4803500b20fec01d8113033e45bc16a89c1022e176202cc00506f6000c10b813d02260acc009917b018d00c617280cf01820a4c1c481e0804b00140168c490432009408780310076312410b80052292016409587cb05aa044c8b7405982863d72018d1490432085c624802505ca48241fd862f0d560e240189337105204542bf403187f6085c06f82190222111c82d908d01090096001914901820a4c356817d10e90016002809d01b6039407380e9004a068c00a8be8800b003c02c801505ca06bc00280af005d00160b281af05ca000c002819d0c52066c10c821718924fb406088b700724e1c09587cb00621e3416a41658d521aac3dd819c80b301640cc81a3033a14ec0b24059835e0b9462488b710ea00e41ff80591f421b320d7c191032e06720c1c09925ba032a09dc3eb023604a47cd41318876186c71f409781ba4b7406a4071827603ea032d14900c3064c02a819d05ca14140cb88b0800701c401e809703ce07ac0328061030619cc012937d1f6a000a032d08700e20dec084836b012e00f493f867300ca2d4204bc219042e04f404b8071007a42bc0f1836b07220422038c07103260bd4215800107fa02740cc82070dd101c603881af05ea42bc1fe86ab0802423c0498677026106be00980710ce60bd485781db07fa00cc355837b070210041048109026206ba038c071012600cc97d947a837f17dc88d808680e3075c0df81d7080201c20dfc7bf098e17720ddc0270211000e00187de8347064c0d141af81e6013c04740c7813646cc08d405380a60942061d2a70025014e013805307aa17c43468401018e030c34640c79d1a02da041c1af0dbd019e03381d90105014e02985a6818710042f880232351014e1b1834d004e0acc029801325ba4c8c04d4053a646046a011c027004606ec09e8053118d008e12880230dce031c8a48204804704f437380c7042e0b54994803d043a008c9f6830d0b56009c0dd80c3004e004c0df814b01f6049473d41bf81564a4405440238dce008a0ddc13d0dce0bdc93841b980aa162a0dbd223056506d602a801a8367042403a81b182364b8c0d7c033023506ae41f82b283533a4407d41a58ba63ac2002c5e90009068e2f58004833b17b4002419b89be00120ccc4e30009065e2728004832b07d4002419383de00120c8c56d000902be2b78004812f025c0574183976e0f1a0bec64102f9042608d801305fe042415986bf0c7619e497b865722f63acc34383330466060c138418f8b6a4ba20c6d26f01f5062e41f8012830f150c075418585664c9407c41838802101c92680bd114a02da0c0d2df01a905e61ef82b282ef4fdc16a417383ee01da0b8c901049e026200cce6b003105be075828301d90406945828c807f004404e80b909fe00e401f812d020105b6200838107fe10dc0eb8079023a083a0b5d0db056505a62d58e9700fd059e79480fc82bb4a74009404b849e012a0acce4b28ed004e72580128067392c01941559c960b4a0a3ce4b02a904fe72593c88277392c11041399c9608a2062ce4b0189030e72580c280df392c03740519c96014209ace4b084503d672580f48253392c9bc41259c962b02091ce4b0cb1047e7258a06823b392c49741199c964f1a08bce4b0ab1044e72592c6821b392c41a41099c9620ba083ce4b0fed0416725889e8207392c54140ff9c9627d207ece4b142d03ee72589be81ef392c50640f39c9628e2078ce4b13cd03b6725898e81d7392c4d740d99c96292206bce4b14a90336725897c8197392c4d640bd9c96269a05bce4b134902ae72589b88153392c4f840a79c96265204dce4b13450266725898c812b392c40a40939c962a4a047ce4b13f102367258a0e8117392c4c540899c96288a041ce4b13ad02067258a1080fb392c42f407b9c96262203cce4b12ad01de725894e80eb392c4c240739c9624fa035ce4b12d5019e725894880c7392c4b2406187ea498202cd3a3000901562b3800480a7022c2e7931c809319cc3218cf105e609540c8402988ca0e7a005c00b1a021cb4234872d05ea00a2023c5670ad21aa4339819700c500fe9f98cd6803b1a8c212401b8bce001200bd1f50009004e46a803f0036287c00e89ff21ce00fc0098a3d002e47fa009c979008e004c538814d00360152009c047002625e400d8a1f009200146378a7e809325e4024899f11aa00fc51e8ff70a7a172c00d90cb1fc211bc27d84f914a1012646a803f1bf228f2009c01300a6006e53f801b0aca012200dc01b00930124002401b80b225e453f85fd0036267c01f8a3d014a27fc36085d90dbe1b8c263867708023a440eb83fd07f6482416f86ab1392199c65b8671125229441f083f306e5016601f8a3d014a27fc53f86c1002e00148ff856500b224a465789c900e60db4002803f147a2a3c96885d90dbe1a6420084c70cee18e41f092f90ccd016653f803f147a005c8ff88af00c22a3c02c93491d2614f42008a9708fe150c5284061807e28f400b91ff000a02944ff8a7f22ae29c4047806a8037009c4e48a7f007e28f405289ff06da006c8ff806108d629c48ab8df91251018600286c1151e4bfc33b908f0c7249da01fc03f14fe001454b890700e9)))) (q (q (ReplayFast.packedGroup 6 0x6448f69005003500e68a88031003e0d8c7ea82df07de075c20f40378192150c04640318062007c029800500260a0c04580a701ba329402081ac805f00bc00280cd0042024c043801f0206437c051813d01ea33ac16a4035823604a4789402f810e02240108093004e046c652804102050086029801f8042058c017801f0042017c739800b011100be01081630026008400f809b019a4a740434021804200bc04c8045003e01e40ae8242805f01141c5801f00420474739800b01ed008600f8045005e008400580348043007c01780450042487c1ca81071202052c8e7803706a2445c112830f081a0af401980a1054a14fc9724031a67e004a017c021003e01141c5802f00260a0c09a81ad00de3a6c32285bf056500be022801f001619cc0b9804500160084017814d22b2490c34b80c3011900be0228021029a19cc8ac8e2d1b1200c434b85ab08de155c2aa802e80630534659800b003e0e2c0189347005600e2010c021008a007c031800b014e0344009404580b200ee01381b2805b0d4c126843c804302040138243003e018c4f580aa803f009c022803b003e022c03a80510d6d007e01680450076007c04082b31dfa004a00fc1090042007a016c01f008a00ec01680eb0042023200fc0450076007c04c80f7004e032c789827d1ce604f4339821703ae0fbc16f831b00660b8a022c005008a016407b8f1300970a0c0094045800a007c022802d06a210dc2038119011a0d4421b84070716004c0aa81e4808b007c00286bd008900b600f8057004e012c01680cb0d7a01d2016c05706de012c009805d050600b4053405d9e26015e00f804b000a022c002817901ed012e00f8013056619e486d827d05c62102016c013035a1f0c159401f82c6034c04380050112031402580d7194a39cc16a802d003d012e044836f06ea0fa47898db90135011601380bc80833f1c0154037a68e00dc0358f27005500fe86f80fc807351ec07e806b222a010a01bc14d009500d67898015072900c60ac8160803f021c0818a7b24f6004a008d0c9001700dc1c090af00162d4400f812d00ba004200fc00b24022d44164800b24022d44165813900162d4401b8381215e04cc14b8010801700dc17a88a50ce6000c04f800b003e3a6401880b9015a040452d834d02d900c601b801f00160e0485782f5257619cc008813324a6501c09c82bf057247aa008c2f5257619cc0ed8010803f0e0485782f5257619cc0ed812d00ae00460a19252801700dc1c090af05ea4aec33981db0006002c00f8035032a004405f80e30061004633981db006e229417a80b31fae011426c866b0a5e00047d184d50dd1002e17a8003001600442c680ee8017000c1c082f5114a0ecc339800b028602b416b8a5a806f4ddc009803723d609f40b54037806e00e40f8840105ea14ac355880104c100de01c8003006e0bd45a8920126fa24ec11d82cb0592049c09c4039800603e201bc2f50ce6076c01c86ab071219b401f83fd0dda00dc06f80ad285e065c43a403f85ea00e435586730cda4e1c37680378ce600dc080403985ea19cc3269087127603849be834b14b64804335803789ba00fa017c19b0a1100a60138028805b008c002808901a604f410b81d7018a3fbc1f59215110a046a012c0132682026a00ac077029a0202007c06101a900160138003000a0054007802f022602442b285db03ae3122007c00f04fa05ac009400f804a45241c3800e804b00ec0098003000a009c00a802500ca0acc04b81831b52003c01b82e5025e18bc0eb8401268204ec09881a8801f000c002802705660054007803b002600943f98183012e00a486d92e102dd00a69b5811a804b009c0018013056618ec00780250252048c3254025800a0acc00a800f002600ec96e80cb01d60d440c04005805200543388005022600940eb911b000e00b2014c039002a000c052802901e203fc1f5854325d2051c2da807080730054052808f0053004c01d9291002a054c020800f007200a400180a500e217cc013934900c3061c08d402980060184014810c80e3428c16a4039801e0054009802702f603ec0928e7b0155003e00a80070ce2003a014cb8506f6064c0d782e500520ffa00ac027002a19c401780130006014c04a803903ae0acc0c180a90aca01c2054c1830bb617f403840958006009c029802f0076004c1b58381012a4a5c05b840b019500560138013002a00ec05481b0802b0054065801301534d0401d409d8cda14d40a44039800600bc01c8c490152009c04e40a9843243049fe409d87f610040018095a4de02460388042810b0a0c0c64039805e000c647884501c6410a017c003032600140d782e5005e36a41ff80610cbe11940ce839f015e085c01c815f266d00be0c982e5035e1ab41c4819d013a00ba02cc0270195010601380fa8077000c04d803b035a00cc97d403b8006009c03a80950326001433880ed00c2004c053847325da3622018c149178100b61598003014e021c35f8679005a00549718242805b4bd400285f722f1003e01680250dd2003a016c00f0dd2075c002802d25ea044c88d402d83ae00140df80050bee029401680a90d8600cc36f402d9e7600160c98004804b4a3400182e5000a009407182171892211401883fb0076452401681130d9601040ad87cb0ba223cc70840418286) (ReplayFast.packedGroup 5 0x1c2e480390be217f40da801700aa06e4109804910c900e60088005056645ec044400780060acc003800f01ee032409f8169107e011c85440318026007c9a080308067000c2e493428063003c0088005003e000c028808b035a1b0437185f10bfa220c00b401f803e009c0848074803f009c009800f0022001400180cb01f602f4203801f24de00be02a802b998211bc0d5401f8022001405e800f0196101c00180fb003e004a010c36f001e000c021839118de04f40a2805500fe162a008c00f0042002c0158027021200b44f5808901fa06dc009840d081e0042016c00f001607fc03b402b801e002c001804300f2034c07b8c6f029e015407981bb00060dbc1c8813d028a05da010c013001e00840128029804e4d040654025804e004c012934100e5009600981b101a20092010c00f0042004c04c81ad01362404206840f004e01d4008c06d0566123c24680108047004c001802300d649bc013805526d601ca011c0130872000c747824905aa008ca3d80270b964d0c07d40238026000c937805526d600ea010c013004206dc04d40218006008c081926f0041008e0078003222e010c937805526d60162010c0550051007e9378f2900aa016a00dc007000500560a8843880234cfc1408285005a050413b400f80a60acc00180130c76009c0038011001e029400a809302360fac97f8f2906da32a433b840100aa500495e809a802b003c0028003000e004c0138011056606149528096801f000c0038013004e0acc0078003000e004c0138011002a076c159863b0d7e042400d809301123f1c7c983eb0abe0814147815680370bfc15986bf0cf21b7c15980030026001c00884330bf2041405a40158006001c00986730566009c007c00f01364b7408d400f804e4bdc00792dd023d004615980d928f605d4081400d81ba17e40d64003803e009c029800301f61b0406a85f90105000e001800d0042008c0648015007e0202006c01f001a25a4010800300224bd48179227011d0046001800d005e00cc97f947d00d605349108010801b006c010800d01b9006e0258021005e00ac00d92f48057000c90f806b004240bc9a28f9b0055008e1b780310722000c00f802302b100c6001838b0062231c73940318342000c1b78031008245640354031805e006e0a7947c801b000c1c580a7026a437c0d640038062000c01c801f007a03241b1800d05aa0f84223840102cd00360098031000600e4040800d011a11cc00f803d019216ec8c1400d8062000c01c808100fa007c1b1884104fa00349a282d4801b0d8c42082970cea02ec0e483e1001a42dc2238db722fa04b463681a5037a)) (q (ReplayFast.packedGroup 4 0x5c0d680fd01f6021478940038012007c000800d0bfa15942ed81d70006101c20584010022022c8b0807a80230004010400b80d20a0c8d98137071e069c026845506e200640c44009800200840d640038002003400f926f004606b2000c1bb000200340088003001e002c00f800d000e100400b86c10aca17f497d8e350b5219dc263817f0ce6199c355801c8007007c0098001009e003c005801500190006006801b0006000433981db008e3304004847d0c8633c4179809c8003003c000400d804a00a401580210036003c06e811f001a05c4311402b802600bc0014029804a000c02a92b905aa00a40098027006a00b400f4029800a004c04580890052009c01980bc805303f400d80c9006e063a012c02b0052007c0128093005b4e9c159402580060154660846f003e004c3398024805700a4009800f0016000c02a802b019100a600786150001009608586468043009400fc00f003e002c07b8027019600a401080788053003c001801b003e002c07b8027019639cc09e80471211007e009800f0052026200bc40701f900563e980668023003c0058011005a005493780fc8023003c021807918de03da003c00f000e00c4000c6e90001001e003801f0006005c00d80110062011c0014017a4be2f4a003c01100620014001801301fa) (q (ReplayFast.packedGroup 1 0x15943608027001e00040018005003e001c009926f1ede17642ed840b081e014405e8155072a168c2d4812100150026013800100060014006801f0026) (ReplayFast.packedGroup 0 0x680090bfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34047 : (runProg 6 (evenMask 217) (s34047,get4 s34047 0) p34047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4196,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z652,(R (R Z5501 u115 115) u124 124),Z652,Z652⟩,⟨Z1553,Z6774,Z1553,Z1553⟩,⟨(R u63 Z2420 63),(R Z7751 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z4584 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z873,(R (R (R Z5809 u107 107) u115 115) u124 124),Z873,Z873⟩,⟨(R u100 Z1749 100),(R Z6941 u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),(R Z4836 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R Z6194 u28 28),Z1077,Z1077⟩,⟨Z1960,(R Z7193 u80 80),Z1960,Z1960⟩,Z3357⟩,⟨⟨Z500,Z5198,Z500,Z500⟩,⟨(R u121 Z1274 121),Z6502,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7457 u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4275,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z707 7),(R (R Z5579 u115 115) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,Z6814,Z1585,Z1585⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7779,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z263,(R Z4666 u124 124),Z263,Z263⟩,⟨Z932,Z5966,Z932,Z932⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7006,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z392 1),(R Z4883 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1128 u94 94),Z6270,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),(R Z7249 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3415⟩,⟨⟨Z546,(R (R Z5305 u115 115) u124 124),Z546,Z546⟩,⟨(R Z1340 u94 94),Z6574,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2209,(R Z7491 u28 28),Z2209,Z2209⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4334 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z754 u80 80),(R (R Z5645 u115 115) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1639,(R Z6886 u80 80),Z1639,Z1639⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z296,Z4744,Z296,Z296⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6038,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z7073 u80 80),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z446,Z4952,Z446,Z446⟩,⟨(R u71 Z1167 71),(R Z6346 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,(R Z7295 u80 80),Z2038,Z2038⟩,Z3471⟩,⟨⟨Z576,Z5390,Z576,Z576⟩,⟨Z1386,Z6654,Z1386,Z1386⟩,⟨(R Z2264 u36 36),(R Z7588 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4434 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z784,(R (R Z5759 u107 107) u124 124),Z784,Z784⟩,⟨(R u65 Z1695 65),Z6904,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z321 71),(R Z4797 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1025,Z6114,Z1025,Z1025⟩,⟨(R u117 Z1909 117),(R Z7132 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z478,(R Z5016 u115 115),Z478,Z478⟩,⟨(R u84 Z1213 84),Z6414,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),(R Z7414 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3545⟩,⟨⟨Z621,(R Z5438 u115 115),Z621,Z621⟩,⟨(R u84 Z1437 84),Z6745,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2334,(R Z7688 u28 28),Z2334,Z2334⟩,(R Z4043 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4220 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z663,(R Z5515 u114 114),Z663,Z663⟩,⟨Z1559,(R Z6784 u80 80),Z1559,Z1559⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7758 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4595 u107 107),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z886 u20 20),(R (R Z5830 u115 115) u124 124),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1763 u114 114),Z6950,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z342 7),(R Z4862 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6214,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1971 u110 110),(R Z7198 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3375⟩,⟨⟨Z514,(R Z5220 u124 124),Z514,Z514⟩,⟨(R u121 Z1280 121),Z6518,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),(R Z7464 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4287,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z716 7),(R Z5608 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1601 u127 127),(R Z6841 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2486,Z7793,Z2486,Z2486⟩⟩,⟨⟨Z269,(R (R Z4685 u114 114) u124 124),Z269,Z269⟩,⟨(R Z942 u20 20),Z5982,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1851 100),Z7039,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z401 1),(R (R Z4892 u114 114) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1137 7),(R Z6294 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z7253 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3424⟩,⟨⟨Z551,(R Z5343 u107 107),Z551,Z551⟩,⟨(R (R Z1363 u28 28) u155 155),Z6590,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2215 u171 171),Z7518,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4350 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z770,(R (R Z5723 u107 107) u124 124),Z770,Z770⟩,⟨(R Z1654 u94 94),Z6890,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z305 7),(R Z4749 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1007 84),Z6054,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1873,(R Z7077 u80 80),Z1873,Z1873⟩,(R u57 Z3034 57)⟩,⟨⟨Z455,(R Z4964 u124 124),Z455,Z455⟩,⟨(R u71 Z1174 71),(R Z6362 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u36 36),(R Z7302 u80 80),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3491⟩,⟨⟨Z587,(R (R Z5406 u114 114) u124 124),Z587,Z587⟩,⟨Z1391,Z6698,Z1391,Z1391⟩,⟨(R u100 Z2279 100),(R Z7592 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4531 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z819 1),(R Z5769 u115 115),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),Z6916,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z326 71),(R Z4804 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1047 u53 53),Z6134,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1924,Z7155,Z1924,Z1924⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z482,(R Z5022 u107 107),Z482,Z482⟩,⟨(R Z1232 u120 120),Z6430,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2117 121),(R Z7422 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3550⟩,⟨⟨Z629,(R Z5464 u107 107),Z629,Z629⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6751,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7734 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4246 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5549 u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1564,(R Z6790 u80 80),Z1564,Z1564⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7763 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4615 u107 107) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z5845 u115 115) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1787 u36 36),Z6983,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z363 71),(R Z4868 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R Z6234 u80 80),Z1105,Z1105⟩,⟨(R Z1976 u110 110),(R Z7217 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3382⟩,⟨⟨Z522,(R Z5268 u107 107),Z522,Z522⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6538 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2188 u110 110),(R Z7471 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4306 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z723 7),Z5625,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u127 127),(R Z6845 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2502 u80 80) u110 110),Z7827,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩⟩,⟨⟨Z288,(R (R Z4702 u115 115) u124 124),Z288,Z288⟩,⟨(R u84 Z948 84),Z5998,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1855 100),Z7050,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z7259,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3430⟩,⟨⟨Z559,(R Z5373 u107 107),Z559,Z559⟩,⟨Z1373,Z6614,Z1373,Z1373⟩,⟨Z2246,(R Z7527 u28 28),Z2246,Z2246⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4386 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z775,(R (R Z5741 u114 114) u124 124),Z775,Z775⟩,⟨Z1659,Z6894,Z1659,Z1659⟩,Z2630⟩,⟨⟨(R u7 Z312 7),Z4774,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6074,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1895 u53 53),Z7084,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z462,(R Z4982 u107 107),Z462,Z462⟩,⟨Z1197,Z6378,Z1197,Z1197⟩,⟨Z2058,(R Z7322 u28 28),Z2058,Z2058⟩,Z3501⟩,⟨⟨Z596,Z5424,Z596,Z596⟩,⟨(R u84 Z1422 84),Z6719,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2291 u107 107) u124 124),Z7597,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),(R (R Z5777 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,(R Z6922 u28 28),Z1718,Z1718⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z330 71),(R Z4811 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1054,Z6150,Z1054,Z1054⟩,⟨Z1937,(R Z7173 u80 80),Z1937,Z1937⟩,Z3321⟩,⟨⟨Z486,(R Z5034 u124 124),Z486,Z486⟩,⟨(R u57 Z1244 57),(R Z6454 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u107 107),(R (R Z7447 u28 28) u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3632⟩,⟨⟨Z637,(R Z5471 u124 124),Z637,Z637⟩,⟨Z1484,Z6757,Z1484,Z1484⟩,⟨Z2401,(R Z7738 u28 28),Z2401,Z2401⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4256,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5563 u120 120),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1580,(R Z6796 u28 28),Z1580,Z1580⟩,⟨Z2461,Z7772,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4643 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z904 84),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1792 100),(R Z6996 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z370 71),(R (R Z4873 u107 107) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),(R Z6254 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z7243,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3388⟩,⟨⟨(R Z541 u107 107),(R (R Z5283 u107 107) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1328,(R Z6554 u28 28),Z1328,Z1328⟩,⟨Z2198,(R Z7480 u80 80),Z2198,Z2198⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4320,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z746 71),(R Z5636 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6866,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2507⟩,⟨⟨Z292,(R (R Z4723 u120 120) u124 124),Z292,Z292⟩,⟨(R u84 Z999 84),Z6014,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1859 100),(R Z7058 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),Z4944,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R Z6326 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z7275,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3446⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z5380 u124 124),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨Z1378,Z6634,Z1378,Z1378⟩,⟨Z2254,Z7561,Z2254,Z2254⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4413 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z780,(R Z5754 u107 107),Z780,Z780⟩,⟨(R u1 Z1675 1),Z6898,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u117 Z2746 117)⟩,⟨⟨(R u7 Z317 7),(R Z4782 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6090,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u117 Z1900 117),(R Z7097 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 Z3204 126)⟩,⟨⟨Z472,(R Z5010 u124 124),Z472,Z472⟩,⟨Z1206,Z6398,Z1206,Z1206⟩,⟨Z2071,(R Z7359 u28 28),Z2071,Z2071⟩,Z3517⟩,⟨⟨Z609,Z5433,Z609,Z609⟩,⟨(R u84 Z1428 84),Z6734,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7639,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4567 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z856 65),(R (R Z5796 u107 107) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1736 u36 36),(R (R Z6936 u28 28) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z2830 63)⟩,⟨⟨Z334,Z4828,Z334,Z334⟩,⟨(R u117 Z1064 117),(R Z6174 u80 80),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7182,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3351⟩,⟨⟨Z490,(R (R Z5045 u114 114) u124 124),Z490,Z490⟩,⟨(R u121 Z1265 121),Z6482,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R (R Z7452 u28 28) u80 80),Z2151,Z2151⟩,Z3641⟩,⟨⟨Z647,(R Z5492 u124 124),Z647,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6764 u80 80),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 Z2407 63),(R Z7744 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R Z4114 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4211,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z653,(R (R Z5506 u120 120) u124 124),Z653,Z653⟩,⟨Z1554,(R Z6779 u80 80),Z1554,Z1554⟩,⟨Z2423,(R Z7754 u28 28),Z2423,Z2423⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4590 u107 107),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z882,(R (R (R Z5814 u107 107) u120 120) u124 124),Z882,Z882⟩,⟨(R u100 Z1751 100),(R Z6943 u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2888⟩,⟨⟨(R u7 Z339 7),(R Z4857 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z6198,Z1079,Z1079⟩,⟨Z1963,(R Z7195 u80 80),Z1963,Z1963⟩,Z3359⟩,⟨⟨Z503,Z5201,Z503,Z503⟩,⟨(R u121 Z1276 121),Z6506,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z7458 u80 80),Z2166,Z2166⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4278 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z710 7),(R (R Z5584 u120 120) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z6818,Z1590,Z1590⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7787,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z266,(R Z4667 u124 124),Z266,Z266⟩,⟨Z935,(R Z5970 u80 80),Z935,Z935⟩,⟨(R u100 Z1848 100),Z7031,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z395 1),(R Z4884 u115 115),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1129,Z6274,Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z7250 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3417⟩,⟨⟨Z547,(R (R Z5310 u120 120) u124 124),Z547,Z547⟩,⟨Z1341,Z6578,Z1341,Z1341⟩,⟨(R Z2210 u171 171),(R Z7502 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4336 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z761,(R (R Z5650 u120 120) u124 124),Z761,Z761⟩,⟨Z1641,Z6887,Z1641,Z1641⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨Z297,(R Z4745 u114 114),Z297,Z297⟩,⟨(R u84 Z1004 84),(R Z6042 u80 80),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z7074 u80 80),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z450,Z4953,Z450,Z450⟩,⟨(R u71 Z1169 71),Z6350,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z7296 u80 80),Z2044,Z2044⟩,Z3472⟩,⟨⟨Z580,(R Z5395 u124 124),Z580,Z580⟩,⟨Z1388,Z6658,Z1388,Z1388⟩,⟨(R Z2266 u36 36),(R Z7589 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3986⟩⟩,⟨⟨⟨Z87,Z4443,Z87,Z87⟩,⟨Z811,Z5761,Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z6907 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z322 71),Z4799,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1028,Z6118,Z1028,Z1028⟩,⟨(R u117 Z1911 117),(R Z7133 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z479,(R Z5018 u120 120),Z479,Z479⟩,⟨(R u84 Z1219 84),Z6418,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),(R Z7418 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3546⟩,⟨⟨Z623,(R Z5441 u124 124),Z623,Z623⟩,⟨(R Z1443 u124 124),Z6748,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2336,(R Z7693 u28 28),Z2336,Z2336⟩,(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4224,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5516 u115 115),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1560 63),(R Z6786 u80 80),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2449 u107 107),(R Z7759 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4599 u107 107) u114 114),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z887 u20 20),(R (R Z5835 u120 120) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,Z6955,Z1765,Z1765⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),(R Z4863 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6218,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1972 u110 110),(R Z7199 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3376⟩,⟨⟨Z515,(R Z5233 u124 124),Z515,Z515⟩,⟨Z1288,Z6522,Z1288,Z1288⟩,⟨(R Z2185 u110 110),(R Z7465 u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4291 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z719 7),(R Z5615 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u127 127),(R Z6842 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2488,Z7795,Z2488,Z2488⟩⟩,⟨⟨Z270,(R (R Z4686 u114 114) u124 124),Z270,Z270⟩,⟨Z943,Z5986,Z943,Z943⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z7043 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4896 u115 115) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R Z6298 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z7254 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3425⟩,⟨⟨Z553,Z5345,Z553,Z553⟩,⟨(R (R Z1364 u28 28) u155 155),Z6598,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2242,(R Z7522 u28 28),Z2242,Z2242⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4362 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z771,(R Z5727 u115 115),Z771,Z771⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6891 u28 28),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z306 7),Z4768,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1008 84),Z6058,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1876,(R Z7078 u80 80),Z1876,Z1876⟩,(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127)⟩,⟨⟨Z456,Z4966,Z456,Z456⟩,⟨(R u71 Z1175 71),Z6366,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,(R Z7304 u80 80),Z2054,Z2054⟩,Z3495⟩,⟨⟨Z588,(R (R Z5410 u115 115) u124 124),Z588,Z588⟩,⟨Z1392,Z6706,Z1392,Z1392⟩,⟨Z2281,(R Z7593 u28 28),Z2281,Z2281⟩,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4546 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),(R Z5771 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z6917 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z327 71),Z4806,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1049 u53 53),Z6138,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1925,Z7158,Z1925,Z1925⟩,Z3317⟩,⟨⟨Z483,(R (R Z5027 u107 107) u124 124),Z483,Z483⟩,⟨Z1235,Z6434,Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3551⟩,⟨⟨Z631,Z5465,Z631,Z631⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6753,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7735 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4247 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z683,(R Z5551 u107 107),Z683,Z683⟩,⟨(R u63 Z1566 63),Z6793,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7765 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4616 u107 107) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z895,(R (R Z5850 u120 120) u124 124),Z895,Z895⟩,⟨(R Z1788 u36 36),Z6988,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z364 71),(R Z4869 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z6238,Z1108,Z1108⟩,⟨Z1977,Z7223,Z1977,Z1977⟩,Z3384⟩,⟨⟨Z525,Z5270,Z525,Z525⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6542 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2190,(R Z7474 u80 80),Z2190,Z2190⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4307 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z725 7),(R Z5629 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R Z6847 u28 28),Z1606,Z1606⟩,(R (R Z2503 u80 80) u110 110)⟩,⟨⟨Z289,(R (R Z4703 u115 115) u124 124),Z289,Z289⟩,⟨(R Z969 u115 115),Z6002,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7054,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z424 65),(R Z4932 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z6314 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z7260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3441⟩,⟨⟨Z561,Z5375,Z561,Z561⟩,⟨Z1374,Z6618,Z1374,Z1374⟩,⟨Z2248,(R Z7528 u28 28),Z2248,Z2248⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4392,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z777,(R (R Z5745 u115 115) u124 124),Z777,Z777⟩,⟨(R u1 Z1663 1),Z6895,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2632⟩,⟨⟨(R u7 Z314 7),(R Z4775 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6078,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1897 u53 53),(R Z7085 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z467,Z4983,Z467,Z467⟩,⟨Z1202,Z6382,Z1202,Z1202⟩,⟨(R u100 Z2061 100),(R Z7355 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3503⟩,⟨⟨(R Z597 u80 80),(R Z5425 u114 114),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1423,Z6720,Z1423,Z1423⟩,⟨Z2295,Z7601,Z2295,Z2295⟩,Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4556 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),(R (R Z5781 u115 115) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z6923,Z1729,Z1729⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z331 71),Z4813,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1056 117),Z6154,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7175,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3323⟩,⟨⟨Z487,(R Z5036 u114 114),Z487,Z487⟩,⟨(R u57 Z1245 57),Z6458,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,(R (R Z7448 u28 28) u80 80),Z2136,Z2136⟩,Z3633⟩,⟨⟨Z641,(R Z5474 u107 107),Z641,Z641⟩,⟨Z1485,Z6759,Z1485,Z1485⟩,⟨Z2402,(R Z7740 u28 28),Z2402,Z2402⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4260,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z5564 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1581,Z6797,Z1581,Z1581⟩,⟨Z2463,Z7773,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4644 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z907,Z5954,Z907,Z907⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6997 u28 28),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z386 u80 80),(R (R Z4874 u107 107) u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1124 u94 94),Z6258,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),Z7244,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3390⟩,⟨⟨(R Z543 u107 107),(R Z5290 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1336 u94 94),(R Z6558 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2202,(R Z7482 u80 80),Z2202,Z2202⟩,Z3725⟩⟩,⟨⟨⟨Z35,Z4328,Z35,Z35⟩,⟨(R u71 Z748 71),(R (R Z5638 u114 114) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6878,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u57 Z2509 57)⟩,⟨⟨Z293,(R (R Z4724 u120 120) u124 124),Z293,Z293⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6018,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7059,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),(R Z4947 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z6330 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z7287,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3449⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5382 u107 107),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1379,Z6638,Z1379,Z1379⟩,⟨Z2255,(R Z7568 u28 28),Z2255,Z2255⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4414 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z781,(R (R Z5755 u107 107) u114 114),Z781,Z781⟩,⟨(R u65 Z1689 65),Z6900,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u71 Z318 71),(R Z4790 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6098,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1902,Z7104,Z1902,Z1902⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z473,(R Z5012 u107 107),Z473,Z473⟩,⟨(R Z1207 u20 20),Z6402,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u100 Z2074 100),Z7367,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3519⟩,⟨⟨Z615,Z5435,Z615,Z615⟩,⟨(R u84 Z1431 84),(R Z6738 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7645 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4570 u115 115),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z859,(R (R Z5799 u107 107) u120 120),Z859,Z859⟩,⟨(R u100 Z1739 100),(R Z6937 u80 80),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u7 Z335 7),(R Z4829 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1067 117),Z6178,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,(R Z7188 u80 80),Z1951,Z1951⟩,Z3352⟩,⟨⟨Z491,(R (R Z5049 u115 115) u124 124),Z491,Z491⟩,⟨(R u121 Z1268 121),Z6490,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7454 u80 80),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3642⟩,⟨⟨Z649,(R (R Z5494 u114 114) u115 115),Z649,Z649⟩,⟨(R (R Z1496 u94 94) u125 125),Z6765,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2408,(R Z7745 u28 28),Z2408,Z2408⟩,(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4215,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z654,Z5511,Z654,Z654⟩,⟨Z1555,(R Z6780 u80 80),Z1555,Z1555⟩,⟨Z2429,(R Z7755 u28 28),Z2429,Z2429⟩⟩,⟨⟨(R u84 Z184 84),(R Z4592 u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z884,(R Z5821 u124 124),Z884,Z884⟩,⟨(R u100 Z1753 100),(R Z6945 u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),(R Z4859 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,Z6206,Z1082,Z1082⟩,⟨Z1966,(R Z7196 u80 80),Z1966,Z1966⟩,Z3372⟩,⟨⟨Z509,(R Z5206 u124 124),Z509,Z509⟩,⟨(R u121 Z1277 121),Z6510,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z7460 u80 80),Z2171,Z2171⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4279 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z713 7),(R Z5603 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,Z6835,Z1591,Z1591⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7788,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z267,(R Z4668 u124 124),Z267,Z267⟩,⟨(R Z938 u20 20),Z5974,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1849 100),Z7037,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z396 1),(R Z4886 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),Z6282,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z7251 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3420⟩,⟨⟨Z548,(R Z5325 u124 124),Z548,Z548⟩,⟨Z1358,Z6582,Z1358,Z1358⟩,⟨(R Z2212 u171 171),Z7508,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4340,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z764,(R Z5708 u107 107),Z764,Z764⟩,⟨Z1650,Z6888,Z1650,Z1650⟩,Z2570⟩,⟨⟨Z298,(R Z4746 u115 115),Z298,Z298⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6046,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u100 Z1866 100),(R Z7075 u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z452,Z4956,Z452,Z452⟩,⟨(R u71 Z1171 71),Z6354,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2050,(R (R Z7297 u28 28) u80 80),Z2050,Z2050⟩,Z3475⟩,⟨⟨Z581,(R Z5400 u120 120),Z581,Z581⟩,⟨Z1389,Z6678,Z1389,Z1389⟩,⟨(R Z2267 u36 36),(R Z7590 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3988⟩⟩,⟨⟨⟨Z88,(R Z4462 u124 124),Z88,Z88⟩,⟨(R u1 Z814 1),(R Z5766 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6908,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z324 71),Z4800,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1044,Z6126,Z1044,Z1044⟩,⟨(R u117 Z1914 117),(R Z7134 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z480,(R Z5019 u124 124),Z480,Z480⟩,⟨Z1222,Z6422,Z1222,Z1222⟩,⟨(R u57 Z2095 57),(R Z7419 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3547⟩,⟨⟨Z625,(R Z5459 u115 115),Z625,Z625⟩,⟨Z1447,(R Z6749 u80 80),Z1447,Z1447⟩,⟨Z2339,Z7702,Z2339,Z2339⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4227,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5519 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1562 63),(R Z6788 u80 80),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7760 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨Z194,(R (R Z4602 u107 107) u115 115),Z194,Z194⟩,⟨(R Z890 u20 20),(R (R Z5840 u114 114) u120 120),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1779,(R Z6961 u28 28),Z1779,Z1779⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z344 7),(R Z4865 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6222,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1974 u110 110),(R Z7201 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3378⟩,⟨⟨Z518,(R Z5245 u124 124),Z518,Z518⟩,⟨Z1296,Z6530,Z1296,Z1296⟩,⟨Z2186,(R Z7469 u80 80),Z2186,Z2186⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4303 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z720 7),(R Z5617 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u127 127),(R Z6843 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2497,Z7809,Z2497,Z2497⟩⟩,⟨⟨Z285,(R (R Z4687 u114 114) u124 124),Z285,Z285⟩,⟨(R u84 Z944 84),(R Z5990 u28 28),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1853 100),Z7048,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4901 u120 120) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R Z6302 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z7256 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3427⟩,⟨⟨Z555,(R Z5350 u124 124),Z555,Z555⟩,⟨Z1370,Z6602,Z1370,Z1370⟩,⟨Z2243,(R Z7525 u28 28),Z2243,Z2243⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4363 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z772,(R Z5730 u124 124),Z772,Z772⟩,⟨(R (R Z1656 u80 80) u94 94),Z6892,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z308 7),Z4769,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6066,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1893,(R Z7079 u80 80),Z1893,Z1893⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z459,Z4971,Z459,Z459⟩,⟨Z1182,Z6370,Z1182,Z1182⟩,⟨(R Z2055 u36 36),(R Z7310 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3498⟩,⟨⟨(R Z593 u80 80),(R (R Z5415 u120 120) u124 124),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1393,Z6713,Z1393,Z1393⟩,⟨(R u100 Z2283 100),(R Z7594 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4547 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z825 1),(R Z5772 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z6918,Z1706,Z1706⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z328 71),(R Z4808 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1051,Z6142,Z1051,Z1051⟩,⟨Z1928,Z7164,Z1928,Z1928⟩,Z3318⟩,⟨⟨Z484,Z5029,Z484,Z484⟩,⟨(R u57 Z1239 57),Z6438,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3611⟩,⟨⟨Z632,Z5466,Z632,Z632⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6754 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7736 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4248 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z699 u80 80) u94 94),(R Z5552 u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u63 Z1571 63),Z6794,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2454,(R Z7767 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4623,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z901 84),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1790 u36 36),(R Z6993 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4870 u107 107) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,Z6242,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z7224,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3385⟩,⟨⟨Z531,(R Z5275 u124 124),Z531,Z531⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6546 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2194,(R Z7476 u80 80),Z2194,Z2194⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4308 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z742 71),(R Z5630 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z6851,Z1614,Z1614⟩,(R (R Z2504 u80 80) u110 110)⟩,⟨⟨Z290,(R (R Z4704 u115 115) u124 124),Z290,Z290⟩,⟨(R u84 Z997 84),Z6006,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1857 100),Z7056,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3018⟩,⟨⟨(R u65 Z427 65),(R Z4935 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z6318 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z7262,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3443⟩,⟨⟨Z564,(R Z5377 u115 115),Z564,Z564⟩,⟨Z1375,Z6626,Z1375,Z1375⟩,⟨Z2249,Z7531,Z2249,Z2249⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4394,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z778,(R (R Z5750 u120 120) u124 124),Z778,Z778⟩,⟨(R u1 Z1666 1),Z6896,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2634 u52 52) u179 179)⟩,⟨⟨(R u7 Z315 7),Z4776,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1013 84),Z6082,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1898,Z7088,Z1898,Z1898⟩,(R u126 Z3200 126)⟩,⟨⟨Z469,(R Z4985 u114 114),Z469,Z469⟩,⟨(R Z1203 u20 20),Z6386,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2067 100),(R Z7356 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3505⟩,⟨⟨(R Z598 u80 80),(R Z5426 u115 115),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u84 Z1425 84),Z6731,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2308,Z7602,Z2308,Z2308⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4562,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5786 u120 120) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u36 36),(R Z6933 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z332 71),(R Z4817 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1058 117),Z6158,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7178 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3326⟩,⟨⟨Z488,(R Z5040 u124 124),Z488,Z488⟩,⟨(R u57 Z1248 57),Z6474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,(R (R Z7449 u28 28) u80 80),Z2138,Z2138⟩,Z3635⟩,⟨⟨Z644,(R (R Z5479 u107 107) u124 124),Z644,Z644⟩,⟨Z1487,Z6760,Z1487,Z1487⟩,⟨Z2403,(R Z7742 u28 28),Z2403,Z2403⟩,(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4271,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5570 u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1582,(R Z6808 u28 28),Z1582,Z1582⟩,⟨Z2472,Z7775,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4651 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z915 u114 114),Z5958,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1845 100),(R Z6998 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2951 121)⟩,⟨⟨Z387,Z4876,Z387,Z387⟩,⟨(R Z1126 u94 94),Z6262,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z7245,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3412⟩,⟨⟨(R Z544 u107 107),(R Z5296 u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1337 u94 94),(R Z6566 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2204,(R Z7483 u80 80),Z2204,Z2204⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z749 71),(R (R Z5641 u114 114) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6884,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2515 57)⟩,⟨⟨Z294,Z4734,Z294,Z294⟩,⟨(R u84 Z1001 84),Z6026,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z7070 u80 80),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u57 Z3022 57)⟩,⟨⟨Z440,(R Z4949 u120 120),Z440,Z440⟩,⟨(R u71 Z1163 71),(R Z6334 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z7293 u80 80),Z2030,Z2030⟩,Z3469⟩,⟨⟨Z574,(R Z5383 u107 107),Z574,Z574⟩,⟨Z1384,Z6642,Z1384,Z1384⟩,⟨Z2258,(R Z7578 u28 28),Z2258,Z2258⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4415 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z782,(R (R Z5756 u107 107) u115 115),Z782,Z782⟩,⟨(R u65 Z1692 65),Z6901,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u71 Z319 71),(R Z4794 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1017 84),Z6102,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1903 117),(R Z7108 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u63 Z3231 63)⟩,⟨⟨Z476,Z5014,Z476,Z476⟩,⟨(R u84 Z1209 84),Z6406,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2080 u120 120),(R (R Z7401 u28 28) u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3521⟩,⟨⟨Z618,Z5436,Z618,Z618⟩,⟨Z1432,Z6743,Z1432,Z1432⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7648 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z4041 u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4582 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z864,(R (R Z5800 u107 107) u124 124),Z864,Z864⟩,⟨(R u100 Z1740 100),(R Z6939 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z336 7),(R Z4832 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1070,Z6182,Z1070,Z1070⟩,⟨Z1954,(R Z7189 u80 80),Z1954,Z1954⟩,Z3353⟩,⟨⟨Z492,(R (R Z5054 u120 120) u124 124),Z492,Z492⟩,⟨(R u121 Z1270 121),(R Z6494 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7455 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3644⟩,⟨⟨Z650,(R (R Z5496 u114 114) u120 120),Z650,Z650⟩,⟨(R (R Z1497 u94 94) u125 125),Z6766,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u63 Z2413 63),(R Z7748 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R Z4116 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4216,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z657,Z5514,Z657,Z657⟩,⟨(R u63 Z1557 63),(R (R Z6783 u28 28) u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2431,(R Z7756 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u100 Z185 100),(R Z4594 u107 107),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z885 u20 20),(R (R Z5826 u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,(R Z6949 u28 28),Z1756,Z1756⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4861,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,Z6210,Z1088,Z1088⟩,⟨Z1969,(R Z7197 u80 80),Z1969,Z1969⟩,Z3373⟩,⟨⟨Z512,Z5212,Z512,Z512⟩,⟨(R u121 Z1279 121),Z6514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z7463 u80 80),Z2177,Z2177⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4283,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z714 7),(R Z5606 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,(R Z6839 u28 28),Z1600,Z1600⟩,⟨Z2485,Z7791,Z2485,Z2485⟩⟩,⟨⟨Z268,(R (R Z4683 u114 114) u120 120),Z268,Z268⟩,⟨(R Z940 u20 20),Z5978,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z7038 u80 80),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),(R Z4887 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z6290,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z7252 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422⟩,⟨⟨Z550,(R Z5338 u124 124),Z550,Z550⟩,⟨Z1359,Z6586,Z1359,Z1359⟩,⟨(R Z2213 u171 171),Z7513,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4344,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z768,Z5709,Z768,Z768⟩,⟨(R (R Z1653 u80 80) u94 94),Z6889,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z304 7),(R Z4748 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6050,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1871,(R Z7076 u80 80),Z1871,Z1871⟩,(R u57 Z3033 57)⟩,⟨⟨Z453,Z4958,Z453,Z453⟩,⟨(R u71 Z1172 71),Z6358,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u36 36),(R Z7298 u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3489⟩,⟨⟨Z582,(R Z5401 u124 124),Z582,Z582⟩,⟨Z1390,Z6690,Z1390,Z1390⟩,⟨(R Z2268 u36 36),(R Z7591 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4463 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),(R Z5768 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z6910,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z325 71),Z4803,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1046 u53 53),(R Z6130 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1919,Z7142,Z1919,Z1919⟩,(R u126 Z3306 126)⟩,⟨⟨Z481,(R Z5021 u107 107),Z481,Z481⟩,⟨(R u84 Z1225 84),Z6426,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2115 121),(R Z7420 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3548⟩,⟨⟨Z628,(R Z5462 u124 124),Z628,Z628⟩,⟨Z1461,Z6750,Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z7727,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4243 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5540 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1563 63),(R Z6789 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2451 u127 127),(R Z7762 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4614 u107 107) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5841 u114 114) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1782,Z6978,Z1782,Z1782⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z361 71),(R Z4866 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6230,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),(R Z7205 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3380⟩,⟨⟨Z519,(R Z5266 u124 124),Z519,Z519⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6534 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2187 u110 110),(R Z7470 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4305 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z722 7),(R (R Z5623 u107 107) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u127 127),(R Z6844 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2501 u110 110),Z7812,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z287,(R (R Z4688 u114 114) u124 124),Z287,Z287⟩,⟨(R u84 Z945 84),Z5994,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7049,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R Z6306 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z7258,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3428⟩,⟨⟨Z557,(R Z5371 u124 124),Z557,Z557⟩,⟨Z1372,Z6606,Z1372,Z1372⟩,⟨Z2245,(R Z7526 u28 28),Z2245,Z2245⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4364 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z774,(R Z5736 u124 124),Z774,Z774⟩,⟨(R (R Z1658 u80 80) u94 94),Z6893,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2629⟩,⟨⟨(R u7 Z309 7),Z4770,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1010 84),Z6070,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1894 u53 53),Z7082,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z461,(R Z4977 u124 124),Z461,Z461⟩,⟨Z1191,Z6374,Z1191,Z1191⟩,⟨(R u100 Z2057 100),Z7311,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3500⟩,⟨⟨(R Z594 u80 80),Z5421,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1421,Z6717,Z1421,Z1421⟩,⟨(R u100 Z2286 100),(R Z7596 u28 28),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4548 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),(R (R Z5776 u114 114) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z329 71),(R Z4810 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u117 Z1053 117),Z6146,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,Z7167,Z1931,Z1931⟩,Z3319⟩,⟨⟨Z485,(R Z5033 u120 120),Z485,Z485⟩,⟨(R u57 Z1242 57),Z6446,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3613⟩,⟨⟨Z635,(R Z5468 u115 115),Z635,Z635⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6755,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),(R Z7737 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4254,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5557 u107 107) u124 124),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1574,Z6795,Z1574,Z1574⟩,⟨Z2459,Z7769,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z902 84),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1791,(R Z6995 u28 28),Z1791,Z1791⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z4871 u107 107) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1121,Z6250,Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z7235,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3386⟩,⟨⟨Z540,(R Z5277 u107 107),Z540,Z540⟩,⟨Z1322,(R Z6550 u28 28),Z1322,Z1322⟩,⟨Z2196,(R Z7478 u80 80),Z2196,Z2196⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4316,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z745 71),(R Z5632 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6853,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2506 u80 80) u110 110)⟩,⟨⟨Z291,(R (R Z4722 u120 120) u124 124),Z291,Z291⟩,⟨(R u84 Z998 84),Z6010,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7057,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z428 65),Z4942,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z6322 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z7269,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3445⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5379 u120 120),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1377,Z6630,Z1377,Z1377⟩,⟨Z2252,Z7535,Z2252,Z2252⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4396,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z779,(R Z5753 u107 107),Z779,Z779⟩,⟨(R u1 Z1672 1),Z6897,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2635 u52 52) u179 179)⟩,⟨⟨(R u7 Z316 7),Z4777,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6086,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1899,Z7091,Z1899,Z1899⟩,(R u126 Z3201 126)⟩,⟨⟨Z470,(R Z4989 u124 124),Z470,Z470⟩,⟨(R Z1205 u20 20),Z6390,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2069 100),(R Z7358 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3506⟩,⟨⟨Z599,(R Z5429 u124 124),Z599,Z599⟩,⟨Z1426,(R Z6733 u80 80),Z1426,Z1426⟩,⟨Z2310,Z7627,Z2310,Z2310⟩,(R Z4027 u114 114)⟩⟩,⟨⟨⟨Z141,Z4563,Z141,Z141⟩,⟨(R u65 Z854 65),(R (R Z5794 u107 107) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u36 36),(R Z6934 u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2825⟩,⟨⟨(R u71 Z333 71),(R Z4824 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1060,Z6166,Z1060,Z1060⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7179,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3328⟩,⟨⟨Z489,(R (R Z5042 u114 114) u115 115),Z489,Z489⟩,⟨(R u57 Z1250 57),Z6478,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,(R (R Z7450 u28 28) u80 80),Z2140,Z2140⟩,Z3637⟩,⟨⟨Z646,(R Z5486 u124 124),Z646,Z646⟩,⟨Z1490,Z6761,Z1490,Z1490⟩,⟨(R u63 Z2404 63),(R Z7743 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4113 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z705,(R (R Z5575 u114 114) u124 124),Z705,Z705⟩,⟨Z1584,Z6813,Z1584,Z1584⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7778,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z247,(R Z4665 u124 124),Z247,Z247⟩,⟨Z917,Z5962,Z917,Z917⟩,⟨(R u100 Z1846 100),Z7001,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z389 1),(R Z4881 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1127 u94 94),Z6266,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),(R Z7248 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3413⟩,⟨⟨(R Z545 u107 107),(R (R Z5301 u114 114) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1339 u94 94),Z6570,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,(R Z7485 u80 80),Z2207,Z2207⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4332,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z751 71),(R (R Z5644 u115 115) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,Z6885,Z1637,Z1637⟩,(R u57 Z2522 57)⟩,⟨⟨Z295,Z4741,Z295,Z295⟩,⟨(R u84 Z1002 84),Z6030,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1862 100),(R (R Z7072 u28 28) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z444,(R Z4950 u124 124),Z444,Z444⟩,⟨(R u71 Z1165 71),(R Z6338 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2033,(R Z7294 u80 80),Z2033,Z2033⟩,Z3470⟩,⟨⟨Z575,(R (R Z5388 u107 107) u124 124),Z575,Z575⟩,⟨Z1385,Z6650,Z1385,Z1385⟩,⟨Z2261,Z7579,Z2261,Z2261⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z783,(R (R Z5758 u107 107) u120 120),Z783,Z783⟩,⟨(R u65 Z1694 65),(R Z6902 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z320 71),(R Z4796 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R Z6110 u80 80),Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z7128 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z477,(R Z5015 u114 114),Z477,Z477⟩,⟨Z1210,(R Z6410 u28 28),Z1210,Z1210⟩,⟨Z2083,(R (R Z7413 u28 28) u80 80),Z2083,Z2083⟩,Z3524⟩,⟨⟨Z620,(R Z5437 u114 114),Z620,Z620⟩,⟨(R u84 Z1434 84),Z6744,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7657,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4583 u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z869,(R (R (R Z5805 u107 107) u114 114) u124 124),Z869,Z869⟩,⟨Z1743,(R Z6940 u80 80),Z1743,Z1743⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 Z337 7),(R Z4835 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z6190,Z1076,Z1076⟩,⟨Z1957,(R (R Z7192 u28 28) u80 80),Z1957,Z1957⟩,Z3355⟩,⟨⟨Z493,Z5195,Z493,Z493⟩,⟨(R u121 Z1271 121),Z6498,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7456 u80 80),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3645⟩,⟨⟨Z651,(R (R Z5497 u114 114) u124 124),Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),Z6770,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2418 63),(R Z7750 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z4192⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34047 ok34047)
