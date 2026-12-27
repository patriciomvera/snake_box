import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s18030 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785693300752428) (lf 90117) (lf 90117)) (lf 335909) (lf 14027448523) (lf 3187075)) (node (node (lf 112711552966797) (lf 9150639015030982262860) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 9076798002144061571270) (lf 3260743)) (node (node (lf 117110136283269) (lf 1071931485487349768) (lf 117110136283269) (lf 117110136283269)) (lf 1405189058732671016) (lf 123709890896033) (lf 15704612970)) (node (node (lf 1318945) (lf 7305793443383040573466) (lf 1318945) (lf 1318945)) (lf 113263053914246) (lf 61030076833871) (lf 116561118134336))) (node (node (node (lf 1204363) (lf 8855256909476329340980) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 132506252353741) (lf 3162391)) (node (node (lf 1695889) (lf 1117010363385954390) (lf 1695889) (lf 1695889)) (lf 132503030800529) (lf 136903762043093) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 6272559594774731063308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094074925) (lf 7449927719) (lf 100066027552796)) (node (node (lf 1008911880453079184) (lf 882798990016888874) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 5436383241) (lf 132507191877809) (lf 131955623329876))) (node (node (node (lf 11074117765) (lf 1116992771199893558) (lf 11074117765) (lf 11074117765)) (lf 11068316686594672459788) (lf 1728707) (lf 3195173)) (node (node (lf 3288604689) (lf 720652914045222924) (lf 3288604689) (lf 3288604689)) (lf 12550824099) (lf 1810589) (lf 3187075)) (node (node (lf 18143888236565) (lf 7305631306099873546252) (lf 18143888236565) (lf 18143888236565)) (lf 12953452704) (lf 827433) (lf 136350717116456)) (node (node (lf 29140078338083) (lf 1071971067906097214) (lf 29140078338083) (lf 29140078338083)) (lf 129206509461699) (lf 1859763) (lf 16643981414))) (node (node (node (lf 79174032212100) (lf 1116994970223149114) (lf 79174032212100) (lf 79174032212100)) (lf 4228259887) (lf 9003002018649834291348) (lf 3309873)) (node (node (lf 1812127763) (lf 5903651732698609958920) (lf 1812127763) (lf 1812127763)) (lf 135801968320663) (lf 14967038159) (lf 11543863340)) (node (node (lf 2214846491) (lf 5903651740395191353366) (lf 2214846491) (lf 2214846491)) (lf 6778691653) (lf 1071986469458493610) (lf 128654940913716)) (node (lf 88859811120685952419553286) (lf 8117504253868195217548) (lf 16712130743) (lf 954855486690852904)))) (node (node (node (node (lf 155659) (lf 9150503889449974857772) (lf 155659) (lf 155659)) (lf 335881) (lf 13893198023) (lf 3416479)) (node (node (lf 7527046286980976582794) (lf 9150593983432754987092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 91882494649641645491159056) (lf 9076798002144061472918) (lf 3342667)) (node (node (lf 954862087049461892) (lf 7674737322161552801800) (lf 954862087049461892) (lf 954862087049461892)) (lf 11584834534455804051498) (lf 1013431976714698912) (lf 92368305700904)) (node (node (lf 10625756967207516225552) (lf 1071944679626883104) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 5436399685) (lf 131957436268718) (lf 131954281152576))) (node (node (node (lf 1597587) (lf 9150503893848021368884) (lf 1597587) (lf 1597587)) (lf 8633859947400709554314) (lf 1008921229322190992) (lf 3293463)) (node (node (lf 1302663) (lf 128649974825060) (lf 1302663) (lf 1302663)) (lf 8855301943827497320592) (lf 136354006221012) (lf 3342697)) (node (node (lf 85231410240267290920763402) (lf 7305577262904345001996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4362592315) (lf 8121016421) (lf 10469802012)) (node (node (lf 2885984291) (lf 882802288551772208) (lf 2885984291) (lf 2885984291)) (lf 729169) (lf 1085498367919390896) (lf 14362132566))) (node (node (node (lf 13221798021) (lf 864793389747929146) (lf 13221798021) (lf 13221798021)) (lf 97318390243469) (lf 12544308434414017740820) (lf 3260711)) (node (node (lf 10805715085) (lf 93466340605994) (lf 10805715085) (lf 10805715085)) (lf 93091568025196665124454420) (lf 14832804045) (lf 3416479)) (node (node (lf 10478020865789331144716) (lf 891789696731430924) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 13624713411) (lf 991273) (lf 11543543852)) (node (node (lf 99517145063587) (lf 8781560015069509140550) (lf 99517145063587) (lf 99517145063587)) (lf 44535388921869) (lf 958565) (lf 7084324429206577840156))) (node (node (node (lf 106507) (lf 9150666026733141884986) (lf 106507) (lf 106507)) (lf 7449468971) (lf 103367511432038939215151174) (lf 3227961)) (node (node (lf 14161191059) (lf 6125057697579801018376) (lf 14161191059) (lf 14161191059)) (lf 1107986125593821334) (lf 53332689952801) (lf 12483387450)) (node (node (lf 2080595991) (lf 765694404186161174) (lf 2080595991) (lf 2080595991)) (lf 116561924366530) (lf 15906726093) (lf 105565330604086)) (node (lf 783718705347707014) (lf 8707854109071898083468) (lf 991321) (lf 1080956277062680616)))) (node (node (node (node (lf 548899) (lf 1008900881242652716) (lf 548899) (lf 548899)) (lf 97318121808009) (lf 16040714439) (lf 3260681)) (node (node (lf 385055) (lf 1117009263874310228) (lf 385055) (lf 385055)) (lf 132504104607919) (lf 5973401685) (lf 3424597)) (node (node (lf 10256777044239291965446) (lf 7969903241739952013320) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12550815898) (lf 7181475939) (lf 1117004867103031372)) (node (node (lf 106113677893777) (lf 7674737337554715590692) (lf 106113677893777) (lf 106113677893777)) (lf 5973352519) (lf 131407344681134) (lf 123158993305676))) (node (node (node (lf 872488965) (lf 9150639001836842729524) (lf 872488965) (lf 872488965)) (lf 1417261) (lf 5839167571) (lf 3293467)) (node (node (lf 1695919) (lf 1117021358502264932) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 122060556353738) (lf 3457387)) (node (node (lf 10671595675) (lf 8191020978444014092300) (lf 10671595675) (lf 10671595675)) (lf 1581121) (lf 925799) (lf 98967321215016)) (node (node (lf 12013838499) (lf 936856480001851454) (lf 12013838499) (lf 12013838499)) (lf 1663051) (lf 679987) (lf 131956428636256))) (node (node (node (lf 581639) (lf 9150449853951027707962) (lf 581639) (lf 581639)) (lf 792728653582860428) (lf 117112149942421) (lf 3195179)) (node (node (lf 11879456905) (lf 5682227753418909384712) (lf 11879456905) (lf 11879456905)) (lf 1098977826827436180) (lf 6510338135) (lf 3539325)) (node (node (lf 88521223348365) (lf 7674737324360576057356) (lf 88521223348365) (lf 88521223348365)) (lf 14161600707) (lf 1630363545429098570) (lf 100067638165556)) (node (lf 99517413499013) (lf 130306155323595) (lf 2007253) (lf 9150449837458353291292))) (node (node (node (lf 1155211) (lf 1116998268758032448) (lf 1155211) (lf 1155211)) (lf 11879702699) (lf 122610110881943) (lf 3391803)) (node (node (lf 12013756563) (lf 7674593206973476683784) (lf 12013756563) (lf 12013756563)) (lf 8120623157) (lf 1585320401054597152) (lf 15033171975)) (node (node (lf 6375596055) (lf 972859988790198294) (lf 6375596055) (lf 6375596055)) (lf 954875284410613892) (lf 15906480301) (lf 12214648886)) (node (lf 2751782949) (lf 6376005711) (lf 25502318652) (lf 7822257251347178405932)))) (node (node (node (node (lf 1335429) (lf 1080958476085936172) (lf 1335429) (lf 1335429)) (lf 96768366002312) (lf 7583965261) (lf 3244303)) (node (node (lf 1187979) (lf 8855491114249139077204) (lf 1187979) (lf 1187979)) (lf 132504104607917) (lf 6510288981) (lf 3359063)) (node (node (lf 819742003734659206) (lf 5682263784414951669772) (lf 819742003734659206) (lf 819742003734659206)) (lf 4094124077) (lf 128658095751330) (lf 1117021359777448042)) (node (node (lf 864779649745649808) (lf 972868784883220518) (lf 864779649745649808) (lf 864779649745649808)) (lf 5973270537) (lf 62129856716849) (lf 136353133035596))) (node (node (node (lf 10000343173) (lf 1008906378800791606) (lf 10000343173) (lf 10000343173)) (lf 24741897609229) (lf 14295916691) (lf 3178785)) (node (node (lf 2214731789) (lf 1117024657037197414) (lf 2214731789) (lf 2214731789)) (lf 12148170899) (lf 122059885199514) (lf 3482023)) (node (node (lf 12550660251) (lf 6272586616372495335436) (lf 12550660251) (lf 12550660251)) (lf 4362477601) (lf 8121098341) (lf 116559507521576)) (node (node (lf 15235080355) (lf 936857579513495614) (lf 15235080355) (lf 15235080355)) (lf 13758980291) (lf 2023651) (lf 16107044964))) (node (node (node (lf 1630343) (lf 1008908577824047162) (lf 1630343) (lf 1630343)) (lf 1062946280693858444) (lf 121510330671253) (lf 3178801)) (node (node (lf 14027202705) (lf 5903633718300100444168) (lf 14027202705) (lf 14027202705)) (lf 4228309015) (lf 15101321423) (lf 3441023)) (node (node (lf 990879889489084556) (lf 693635710636474388) (lf 990879889489084556) (lf 990879889489084556)) (lf 8338874188302428700867) (lf 131407411962027) (lf 117659824472116)) (node (lf 810742502202318980) (lf 114912724033677) (lf 974951) (lf 7084387486198430908456))) (node (node (node (lf 42334217805837) (lf 9150539935839179931724) (lf 42334217805837) (lf 42334217805837)) (lf 16040452267) (lf 135804653068487) (lf 3309887)) (node (node (lf 99516339626131) (lf 882780298319216648) (lf 99516339626131) (lf 99516339626131)) (lf 4362510377) (lf 123710025179297) (lf 1138788)) (node (node (lf 10671579287) (lf 6125039693076896153626) (lf 10671579287) (lf 10671579287)) (lf 56630687948871) (lf 7584211051) (lf 105565599039546)) (node (lf 3288670247) (lf 7449731147) (lf 210014640652382) (lf 8855274919476792344620))))) (node (node (node (node (node (lf 155653) (lf 8633941012189639344172) (lf 155653) (lf 155653)) (lf 3288670217) (lf 14027448519) (lf 3195139)) (node (node (lf 6346382602072256233604) (lf 9150666036628746534988) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 91880723694654925561987088) (lf 8191327264458147414166) (lf 3293511)) (node (node (lf 810733704834072708) (lf 7305793433487435923464) (lf 810733704834072708) (lf 810733704834072708)) (lf 1405189058732654632) (lf 123709622460577) (lf 16107266160)) (node (node (lf 53330676293661) (lf 7969786161343779700768) (lf 53330676293661) (lf 53330676293661)) (lf 117661100425350) (lf 7449927759) (lf 117660629778496))) (node (node (node (lf 1335435) (lf 9150404814656219037748) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 132505178579089) (lf 3211543)) (node (node (lf 1302667) (lf 9150639020528540401750) (lf 1302667) (lf 1302667)) (lf 132504104607889) (lf 136904298930391) (lf 3424613)) (node (node (lf 1269787) (lf 6493920523659648335884) (lf 1269787) (lf 1269787)) (lf 4094074909) (lf 6912794663) (lf 105563585773596)) (node (node (lf 1008911880453062800) (lf 972870983906476074) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 729157) (lf 132507057660081) (lf 136353669906516))) (node (node (node (lf 13221601413) (lf 1080963973644075062) (lf 13221601413) (lf 13221601413)) (lf 97318390292645) (lf 1728659) (lf 3162407)) (node (node (lf 5436088337) (lf 738667312554737676) (lf 5436088337) (lf 5436088337)) (lf 12550824083) (lf 15101305045) (lf 3219847)) (node (node (lf 18143888236557) (lf 7231862344203410636812) (lf 18143888236557) (lf 18143888236557)) (lf 12953452704) (lf 991345) (lf 98967589650476)) (node (node (lf 29140078338053) (lf 7674737355146901635140) (lf 29140078338053) (lf 29140078338053)) (lf 15772246211) (lf 1728691) (lf 136355146301546))) (node (node (node (lf 756683911430455428) (lf 1080966172667330618) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 1761367) (lf 3424565)) (node (node (lf 10134659219) (lf 6125039683181291503624) (lf 10134659219) (lf 10134659219)) (lf 100617260679318) (lf 14967038111) (lf 12214919222)) (node (node (lf 2214846487) (lf 8191075027137100775446) (lf 2214846487) (lf 2214846487)) (lf 55531042086981) (lf 1062978719843958954) (lf 131953475846196)) (node (lf 88859811120685952352403462) (lf 8707800064226900869260) (lf 16577650871) (lf 92365822656552)))) (node (node (node (node (lf 286731) (lf 954857685714108460) (lf 286731) (lf 286731)) (lf 97318121824421) (lf 14966972619) (lf 3383707)) (node (node (lf 7527046286980775231620) (lf 116555078467668) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 97318524526761) (lf 9076798001593970114710) (lf 3457357)) (node (node (lf 954862087519248516) (lf 7969885227341442498568) (lf 954862087519248516) (lf 954862087519248516)) (lf 11584834534455803985946) (lf 1013431976446263456) (lf 864785690750451719)) (node (node (lf 106113677910173) (lf 7305793446681575456800) (lf 106113677910173) (lf 106113677910173)) (lf 5973270597) (lf 1080995317913600174) (lf 136352327729216))) (node (node (node (lf 1597603) (lf 9150539922645040398388) (lf 1597603) (lf 1597603)) (lf 8633913991695816810634) (lf 1080978823360118928) (lf 3195163)) (node (node (lf 1695879) (lf 131948912361572) (lf 1695879) (lf 1695879)) (lf 8855301943827497287824) (lf 136354476007638) (lf 3359083)) (node (node (lf 10404224882845061103626) (lf 7453151215494289850380) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 4362592311) (lf 843877) (lf 10469818396)) (node (node (lf 2886000675) (lf 972874282441359408) (lf 2886000675) (lf 2886000675)) (lf 5973352457) (lf 132507124760752) (lf 131955757547606))) (node (node (node (lf 73735) (lf 864793389882146874) (lf 73735) (lf 73735)) (lf 130304007577765) (lf 12544308436063486509076) (lf 3309863)) (node (node (lf 11879456909) (lf 118755108257854) (lf 11879456909) (lf 11879456909)) (lf 99517816152213) (lf 14832803997) (lf 3441021)) (node (node (lf 10478020867438799912972) (lf 972854491232059404) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 14161584323) (lf 13282196226605658701864) (lf 11543560236)) (node (node (lf 99517413499043) (lf 7969930297422576746566) (lf 99517413499043) (lf 99517413499043)) (lf 1495237412451287052) (lf 958549) (lf 9150359765465805717532))) (node (node (node (lf 221195) (lf 9150503900445091135552) (lf 221195) (lf 221195)) (lf 4228243495) (lf 119311441748167) (lf 3277113)) (node (node (lf 10403111059) (lf 6494001586253917896712) (lf 10403111059) (lf 10403111059)) (lf 135252212498582) (lf 53332287299617) (lf 12885426183)) (node (node (lf 4228112411) (lf 882787994900611094) (lf 4228112411) (lf 4228112411)) (lf 954875284410613892) (lf 15906726061) (lf 117659958689846)) (node (lf 819750800968704134) (lf 1695823) (lf 16712122612) (lf 1116985074618515496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94564845912108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 792726454291169416) (lf 16040845519) (lf 3293449)) (node (node (lf 647199) (lf 1053958868151615572) (lf 647199) (lf 647199)) (lf 106114751766697) (lf 6510288983) (lf 3473749)) (node (node (lf 84023517546408279781031942) (lf 7969930263337716285448) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550750362) (lf 7181492323) (lf 1117009265149542484)) (node (node (lf 123705863938193) (lf 765703200279183398) (lf 123705863938193) (lf 123705863938193)) (lf 663623) (lf 1974385) (lf 13691027532))) (node (node (node (lf 2483101701) (lf 9150666023434607001652) (lf 2483101701) (lf 2483101701)) (lf 26941055131685) (lf 14430150867) (lf 3473693)) (node (node (lf 7600842271574581133446) (lf 1117024657037197412) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12282405043) (lf 122060556353690) (lf 3506539)) (node (node (lf 102814874558611) (lf 8781316788803793485836) (lf 102814874558611) (lf 102814874558611)) (lf 4362592305) (lf 991335) (lf 100066832859176)) (node (node (lf 15235063971) (lf 972885277557686334) (lf 15235063971) (lf 15235063971)) (lf 12175202411205714526218) (lf 13651122103079349665842) (lf 136354475212896))) (node (node (node (lf 1122439) (lf 954865382295502906) (lf 1122439) (lf 1122439)) (lf 1062946280693907620) (lf 121510599237829) (lf 3309867)) (node (node (lf 14026940553) (lf 6124949611188743929864) (lf 14026940553) (lf 14026940553)) (lf 134152566636692) (lf 6376054863) (lf 3359103)) (node (node (lf 121506840682645) (lf 5682272796012252938260) (lf 121506840682645) (lf 121506840682645)) (lf 15235342531) (lf 1630363545429098538) (lf 102266661453876)) (node (lf 810742502202319010) (lf 130305886871693) (lf 2007221) (lf 9150638988642703196188))) (node (node (node (lf 1269899) (lf 1080969471202213952) (lf 1269899) (lf 1269899)) (lf 11879702695) (lf 135804250415303) (lf 3473723)) (node (node (lf 7748434236364146507923) (lf 8781397851398063046664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362526761) (lf 123710025212121) (lf 15033491552)) (node (node (lf 10805829787) (lf 999881586957074454) (lf 10805829787) (lf 10805829787)) (lf 116561924366468) (lf 1080994218401956012) (lf 128655075131446)) (node (lf 2751782949) (lf 7449747535) (lf 1941725) (lf 837764095402262572)))) (node (node (node (node (lf 1597573) (lf 1116987273641771052) (lf 1597573) (lf 1597573)) (lf 96768365985928) (lf 62128917192781) (lf 3260687)) (node (node (lf 1187975) (lf 9150639019429028773972) (lf 1187975) (lf 1187975)) (lf 132503030833297) (lf 8120901717) (lf 3318163)) (node (node (lf 963857191810515078) (lf 5903624713299868942348) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094124061) (lf 6778560549) (lf 1117024658312331376)) (node (node (lf 1008894837821505680) (lf 999890383050096678) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 581641) (lf 7583965233) (lf 117661971955796))) (node (node (node (lf 11074084997) (lf 100062404050998) (lf 11074084997) (lf 11074084997)) (lf 33538124898317) (lf 1761491) (lf 3244321)) (node (node (lf 2214731785) (lf 9150666053121420951658) (lf 2214731785) (lf 2214731785)) (lf 12550856883) (lf 1843421) (lf 3424627)) (node (node (lf 12550627475) (lf 693631312589963276) (lf 12550627475) (lf 12550627475)) (lf 12953452704) (lf 925797) (lf 117659019165736)) (node (node (lf 12013887651) (lf 972886377069330494) (lf 12013887651) (lf 12013887651)) (lf 129206375243971) (lf 2023635) (lf 16643981412))) (node (node (node (lf 9740061023700435124228) (lf 9150593969139103825978) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433647) (lf 9003002018649834406084) (lf 3211569)) (node (node (lf 7674638256168252833928) (lf 6124994647185017716744) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691307031) (lf 15101321375) (lf 3473791)) (node (node (lf 990878240020267148) (lf 6272613642368306118676) (lf 990878240020267148) (lf 990878240020267148)) (lf 1613893) (lf 131407411765419) (lf 123157382692916)) (node (lf 1368103) (lf 130306155323533) (lf 974935) (lf 864783494277496872))) (node (node (node (lf 112710479126669) (lf 1117004865827799116) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 122609976533143) (lf 3350935)) (node (node (lf 117110136283283) (lf 891787497708175368) (lf 117110136283283) (lf 117110136283283)) (lf 8120705077) (lf 123710025113761) (lf 1106022)) (node (node (lf 14966579355) (lf 6272613645666841002010) (lf 14966579355) (lf 14966579355)) (lf 98531217821735768159698950) (lf 7584211047) (lf 12483067962)) (node (lf 2751782921) (lf 6375989319) (lf 210014640652350) (lf 9150422824656682041388))))) (node (node (node (node (node (lf 286725) (lf 8855301941074556616748) (lf 286725) (lf 286725)) (lf 401449) (lf 14966989007) (lf 3252619)) (node (node (lf 7526974222789667537028) (lf 8265105231896812109908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 91882494649641645491191848) (lf 9076798002144061571222) (lf 3342663)) (node (node (lf 954848892909928580) (lf 7674728314962298044424) (lf 954848892909928580) (lf 954848892909928580)) (lf 1531963) (lf 1013431976714764496) (lf 16644137080)) (node (node (lf 10625612834976808796176) (lf 882793492458749984) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 117661570228358) (lf 132507192090799) (lf 12885721152))) (node (node (node (lf 1597579) (lf 8855301945472603127860) (lf 1597579) (lf 1597579)) (lf 90068884532267569981440010) (lf 132506252353681) (lf 3227927)) (node (node (lf 1433739) (lf 1053965465221365856) (lf 1433739) (lf 1433739)) (lf 7084346957107568115856) (lf 136904298930389) (lf 3457381)) (node (node (lf 32437673631771) (lf 666609714825691148) (lf 32437673631771) (lf 32437673631771)) (lf 4094009373) (lf 61029808136231) (lf 117658213859356)) (node (node (lf 1335331) (lf 1071950177185021994) (lf 1335331) (lf 1335331)) (lf 5973254153) (lf 132507124990160) (lf 123159664394326))) (node (node (node (lf 11074183301) (lf 1116992771199909942) (lf 11074183301) (lf 11074183301)) (lf 130304007577771) (lf 12544308436063486623812) (lf 3211559)) (node (node (lf 5436219409) (lf 792710508083281932) (lf 5436219409) (lf 5436219409)) (lf 1482805) (lf 15101305037) (lf 3375485)) (node (node (lf 15944730714125) (lf 7453250294686092181516) (lf 15944730714125) (lf 15944730714125)) (lf 5033746499) (lf 8121098281) (lf 105564659515436)) (node (node (lf 55528894341157) (lf 7969885260326791331908) (lf 55528894341157) (lf 55528894341157)) (lf 8634004080183119200394) (lf 1108019663920054450) (lf 136355548954736))) (node (node (node (lf 92368171745412) (lf 1116994970223165498) (lf 92368171745412) (lf 92368171745412)) (lf 3154468903) (lf 48934106488855) (lf 3522869)) (node (node (lf 10403094675) (lf 7231844327605877866504) (lf 10403094675) (lf 10403094675)) (lf 135252212596902) (lf 1008928926440472734) (lf 12214951990)) (node (node (lf 4228128799) (lf 7305658333195195957270) (lf 4228128799) (lf 4228128799)) (lf 117111747289283) (lf 1071985919098699946) (lf 136351522422836)) (node (lf 100617059377319) (lf 8707854109071898132620) (lf 136356019486902) (lf 1080956277062664232)))) (node (node (node (node (lf 548875) (lf 9150539918246993887276) (lf 548875) (lf 548875)) (lf 92919941079177) (lf 16040714443) (lf 3178761)) (node (node (lf 253969) (lf 1053958868151599188) (lf 253969) (lf 253969)) (lf 106114751783081) (lf 1777753) (lf 3490125)) (node (node (lf 10256632915856606773254) (lf 8191246156226359771144) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11584825526706189451290) (lf 1013430876934635680) (lf 1116987274916986924)) (node (node (lf 123705863954589) (lf 7674737335355692335136) (lf 123705863954589) (lf 123705863954589)) (lf 581701) (lf 1080995317913600174) (lf 116561923440716))) (node (node (node (lf 7158066364012550996100) (lf 9150548929844295155764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8633913990596238000266) (lf 1080987069898670224) (lf 3244315)) (node (node (lf 1433759) (lf 136347495743588) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 136354476007636) (lf 3391851)) (node (node (lf 87421711769747) (lf 7674512144379207122956) (lf 87421711769747) (lf 87421711769747)) (lf 4228341815) (lf 6913040425) (lf 131951865233436)) (node (node (lf 11208532131) (lf 891820483057057854) (lf 11208532131) (lf 11208532131)) (lf 663561) (lf 132506990543024) (lf 136353804124246))) (node (node (node (lf 188423) (lf 8633941019886220738618) (lf 188423) (lf 188423)) (lf 130304007577741) (lf 119311307530437) (lf 3326247)) (node (node (lf 14026940557) (lf 5460866824533992112136) (lf 14026940557) (lf 14026940557)) (lf 134152566751396) (lf 14832738461) (lf 3473789)) (node (node (lf 88521223397525) (lf 7305793435686459179020) (lf 88521223397525) (lf 88521223397525)) (lf 15235326147) (lf 1925227) (lf 131952938975276)) (node (node (lf 99517413531813) (lf 8781650087062056714310) (lf 99517413531813) (lf 99517413531813)) (lf 1495239061920055308) (lf 958517) (lf 7084387479601361141788))) (node (node (node (lf 352267) (lf 9150539929242110165056) (lf 352267) (lf 352267)) (lf 7449468967) (lf 122610110881991) (lf 3309881)) (node (node (lf 12013723795) (lf 747672309095251976) (lf 12013723795) (lf 12013723795)) (lf 4362526773) (lf 1585320401457315920) (lf 12886007872)) (node (node (lf 6375596059) (lf 891795194289569814) (lf 6375596059) (lf 6375596059)) (lf 112163408068740) (lf 16175177933) (lf 123157516910646)) (node (lf 819750800901554310) (lf 5436465227) (lf 136905708437720) (lf 9150666016837537234984)))) (node (node (node (node (lf 1138821) (lf 1080958476085919788) (lf 1138821) (lf 1138821)) (lf 96768366002340) (lf 1712209) (lf 3162383)) (node (node (lf 647215) (lf 1080980466318491732) (lf 647215) (lf 647215)) (lf 97318390276241) (lf 66526963769431) (lf 3490133)) (node (node (lf 118209782145171) (lf 8781623031379431981064) (lf 118209782145171) (lf 118209782145171)) (lf 102816283967642) (lf 15772442819) (lf 136348770959460)) (node (node (lf 123708011454621) (lf 8781442903887011250214) (lf 123708011454621) (lf 123708011454621)) (lf 5436399625) (lf 7584211025) (lf 13691043916))) (node (node (node (lf 4630585349) (lf 9150422830154240180278) (lf 4630585349) (lf 4630585349)) (lf 26941055131661) (lf 1745107) (lf 3490077)) (node (node (lf 1187857) (lf 1080992560946430054) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 122060556288154) (lf 3285391)) (node (node (lf 10537361555) (lf 5682272791614206427148) (lf 10537361555) (lf 10537361555)) (lf 4362592289) (lf 8121016361) (lf 102265856147496)) (node (node (lf 11476983971) (lf 999906875724562494) (lf 11476983971) (lf 11476983971)) (lf 12175328513094792527882) (lf 2023669) (lf 835684))) (node (node (node (lf 1237127) (lf 9150539925943575281722) (lf 1237127) (lf 1237127)) (lf 1062946280693907596) (lf 121510599237781) (lf 3375405)) (node (node (lf 11879587985) (lf 7231754255613330292744) (lf 11879587985) (lf 11879587985)) (lf 1499191) (lf 6376054815) (lf 3383707)) (node (node (lf 720662262378037388) (lf 6125012668180596998164) (lf 720662262378037388) (lf 720662262378037388)) (lf 14161633475) (lf 1630361895557480490) (lf 105565196386356)) (node (lf 774711505958748292) (lf 121510062301381) (lf 2023543) (lf 6863008542915004121128))) (node (node (node (lf 1400971) (lf 1116998268758048832) (lf 1400971) (lf 1400971)) (lf 16040468655) (lf 119311441649815) (lf 3244351)) (node (node (lf 1220629) (lf 7969759126551875895304) (lf 1220629) (lf 1220629)) (lf 8120705079) (lf 123710025212113) (lf 15033171979)) (node (node (lf 10805829783) (lf 1071939182068744214) (lf 10805829783) (lf 10805829783)) (lf 6912925767) (lf 1957999) (lf 131953610063926)) (node (lf 3288670247) (lf 5302214727) (lf 16376496348) (lf 837764095536480300)))) (node (node (node (node (lf 1138823) (lf 9150638997438796218412) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 7584096337) (lf 3293455)) (node (node (lf 1302673) (lf 9150666041026793046100) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 8120967257) (lf 3408225)) (node (node (lf 963870385950048390) (lf 6051198665889813790732) (lf 963870385950048390) (lf 963870385950048390)) (lf 4362575917) (lf 13134604253569890156580) (lf 94568469331996)) (node (node (lf 1008911880453079196) (lf 7674737338654227218470) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 5973352517) (lf 1657386792661942320) (lf 123159530176596))) (node (node (node (lf 13221568645) (lf 1053942375477182518) (lf 13221568645) (lf 13221568645)) (lf 33538124849165) (lf 14430134467) (lf 3277089)) (node (node (lf 3288473609) (lf 747672312786239496) (lf 3288473609) (lf 3288473609)) (lf 12282388643) (lf 1810645) (lf 3252619)) (node (node (lf 6862900449933387776138) (lf 6272613637970259607564) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1581232) (lf 991333) (lf 11275108392)) (node (node (lf 15235113123) (lf 1071965570347876414) (lf 15235113123) (lf 15235113123)) (lf 15772262603) (lf 2023603) (lf 15704342630))) (node (node (node (lf 92918464454789) (lf 102261427306554) (lf 92918464454789) (lf 92918464454789)) (lf 3288719403) (lf 9003002018649834406036) (lf 3244337)) (node (node (lf 1204243) (lf 675614715057192968) (lf 1204243) (lf 1204243)) (lf 34638307581975) (lf 123710025162959) (lf 3506559)) (node (node (lf 990879889489035404) (lf 720657308400746516) (lf 990879889489035404) (lf 990879889489035404)) (lf 5704884293) (lf 1071986469458690250) (lf 12080414772)) (node (lf 88858040197222780681601030) (lf 130305886822541) (lf 974903) (lf 7822338313941447966760))) (node (node (node (lf 112710479093893) (lf 1080976068271980620) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 135804653068439) (lf 3547567)) (node (node (lf 99516339626117) (lf 936823494652968968) (lf 99516339626117) (lf 99516339626117)) (lf 8120606761) (lf 123709890961617) (lf 835595)) (node (node (lf 14966579351) (lf 720660606935629850) (lf 14966579351) (lf 14966579351)) (lf 118211393151171) (lf 7584211023) (lf 12483084346)) (node (lf 335911) (lf 7449731143) (lf 210014640521278) (lf 7822284272944942678060))))) (node (node (node (node (node (lf 548869) (lf 9150449846254446313516) (lf 548869) (lf 548869)) (lf 3288670217) (lf 16040730831) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 9150548947436481200212) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 91882494582086001678942224) (lf 9076770979996205891734) (lf 3195211)) (node (node (lf 954862087519248530) (lf 7969876220142187741192) (lf 954862087519248530) (lf 954862087519248530)) (lf 34638576050203) (lf 1013431976714764448) (lf 1116978478823964700)) (node (node (lf 10625756950164884652048) (lf 972865486348337184) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 963883583311200390) (lf 131957436268750) (lf 12885737536))) (node (node (node (lf 1335443) (lf 9150449850652492824628) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 1080987069898670284) (lf 3277079)) (node (node (lf 1695883) (lf 1080987063388258400) (lf 1695883) (lf 1695883)) (lf 8855234388183685070992) (lf 123159866687700) (lf 3506533)) (node (node (lf 32437539397651) (lf 7231790286609372577804) (lf 32437539397651) (lf 32437539397651)) (lf 35738356244535) (lf 7584145509) (lf 123155772080156)) (node (node (lf 2617548835) (lf 7969876238833885413418) (lf 2617548835) (lf 2617548835)) (lf 565257) (lf 132507124990128) (lf 14362116182))) (node (node (node (lf 13221666949) (lf 7822284280641524072506) (lf 13221666949) (lf 13221666949)) (lf 130303739125925) (lf 12544308436063486623764) (lf 3227943)) (node (node (lf 9731940489) (lf 792723702222815268) (lf 9731940489) (lf 9731940489)) (lf 3557072917) (lf 15101304989) (lf 3391869)) (node (node (lf 18143888187405) (lf 882782497342472204) (lf 18143888187405) (lf 18143888187405)) (lf 13356277955) (lf 925737) (lf 117659287601196)) (node (node (lf 88255274378863047984037892) (lf 7969930296323065118788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1679437) (lf 991349) (lf 6862963500321660567580))) (node (node (node (lf 92368641532038) (lf 9150639005135377612858) (lf 92368641532038) (lf 92368641532038)) (lf 4228243499) (lf 52232641372183) (lf 3178809)) (node (node (lf 12013707411) (lf 7305631303900850290696) (lf 12013707411) (lf 12013707411)) (lf 135252212596886) (lf 1843297) (lf 12483354682)) (node (node (lf 6375612447) (lf 7969741119849947774998) (lf 6375612447) (lf 6375612447)) (lf 117111747289221) (lf 16175177963) (lf 102266795671606)) (node (lf 6715398561535624495238) (lf 8707854107422429315212) (lf 2039929) (lf 1116985074618499112)))) (node (node (node (node (lf 286739) (lf 9150548925446248644652) (lf 286739) (lf 286739)) (lf 97318121824393) (lf 14966972615) (lf 3227913)) (node (node (lf 647185) (lf 1080980466318475348) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 53332287348821) (lf 3375445)) (node (node (lf 10256777031044682629126) (lf 8781541966586139164680) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550815914) (lf 6913040483) (lf 100064618643510)) (node (node (lf 123708011454623) (lf 8191246169420499304480) (lf 123708011454623) (lf 123708011454623)) (lf 4765294601) (lf 131957436039342) (lf 117661435084876))) (node (node (node (lf 1089541) (lf 1080962874132447284) (lf 1089541) (lf 1089541)) (lf 8633913991695749628042) (lf 1080987069898653840) (lf 3277083)) (node (node (lf 1695903) (lf 1080992560946430052) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 14966939803) (lf 3441003)) (node (node (lf 102815008792731) (lf 7969660049559096819724) (lf 102815008792731) (lf 102815008792731)) (lf 96111964126363120197550110) (lf 8121098343) (lf 136349911810076)) (node (node (lf 11476967587) (lf 909834881834975294) (lf 11476967587) (lf 11476967587)) (lf 729097) (lf 811091) (lf 15033221216))) (node (node (node (lf 319495) (lf 8855301948771138011194) (lf 319495) (lf 319495)) (lf 130303739076749) (lf 119311307530389) (lf 3162411)) (node (node (lf 10805715081) (lf 5534653800828964536328) (lf 10805715081) (lf 10805715081)) (lf 134152566751380) (lf 1826911) (lf 3506557)) (node (node (lf 86322065875085) (lf 7674728317161321299980) (lf 86322065875085) (lf 86322065875085)) (lf 13624729795) (lf 61030076604459) (lf 136350985551916)) (node (lf 99517145063557) (lf 114912724082885) (lf 2040053) (lf 9150422815860589019164))) (node (node (node (lf 614411) (lf 1053947873035321408) (lf 614411) (lf 614411)) (lf 7449600047) (lf 135804653084887) (lf 3359035)) (node (node (lf 14161207443) (lf 7305658325498614562824) (lf 14161207443) (lf 14161207443)) (lf 3691421737) (lf 1585320401457315872) (lf 12885426187)) (node (node (lf 4228112407) (lf 936831191234363414) (lf 4228112407) (lf 4228112407)) (lf 116561454579844) (lf 16175177901) (lf 12214632502)) (node (lf 1384489) (lf 5436465223) (lf 16712106200) (lf 7084387488397454164012)))) (node (node (node (node (lf 1204357) (lf 1116987273641754668) (lf 1204357) (lf 1204357)) (lf 92919873962120) (lf 6510223437) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 1117009263874326612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 132503030833321) (lf 8120901719) (lf 3539285)) (node (node (lf 118209782210711) (lf 5534689831825006821388) (lf 118209782210711) (lf 118209782210711)) (lf 4362575931) (lf 15772442787) (lf 131950724382822)) (node (node (lf 123708011454609) (lf 891803990382592038) (lf 123708011454609) (lf 123708011454609)) (lf 729159) (lf 7584210993) (lf 131955086458956))) (node (node (node (lf 9463472261) (lf 9150449851752004452406) (lf 9463472261) (lf 9463472261)) (lf 33538124898341) (lf 14295916739) (lf 3522845)) (node (node (lf 1140957193) (lf 1117021358502264934) (lf 1140957193) (lf 1140957193)) (lf 12148170915) (lf 120960373571738) (lf 3408241)) (node (node (lf 12550643867) (lf 6125012663782550487052) (lf 12550643867) (lf 12550643867)) (lf 35738356162593) (lf 843817) (lf 105564391079976)) (node (node (lf 12013854883) (lf 1071964470836232254) (lf 12013854883) (lf 12013854883)) (lf 13893214411) (lf 2007219) (lf 15704342628))) (node (node (node (lf 1368199) (lf 9150548933142830039098) (lf 1368199) (lf 1368199)) (lf 1062944631225090188) (lf 119311307415701) (lf 3457325)) (node (node (lf 14027071633) (lf 5682272789415183171592) (lf 14027071633) (lf 14027071633)) (lf 4228309031) (lf 15101321431) (lf 3408255)) (node (node (lf 990879889489084564) (lf 6272586620770541846548) (lf 990879889489084564) (lf 990879889489084564)) (lf 15235375299) (lf 131407411962059) (lf 116560312827956)) (node (lf 810742502000967812) (lf 130306155323589) (lf 991351) (lf 7084369471799921393704))) (node (node (node (lf 1663115) (lf 9150666030031676768320) (lf 1663115) (lf 1663115)) (lf 11745452199) (lf 122609976631495) (lf 3277119)) (node (node (lf 46732801187861) (lf 7305703361494888349704) (lf 46732801187861) (lf 46732801187861)) (lf 8120623145) (lf 123710025179345) (lf 819211)) (node (node (lf 14966595743) (lf 8191246163922941165590) (lf 14966595743) (lf 14966595743)) (lf 56630687883331) (lf 62129856929895) (lf 136351656640566)) (node (lf 26940786663433) (lf 6375989323) (lf 7449862207) (lf 8633913990591875072044)))) (node (node (node (node (lf 1204359) (lf 9150666019036560490540) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 132505178595533) (lf 3326223)) (node (node (lf 1433745) (lf 9150593984532266614870) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 123709622509781) (lf 3490145)) (node (node (lf 963870386419851398) (lf 6124985642184786214924) (lf 963870386419851398) (lf 963870386419851398)) (lf 4362575901) (lf 7449927751) (lf 98966515908636)) (node (node (lf 8265006124671624773776) (lf 8191246172719034187814) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 663621) (lf 132507192107217) (lf 14227914836))) (node (node (node (lf 10000375941) (lf 1080963973644058678) (lf 10000375941) (lf 10000375941)) (lf 11068316686594672508964) (lf 14430134419) (lf 3293473)) (node (node (lf 5435957257) (lf 1103463281961631756) (lf 5435957257) (lf 5435957257)) (lf 12282388627) (lf 1810637) (lf 3449251)) (node (node (lf 1286173) (lf 720652910354235404) (lf 1286173) (lf 1286173)) (lf 1581216) (lf 8120999977) (lf 11275124776)) (node (node (lf 1351717) (lf 972891874627551294) (lf 1351717) (lf 1351717)) (lf 13893198019) (lf 1859795) (lf 16107044966))) (node (node (node (lf 756683911430455428) (lf 1080966172667314234) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288719399) (lf 9003002017000365523092) (lf 3260721)) (node (node (lf 1543675923) (lf 7305586267904576503816) (lf 1543675923) (lf 1543675923)) (lf 100617327796375) (lf 123710025162911) (lf 10470121500)) (node (node (lf 1302559) (lf 7674737328758622568468) (lf 1302559) (lf 1302559)) (lf 6778626117) (lf 1071986469458690218) (lf 12080431156)) (node (lf 88859811084653856798556166) (lf 8707854109071898132676) (lf 16712130775) (lf 918826689671823400))) (node (node (node (lf 112711552835717) (lf 1117004865827815500) (lf 112711552835717) (lf 112711552835717)) (lf 35737416605737) (lf 135804116066455) (lf 3227975)) (node (node (lf 117110136348821) (lf 972852292208803848) (lf 117110136348821) (lf 117110136348821)) (lf 8120705065) (lf 123709890961569) (lf 1138790)) (node (node (lf 999887088878043286) (lf 972862187813453850) (lf 999887088878043286) (lf 999887088878043286)) (lf 963883583311200390) (lf 7449960551) (lf 136351925076026)) (node (lf 26940786647049) (lf 7449862223) (lf 210014103650366) (lf 864785693166534700))))))
set_option maxRecDepth 524288 in
private def p18030 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11122d9c6bf0b651a8635f86a28cd31af4334467d8d822992332c67d0cc918de33e86368d3f1a8434f46958d421a52346c6a10d1918d635086348d531ae4358468b8d721a2a352c6b90d491a6e36a86aa8cf719ec354466d8d3619b2335c6b50cd518f635a863c8c831b0c32045f18da217c2367c6cf0be11b3636685f095330c1c0b58267065d29de0278a76945f03840268a2e94ab015c52a45ed8bbe17b2217c075085d276602c89d893bf034c4ef408b80e2022a043c071010d0b462e982d083cf015c0f343c580ee0f120f6c05703d907a602b81e883d7015c0f5422f80ea08ba113c075044d08a603a8228845701d411549d580ea2752116c075045911762e8845c8233015408c411f80aa047a090c0550241019e0298066810b01c4042408380e2020a044c0710111047602a811c8237015408d44618ba2118222dc5d108b5117e2e8845e859f174c16742d38ba60b4a2f5c5cf0bd504f6039813c870701641c1438580b20e124f9c5d313e50dfe1a7837e952f00f44f749cf80ae273a54ac175144b01545124a938a2a00b2548c5690be92a3e02a81750231196e13080c1066e0a0a323c2d70c8d194632d8650951b00ec4f74a8b8056075a1c0c01f00520e02544c17709f2066a543c4f903390e1e02c838694bf07dc52f4675946a19d2542c4e5145710ec25b4a1b81ae10aa33cc69b0cf1191e135804f02d628ac3238a1a800b0b6c00246478c8e1af433a46898cf61a22541c07302f61892540c0d100bd27a601d89e880c7083c139805700c600640f44a7f82ea02ca031c20f01aa018a527c1ad03a90896527822494fb00f44ed4a71809e29c230dc03b13b5025e30d809694f702bc05483809463036420180b28c4b036430cc4050165185602580970096185430c86c10d7a18343128a3100b529e60368a4894af295c0c44a69868a29a2509ca13012d29de1328a1a94eb036453946878d861a1a539c07504e202ca538c2d703c528ce06a819a821f025c519810e94df015c13980b294db0b740024a6b881a164230fc61f012d29a62a783b494cf08cc1414a658c2a025a531c29f068129860ec81de94bf02f400247d586521f52515c307065d289e307865c944702ec0fb825f0009192e19b8288800b012c001869b0c96077400780051445000e02586130c52000a509ca1303c119de35a86768c07025c51381888027004c04b8a2b0c05194e34d865294bb01540be847102351a1633d86848c2f185c04b4a5b84ea169252cc09d0549088618382209423015c50846c980da0882338c6d7030b1b24338410d809602ec0b18185021a295e51a863a948b01c406582491489295613981e6942309cc508461d8c3a025a2fec5db09a217f20a8c151068519be01b80c700c1054606481508c17182c337406580760192529c4070165294601c80649487031c5214a4f812e28ac328464f8d82193a526c1ab0a4a078a525c6bd0c8d183e35e860e9493013404b8a330225291e36a866e850f194432d8286942f285c14346cb8d9617c2522c0410105284e5098646947f013c51f4a4380e200dc0414a418c32025a33fc6bd0cfd28fe0d581de947b087c4314a3b868a119c1bd4a39806202dc50a4661807227ba302c04d0cc1180602680bd0406025c30a86190c02181430686250007016c001810c8cb71b0c32d4a3780ee100405946618cc2025a51ac6bd0c49286606083391431018e02b806294671894509c6bd0c31198630d89f50219181e303866082a301c40a88a128c431b043104a1580b6025c50a860c8c5f1ad43174a3183de079c16a810c945f05a40864a2d86720a0a321c6c10c85017e029805e8c571b0c3154a2b8d86185a0c3c639030d28a6036825d067203040c28097144f285431c4a2581c60462313c6270d6a1922511c10d00b6288631086c10c19287e026810c943b181c32546ad8dae1b2435641d98c96025c303861c83a7074c00c81d8943706ac0ee4a198506285e04b8659142b1b0430a4a13807e020a508c1ad03cd0196029806493bb00f44ee4747892e1d1a507c40f0a0917b62e884a10bd906e60db81b90b8901ee266807a941b17442fa46c78ba61b1a305c60b0d8b1b142f84a0b8d3a13b2363c2b3059d1aee05884e48d3b1a74304c6090d8e17c234cc5dd0bf91a462e785ec8b671aec2d9468f8d7e1a42234c4690d1e1b5434c4a0986220c4c16082288cc71afc3314a078682281615182910165280e01380290a3101ee0c8807b02b110be13b8228884f109c050842e9403172c2488431088927fe00b802906d527f623d847701e50b362e982cc93f727ec4898393121527ee1d48397121127e605080af033527de02c83808d031a044fac6b50c4d27ce15a82cc8367029c055802c836306c40d985c48907120c02c840907010dfe02c840906fd27c62d285ad04ea104c05949ef819e0186029806087d3038c08241a3898a0fa20cec1a3013a06724f6c5710be917be2e785ee93d7101421649e980a60344108806293cf09d42c74489891216ec24145018a0217d227ac4f50be9279624189e38806278602c83470701277e201842c93bb014c069806293b7014c069806093b3100c1bf49d7899a17d24eac1b5044d195e2f886570d721b324e9c4c50be91b4e36a86d293a310dc21c802c864f0ac419383170611273e0da827703d9) (ReplayFast.packedGroup 6 0x25cc19686e706220cfc09b819a89db1b8c379848d0dda0cac34c84ed0db92b4e2f085ea94170594569499b85760c424c9c4c102b925f60d3897b84da077a4bcc1b313ed25a6050809f0b21255e1998205051124d60b480e102251c6e21e871986ae171238ac0e700320adc081471384ca078a388c5d313d91c36206855706ae0f12384c18d0e011c1e2f185c48e03131c28446e9886a13ec28184b315262c02372c32507991b861de83e68db31a3435343cd80f21b3434583cc8b1b0ae407d82d0828b01c403a82930287073412841418dd21b944ab81430dc224d436f897b126a0cb40a2821f0e020dc434884a5097605021b8c0a7014a01dc03a85b90e2d05060108015020a1b6403b8073096a13e40a0414592f61b6403a899305b625a20a1c957126a1b9438480a7014a01d4386870706e2050c262871b0d2e05142c689530e310dc638880790e2a1c440388025002a1a5c389837106c60cb44a349578e12255c382493f8b960ac449f495792ae25e24b9c97305b6266a4bdc0a5004607b24bcc4b90bd5258620d8a0a92b70a9c1a144b9814e028c03b80730b76139425c49578146026451584c112ab066c19f44a389462c0a0a1c4c50285051603b8071004a00542b4814492a70cb458f493f865a257249ec4cd07c924e614f85ac8e131b9437c82f70e111c5e2b185650ace163a384c5390a521c5c3848937853e0cf20a1c56d028505161b783e68283050449f8307028924d60388073126919ce261849f15e9051603880730ce624fa0a1c07700e210841f2414180ea24e40a08143028a256a0a0c93900e201d44908141127924d6263819502b11a5e03b8073097a24d2332c6650d2d24d621a84b68ce719cc16e895312c2051c49a40318062016a339c07100e625e44aa8147126d0c3610f830d0aa61aa4339493980e201d4039893912f6051c4ab495d8632182a49fc07100e624ee49d8b4b12ba051449f493b927625f24bfc9e90685252e4bf89870286252a515c07700e628aa36cc021014604622d9c5b30db118de31b86ca92b32c14222493b92b2051c49d4b4b8282050c4924b4984ee06d40f44b478416293a5a2c273035a082c0f447e18086021a3eec7e106be1f725a1c57f0c121b5c59e460b843e182a0ddc1bb037a17125a0c4f909c92cfe1e284bf16212cf62ec85fa9677035459cc17701652cde2088384966b09c412181af044d2cce21e847906a61712574c43b15d12b56263849f08662b52598c5110a392cbe06b80c912592cb602281089657027c0d040df81be038448c410f809a043a594c04900591b2612e82830ca21b22593c01900bd16662cc8288964b11b4591c40f07092c2e2048b0a8c670c9403c83cd0c660522126c24d1643032c0434b1f843e15e44d24b1d867e054c2fa4b1b85760c3a58cc41313cd1b4e36985f892cf0b644b3448f8862123c223469f8d3e1b7258bc5bd059d2c5626185f49627130c22d4b11887612ca085c0e50279041e0858017020d2c3e21a845a86170c5c1854b0d8ace17d2585c34f13ed2c26023836c86e715c41b4c36900360dca583c0cd010d2c1634a86ce9607177c3484b01897a10d422e4aff856a0c5257ec43508bd0c2e194830a95f70ad41674af98bc60b9a57bc6cd0d52155257ac43308b92bce15982d095e3174c2fa4aef832a0cfa576c4bf077a12c2575c4c115d304dc25946378d1e111a2f8c6370be12b9e0e68ab895cb10d425841938b6a17d20c6c193031a02ca571c0ff05a12b8614c834095bf0ad41874add835e08a256dc0ff05a52b66149833c95af101421280b295ab03fc22e46338d1618ca341c04f0d0619fc50e8a410016077a358c4bf096d067e06b819e8c3305dc06b86188d03013423386b10d02044a569c261066e0cba568c261066e187433c832e959f131c0ae4a8f81d62a3a566c4e1087612c2565c17901d604f2564c57107cd2b1e16c8a1e958b03c415a813c958710ec25d84d709612a4e0728173029a04f20e9c1d303aa0adc1674223846606a41114a61808e298228bc517152528362648a0c95830d4c1a885c4844b01b4133830704492afe06886bc957b100c4fb4abb882227da55cc2b305992ade0be8118956b15a42b14ab383de017a558c2d714ed29fe02a8a7e955f168c2fa419f89f6067a556c4c90be92aae183816b02512aa6082810b01ce0b32553c0d100c12a96231811a9547288c1b7460b8c160c22550c40f070d2a7e16d8a2e953b11ec1c34a9b880610a2545c02b06d906c60d881d494d3173c2fa4a6588ce044a0c3c67d030d298622b836e850f009c0eb422384ba0a1c1114a4d804e03b416781d687b303341ec8086947700ec02f4a3181ae066a511c34d06961712127c24f0be9284e02d8a21145d13b634f84ec8dab035c21446d180760182175c11b0bc60b92171c2e30b7a0baa2f4c5e90601185602b86148d87006c54546c1809e298235fc04f14251af601c8060844301b4110464b84c2192a35cc06f14d11ad60288a4c8d630fdc51d46ab80b228c2351c1631445016e025805a8a3b172428e412980d604a20eec04f03b9088e0368222825701ac095437b80a20dea0f1c04f03c5077e02781de83c3013c0f04113809a044a088c04d02210ece03783b285931734164444b8b96112a224c5cb0891111e2e58446876b01bc1da44458b96)) (q (ReplayFast.packedGroup 6 0x56427c869089c315cc2fa442f89ae2ba21e5caef00f508de188830f025e10bc5ed407d8996117203dc07b176601f415d82b50ede0bc43ae407d846e01ee5d9807d079601ec15d877280f701f403d87c287972ecc03e82b50ec101f629e807b0e9e01ec2e48bb3055a0ad4288807d0b861d942658662862701241b6823d8056075211dcbb50ec908e60e481cf005901f603d87bb00fa2ecc2e1807b103a04dc2608aeb096e133c1d886b3103501f611d8be117660aec2db85c300f601f418987c280fb01ec411807b1062144409b84c115d612dc26783b1047a20a41b1807d047108f60548833178608f2189c1c50b920c845c842c186c614645b9423d8af217743568552846f01ec3dd407d847a155411b807c847701ec3d140a98ada275a03ec23b0db101ee03e82c1113e0f2c09b84c115d210ec26784e109c612dc18880a905860464595807b17320c4a595c5df17460f14243801b09422562504c4cd1775227e15a8b7717720b3a354c1ed04250ede35483b685f32f4c17682f90e650ede288855280fb04dc260807d05822ba421d84e1096e0c441e282b50586006c1a480c917920422160c89f0b862eca03ec4c1026e0edc5158ae90876138c26786b101520ee418882c100fa28245958158876f04dc5bd83b6913f130409b8aeb096e227c44443b7826e1ac457583b7113e13925f5c0cf02b92fa6511836c97cf2b041c34be582ae056401f810897c702842724be1826e2dda5efc0af08510bde17b876897bb03bc08e443d887a17125e6c4930f35256608480c88bf30d744ac45dd8af217742fc4a0188160f12412c35d140117c62f888248d2706bc5e6468b8d161a4a064c15702b6032404349e5952a27925e2c7b309321e8a5c3cbb5170d227e0518bc49113102c27248858862256224ac88509321252442c8850936227a442c885092e222244fc491113d2f6e08d82e297b30ad407f82ce826704cc1884bd7892e1e92160c2c1058600b25eac07300e2056a5e9c76905de1cda5e8c1a102b12ed65e88331176a0bb43bb4bd1976a1e2a5e7c15702b603240d04bcd84e208a25e5c34907890d060c88340979310cc250845a978f10441c34bc5815a28225e1c21d06251b4e36285d90af613443694bc18a8614f44574bbf8232122a5dec4bd177715b453446638642071433145fd865617f25dcc14d067d2ede0658082976b0bec1788768955b17442b68aac8d430ea41d183971385198e36586630d420b245da851c961312f421a845b16020d245844bb586b603d422f4b3d8092011422f45518afe15443568b3c94d7173c15d85e10b89296e2bf88968d671544356857f0bb217e2357c229061d1a9e06480828d1b296c53545198a321a9a1e5c2bb1636178421782e4847b0d8c35786b30d421a345b9823d0795296e52d85ac92b3172c4ac4b918d9a1a945c84bb3826e0c423b9c2f10ee52ec6150828f01652ebe21085a48db30f2c36c851c975b01040454af78b7a17aa11cc3630b961b3c3658af70d1a1a841e5823916e51c661aa87188aa3144c2bf8550975701e41e54ba980f21b3c34683ca810b010404245198d2a112a1abc3570a312e9e25d85f4960b2c142254ba5886218da5d1c34f08120f122a4c5490a661f8a549ca930a0d2e8621e802c8bf7177419585fa973f131453448998b7e16e4240482181ae10b22f8c2f51041052e2f8814a912722642bd8892973b17ac2f785df094d22562bc857f11292e6e21f85c4973329cc19e46db86522182354c6a90db617ea5cbc57b16792e5624887a497271e0c1ba878697230d845984b8f85ee1d425c6c2f105fa1cca5c5c29906792e260da8277045d12563d184950f352e1e3b2875505ea1d4257bc51115ed293629c8824844b05ac112495781c62932002c1fb000916661308956861b0c6418640c5818a1662516c0c114591a060b8868094bf097c52f4b8581a61af2379c39b0de52d2e1cd8b4a970705b409546e1897e1b82374c4c30dd12d060bb8b40958f05bc563422184ce0882325c0c10c951ae61fa86b88d6b09a435a44b98bbe12e25c0c17502352dfe13d81ec8d330cac34c4ae989822ba20cfc177033d275613b89d496fb01241b646fd8a421bf25bdc5c306212de62e182e896ef0ad41884a11841628425bac2330cb507c60d381f103b91c4e0d5871296e70d8c5984b71898611725b7c79706c61e824fdc53b0a62150c456497393f60e6c4b9487f912e0d8c43f4b6d834e09ac0ee4b6b835e07525b4c43509652d9e0bd810a885f06d42174b6584d60b5c35f4b63819e019a5b0c5690a2a0eec2ae42a5854a15bc15540d581aa06640d082a505562d7e2638af48b1306b40f645878b0e02c42c44b5d8086020a5adc03d00c125ee292897a8d3b132422f44f18d3a13c25acc4fd0be92d5e0b180c1021d2d561d383ad13852d4e25684ab099210cc22f46f387261bca351c2dd0d452d4610f8326969f15ec1958b3c969b0e5c1d1890296970e9c1d789c4960706ac3604a3f84ca28fa57ac56f0be925ce1d683af13951bce1c689048ddb174c4eb46e78d0e1912371c26b14d913b63108a1e815313b42f580a900b2014c1c983ad121911162ef85ea815710c422240a9815602a42ef84e489db13b42f746dd83c6189c08944ed815602a456986e309da17ac2de85df09ca02a404d805700aa) (ReplayFast.packedGroup 6 0x1ddc305c3190562182a23cc56f052e2ee223bc6db10e106e623b8479037107ae0f5858904352ff623f85c48263130409847db866a1f6a43fc87f11590a6e14b829b00cd2f561a4836e91d3080410488e88ecf1d9c3b443cd86be0f32078c0f1027913ce2f7856709e6159c22280c7094d13ce2798a6896e70e7c4e54655853e086a092c0ff09962f52084c1250a7a1be200ec697003a01c40128021002a008c082810909822dca25ac0a7014601dc03984b48aa715c44eb414595fe05140a0423f847e087c2a98654824b04943824b5587362d52093cb590b59049625c85ea802704940938012921f148c4874b17962e17aa28dc91d0a36249a25cc07700e616ec25c8717897612da03ac0a7014a01dc03a871695ff01d40398afe97ef00a422086b117a72fdc2584bb9839a094a5b3c4e902ce062217dc78505f61d7253fc41114fd0bf617e873c95170ca43bf449d893a1e72519c7bb0a761f12513c765038a1eea4cac4c917a5258e0b98a328fdb1ac45b384b0847f0c6411f47e980322a2a3f2c03f01150af615e802c82db05a40b0816d12c51f8e02587e284d309a4132825d13291f8e026805111bd1c860b4816111b111a61ec81ff144d031e2e88bb8806f00dc063404180822c1a055c0ab086211a22a3c0e501d212ca22fc4cb08bd1516391872f05ea1c8229fc231060a089a29cc279045d14d620183848a53151c29a85290fca14bc3f145298a5214e43f445358a6a14fc2a288aa8a8f151c3f3853b0fd9151e2a3854111650f660198bfc849f093c1ec4c078ba22c52602c0270205300e012836c980306ec1134bff869a0db2513ca2705052ff60ff805a97f717d41eb8aaf01b210aa5fcc09d015e10aa5e5c40117952fde0bd813c8d9306a411986c894af058c52b8a1e932f0b6c4cb4bf581a6019a5f9c75b09a21d625f8c1b504ee079a5e7cbcf02ea055a564c0eb15912fbe01c81088d830acc02282ce801b003400886c097db15bc1294be5877a1ac25ccc0e302392b7e5cc8ade97c301240eb4af795ee0b325efc2b50b892f6e07f86c697b306fc55c4bd78b8616f42424bd38ad229a25e8c5bd05992f361e184b09793273c10a4bc3809228025ddc173027908ae03a8277016506f61158227037a1572532c17114c920c606984f710612da625e8b68932f0b644cb4bb9897a17d2225c0f708952e062b782990b4d031613180c494bf0b6c52f45dd81021772370c5690dc12c4625d8b10826b130409a4b0f897a2c3a568c0e317010f8e0b28ad087c30f8c2f983e096db0b5c5b64bb584c21874303859893ff011c4ff8104973707341664b9785720b3a06bc0d714a52e460e689f289df060c2774a8580e601c45424b7b80e201dc1f349ab80e601dc25b4835969620d448348679142121215ec2bd10cd031e0638086930f27bc0ae479b8f3626ac19c8986959b130456648278b8216e417345db8982209a2ebc5d70bb52cb60ca8ace8ecf0ca43b34acd8b6612dc566817b01651a6e14f869b0322298a451c15d02b2039459648279456209c016443d8bc610f239bc95d11450bde17b873696ef05345bb4b7382ba056407c8b728617087c185423f843e08fa588c4d716212dce039802c965725a42d54a858132028c5e84a0180ee2802240c40509c904d609a84808e0f10ec38344b5950a12d2575c271044d0c36289857f06192ba604e8bde959305e408d4a59815a296255bc1af045929360bc80eb023128061a4802c930702c4113495988be23ae2e182ce9113222425b48a1881e27da096c12d02ae05d40794735860e1cd2175c2eb05c520d61c6890a90572af455d85aa904f13042218135104e280425b4827898216cc25983c5026a06ca098c13109651a6e2d688350b4d19c633888268aa71a6c2a947d7868e20ca3eac82b0faa1f5a44fc49d17ad21b6436832910a9219e2f18b9a8b0b158c2c28226906f03e40164833856e0ae401642bd857a20ca248c05709210f6602183d8906b101c2144833857e00b2418c405085120b60a78a8490570cac19687d8905309ec0f4482790a20cb441b4823885216a240ec8670afe219221fc5e3087e0afc2e2479b86660cd44c1477389322f3236cc78b0eee0bcc3a046b385ea0bfc399467186560ca441a4309862e0c222ffc131096d0c2619483090ce217fa331c6630d5b082410281fd11d5198e17c87308bf7131c53445f181ce03a42e245dd899a2b222d9c4c1096108960d5822489bf0ca45cb449180aa0b8a240c44309650f2e26f811709150b0e24b849b0f350aee3d184910f5902a61e580a884771ddc1778740846f121c55b8480815314f416180a9176616f415d85b28267131c2fa40a984760aec09980a900f6127c11b45db8bb61764450423b815201ec25282c3047516ce348823a8aab16f43484511868e0e0a217c2190da20852161cbd901530f2c5d980a917660aec15a82c3085e0bec29c85f0885f2ecc15a82c30bce155452643d384720b32161cbb3058602a62db80a90b650b0e5d983d300f610bc288807b032a131c15a82c30bb9144615d82b5055a14442aac2bb176914462e48827105620c4419882d104614442bc84310bb615522eec13717c90f4e1e985b3856a0b0c2e1807b098e04dc57584b709b20f1400d89588aab16cc2fd43d380f6131c53485bd0b8604dc57584b707a6))) (q (q (ReplayFast.packedGroup 6 0x2b453e806105ae0cd4323851b003200bc19789210a7e071a0dbc003034a233413781b704fa0852137c09d0da107061bc8924836f06dc0d2c6510b1503860dd822e802717cc2d64003834a057c15386210026248c10788cd0cf6012c0e0892512621844307863d01c2246c05d83350312000c27d84e7122e24b40bc891900d6098c2d0893304de0ffc5204263815e027421640e182ea03140704013802602f606080bd04bb246c03188cc8027004c199892480270a9c310815f04ba197432f860f0c7a070446680631236062413180131251098e2738063123609f40af80af013a249419d8379126213a4131892d0b2610b21bcc17d02f6245c06f8ac684c701441fd86ef1769004e00980af015a30640f6425d802627bc131891d139e248412e8a6684c706b45bf826312650dde2ca8930854f06940af860d0c7219640e088cd00c6083c48d8923067203040c484e713de0694107892300c6246c15383018c962492153c0af013a164c2cd8c2684c7098c49a41c1834a27bc0e089230416247401982a68383004c05680bd07b2162448e4013802623341d38927075a0e6c0e0892c854f016c05f83a7073624b40e1c9270383278c49440e182ea05cc60889168027069416a89ef00c6083c00989170676018c48d89230672057c0708463022218a433683010a661e1a070c0631236248c19c80af01c224640bd833b12621e0c0aac467070a24a2070c06312360ce406080e1145e295c31484e70cda0c042f485e7095624ba009c1a5041a2bcc16a80631236083c4918339018224744f7815f015e22fc0bc833b05be0b8408b89251232055437587550f061c8c5f386ef0f0e0984494837906ee28641f181c10386004a0d2c1a5036f277c46641a5947606dc0ba891b0176012c0be893102f2246449289ef02be0274056805b0c1a1844309860f0c9e18f43038a7f03ce2fc40d281ad124224745ba82670442248c1ff83f104620a9c49985a1125929fe0db8175123605f4498892513de057c08b873b066a13440c44a3b815a00cc48e8a13835a07a20dbc9df122e000c0db45f7875e24ba0dbc735123624940b9891913de06dc0da85f7124127be41481ef13bf027403348298412233239ac0ad03d119ee0be8177122e000c48d45f7862a1cd22ccc60d0c422b1a297c2d91249000e4668209124a0b642978933119a02ec0af8003123a00cc509805b123218340bd8621126204442318467166e24a2001c52f000624ca234c5f7123a11a411989cf1241162e1cd89288a5f233405d858b123205ec0c0cc0b1249000e2fb82d5119a02ec0c081ad124a057c4148b4503de248c19d8003066e1e1c303866d060214bc2cc458b924a09bc33d892907fa162a33dc92504de162c1f9867b125924d62cb82888cf72334328c3a713c6249a2fbc181124a2844491833b066e0b643b4458b81c201ac0af82d90c0909be13789248a970e9c493405f80be233201dc10904b61aac494803b04030e6c466403b81a2083c02f803d0076146c48e820f04021cf227dc0bf16cd0a161ca8928850727841d08926835309ec208858a818b0b6448b4063952e249c617806303de033c1008a3b1239018e2a580c500c6248a062c0cf0212152c062828312662a5c4928597050a2d8c19981a8850b249c2018c2a8353152c106891d124a09840ba8109019e014c059822b03ca2484547823303522464142865104410a0e13d8a7e818b152c4928109019e245c141893102ee2a24207892f14de248c06282d9066617a2062c54b00a6033c0bb8109016609ec4998a6f12462494334865d0cce18840bb816f05b20ccc0628111125a118c27d84e48507249448b82830b2b17dc49942838a961654314866d05062c9c41442838a962494107892305b20ccc14185e9125d16562a589250212033c029827b082202cc0b9891905b224d22a5c54b0b2a24a44f7801b1575165654b8c128a972a5c493854b074624ba2a5c9330b2a249c48f852116c607bc0678a8d123a146c4be838d073e1934494892d0cf6100c281854b0852179c5a94595924e164c2ca892d074624bc28189df185d30d64998abb1867006c0304c31982e24b2617c38d125130b61cf892698570e7c496457d874e27dc1a38926850705bc13083331856233405e80050406247c00186790c0e0cbc1418289060a08c42c989d5124201b430083eb0afa24cc13d858e9857033c54480611262006c2fb8abb126524d649a846313de30a600d8bc68dbb0c1c095400f82de013416e800b14822924525800f03c5002e004800b0db9309e216892c984b05944924c238232245a610c91b182e2cba60fc005123d307632489f505b60442594c05301a202ca53ac395073224b427b892e84cf01b41338a4084cb097c132892314ea2482511ca2316512a2654b892709f22c9449480cf151230741c4892c983b20c44f58a0916a505860af816302c2245c48c847101d6046a5b6cb6d1249306e1c48b5b124d2c9e59380a1183300ac4fb4c17872a0e244668a97124d30561ca88cc98270e344934c11945e2462581c06d16052f2e0af816702c624c448b840509ee11c427243cf879e2f2a607c3cf124d297e52f891694db29b448b4c0d88f6302e2fb8930978b2f144838395138d2f161c4838f122512765e2849b0939302616686c71773011408246db8efe) (ReplayFast.packedGroup 6 0x9cc490892512460b640f840f38022048c01380f2844304544948011004e0ff4499827b01e707b415f844301e507d6008891702d201ac01d80dd0c0904a608a89290022245c035816901ba00ec5248465125e119c498804d0c3a19e430b862b07c60cbc094891b066204fc54341f1822a24a4008891700d605a406e803b1492119449784671262013430e86790c2e18ac5558307153204fc1f18331150e246a08ac115018a24920eec01105b6245a0d5c011122e008400180d9124a29bc16e891e82d70b6c48f41158702103c4988011122e0fac0b88403125a02fc06e803b081224ac037860481d7189c38940c580220312028c6310cf2194c3168a4b03560b7411081dd04fe2a62008c051002224cc13a892304f6247c0fa892504f224845588051002224cc0758919124a09e4490830702d6037404bc0970c89004608a864500a200444918273123e2494138892103e224a416b86b4822b03ac48c80510022248c492827112420c1c0b580dd012f18ac0954011802207c4494401181ba03ac48c80510022247c492827712420c1c0b580bd00d600ec08a88cd00960ff404b862f02550456075891900a2004448f892504ee248418380ed062a027c00b8ab3124a018c48d8337017a09f4364891d041a0cec3ec401180a2027c00b801100bf07bc0fb805e802302f408a893107fe0042112c61b125900460b5804f01d62464035803b148219fc30e8a1d000607c4494852512f61afc00882d506f6118c08f41f180a202c41c04115805207c41f983fd125a045449441f1817a24940b580eb123201ac02880b100522a74494852516c905ae075891902d6249208ac47b13b103be1c9892c80a3014449240d7873224ba028c051123e013c075891900d603b401d80dd004e05ac08a81fb050618bc06b83eb0822104c206861f125224c4495868917060d1418381f10769035e010801f000602cc141862f022a07ec075891902d6014448f80ef01da0374014802704de0a24495822501ae1b744904289805204541998289125207ec075891900d600ec0b58051123e013c07680ef0042007c00180b304de187c34483450b2215341da4333822a07ec075891900d600ec0b58051123e013c01480ed01de008400f8003016609bc30f8689050618bc06e8027117e24c4199892b17060c1c49080d70ab215342e283b5068a24a423f8bc68667246411283c5097e12ca112c04f0a9a156c112892084df22fc199893107f60fdc494892b178e09bc5fe4333800622fc144892907de24b419983f512550cce2c78423084a1c342e2847d09c90a2623d8bc6850704540fd80eb123205ac028891f009e01ac01d8029012e0a0c498828907de0fb4494892b08f60dfa144c029022a03ac48c816b00d600ec028891f009e07ec04b8021003e000c1f580b3050624c432f892d165e1894069891b1246233419b81f70512164c2c7428387f62aec49441fb803e008400180b5017e02cc203892c822b007c01080031266045405a80bf072e02ca0f8c54d01ae248208ac93301d624640b58051123e013c035803b022a18745208a1d0cfe07c42318c0d125214941bd801114e107c66058051123e013c075891900d600ec0b581150c3a28740148aa11252149416b8b6503e207e40fd891d124607a64f488cc822b03b407583ff07fa0fe44988929125627f41bf40d7862208ba028c925003e00840018051016a02fc059892d080e10141bb4051804e07a4141892900a203ac48c8333124a05ac07680ef117e0b842e282d500d600ec27d893301ae24b41f7861d0cf2045419a851b982e246a08ac16b0076009c54c832f12420c142ac853881af03ac48c833305aa24941418929004e07a427d8933022a007c010800301ae101c48d80b3066a036419d8b9289f707bc028816b00d600ec00f8021004e000c1fe861d0cf2181c1c9892d072e02cc59780d91236248c5168335141608c454c8305044e24821cbc92d080a302a141c333124a04540148bc7070e24cc2078c0a80770a0c12d802703d200ec491837984c2249201dc00300750cce01381ec8077083c466803b054f0eb44964283923e09ae135892484cb09b44998003080e0992137c40d0aae2cfa0f9c16f0c1e013405f826712421834004867d04d6098448f892303e609761d688cc83e7083c5a441c780662d1448e41c1875624ba0dbc411000609d40848b28834b0e44494417984ea294a0aac40501a605e449784f7085a057c49480631236014c001810901660554499851f034a248c5378291051e247c49281fd0fb506960aa840501a605e449784f7085a20c42b6827d0b4d0556029840501a6000c08480b302f224bc27b8063123605840af892904f609e448f892109ca05542918a3f08c611c460e891682f3057c1cb892882bf228400d89db068e249c4968b25073a24ba009c0130a1905560f981f9123a27a449140c3943a1c4a001c003119a055449480af013a018400d89f68007000c4968155125202bc141400f801e249205fc0bf018609720aac003125a3054001892d013a306a001c003123e07f40aa81b7124606944668003123e27a45b6891c82ab000c48f815f015e19244fa8179122e070416d89310222118c0aa41798006247c492826b02f224640d288cd036e248c4f4891d034e192433b86450c82018c48d815f013a)) (q (ReplayFast.packedGroup 6 0x1b411982230e16285c2c08800821f165c12d8063123614840d381df1496197418040c38212014c046892d01a6000c0798403016609f413d80c30429023e047813c81e724a4046892d14fa304a061c225011b07bc031891b0672023448b81630252166c05e80631236030c0c4863f0c0e0c02061c063123613a4079408d80c6246c19c808d184a249413080c3025103ce0af893081df24cc075c1550301037e031891b02ce03760aa8930818b002c001811a8187246c05f84150016000c08d847508f624c428583f10dea1bc4301408d80c6246c00584e909d6023204bcb250381023e1828a0a811b24bc52e893080bf245c0b78a6c80a30e641d281c280772c2c2ae402394be2332010c42b098a10b200fc6ab054d004606c8178801f23340478093012a004400f8003001e09d4312401f8016008c00a802500ee24ac1fa89791251004602b8c1e801f246c4668923001e0fac0018011123e2494010801f15ae163a00fc2d512360cdc466800f01260fac00188bf09ca007c23185e30876037c48c81110c4618a431586790c0e04ac54c83051242300411882030cb500864928337119a023c04a8468803f0fac00188bf09ca12bc49583f5125211b40dc81ed125e2c04569849c8023023c04980950009003e13d891f0d462492005c1151252014448c800b07f60fd406289308017014448c8011122e00ec06e801f0042000c005893100be003c046893301de104c0598097125a2cbc541891b16ae248a04bc00f001624c4046893301de025c02f8011122e00ec06e80eb1236058c087408d801624c40078051123204544948017003e02344918a83125a030c0f7839515022332075c115182e24a2061c00f001624c400f8051123202344918a83125a045449480f3123e149404b805f0022245c01d800d02c6146a046c115125203cc48f8525001624c4007809700be004448b803b003e00840fc800d02c6076448d400f80be03cc48f81151252004448b803b011a03ac0078932811b02c402f80f3123e04544948011122e037404680bf017a24b449181ab04ea09c40898933124218a429280c281d7017c079891f0022245c01d80dd04f22494490816f05ba29e2007c525001d017e079891f001624c408a892900be02fc05e8097125a248c05881ab04ea09c449989210a4a1c4c373816880bf04544948011122e11944978463001624c400f802100be058c48d80eb03b3186461840eb81622d0202fc011122e03cc48f82db0022245c01d80dd00be03ac49980ef0c0903ae02f80f3123e002c4988051123204544948011122e013401d801f0a4a03ac52086bf149607e40f18923034e2a0c48e892d072a07a2075c00b12620144075891880bf002c4988051123203ac0ec8923013e03cc48f8011122e013401d80171482292c0ee893304f2248402f8a7683bb0454494803b0a4a07e40f041d981e6247c08a89290022245c026803b04ea09c449989210a4a01b40ec871281e7002c49880f304ee248413d893300da00ec1398923017a004448b804d124a05bc30f868902d3014448c8115125212bc35c892a81e703cc08a8129872624a2079c00b1262025c0288919022a24a40088917009a00ec06e8029003e00840138003125a1864202891b0166058c06988cd095e24ac03783450c2e1854343803500660ecc493891d078e2df2075c06f018b12bc4954097803e008400180b5017e02cc202892c8017002c48f81151252007c0108003124a031404b80b5017e02f4496892302f209cc499851f0441025e4928115125203740088917018a299451a800b123e05c4233804d00762924133892104ee03bc2ca400b83ba025c4918115125203cc499852501d6004448b817108ce00ec06e822100162922075c1151252004448b80dd04e2248449282dd01d62992079c097124609d407980ef80a22464013806d00de2484077892a81e7025c491827503f6004448b8171022a24a4233803b01ba043a04bc011122e05c408a892908ce00ec06e80bd012e2334031891b025224cc087802700da01bc490892b01e6156c29c4129817a004448b8171022a24a4233803b0a4a07e400640f3822a24a4008891701ba0c1449282dd14ca19d45054097817a025a077c55b027608ba04bc011122e00ec0b88004801b1a0c006837a80a3249404b892301e6247c008891705ba014204bc097126603cc48f8011122e05a401d8021000609d40fd80ef1652001446640ef812e24cc08a8929080e03ba028c051017a025c49980f3123e004448b816900d60454494804d0076009c0fa861703e204a43438921060a08bc2a6855b12560d141da41f5822a24a40088917003e008400183eb07de02cc49680d3165e2334351891a80a3025c49980f3123e004448b81690076037413c892512420c1c028812a812f03cc48f8011122e025c49180bd03e9025e1378115125203cc48f8011122e05a406e82711242249418382dd012e1ad2137c115125203cc48f85250022245c13782db044109be008891701e6247c0fac2db022a24a41fe81f4844304544948011122e037400f8021000602d405f80b3125a101420089310d0224aa079c1151252004448b80dd003e0084013800301e602d405f80bd125a248c1398a6f02f218940f68401126624c416a892b0a3e1a02079c1230442004448b80f304ee) (q (ReplayFast.packedGroup 6 0x57c34c41b78cca0b220dacb1109ae2a4a0d6c5bd0b6e170c07041ab97a612da0b0c0eb02c1069e1dc8bf6811f131404741a585322fb20c0c4bd15c905e621d8acc82ef159c2c24017802e255a0b7c5e3079505ae16182ba82d314f42a44167898a14320b2c5bb16f100be0178bc507320e441c58904805f00bc0b283a5073a24220b2c9c30756240a017c02f138905862a9807a82bf1a7c2774157853a0d02019c177006505562e58636821b0434589414b886217e2017c02f139504f64e7830e826304c445c857f117504c62bc857b116d012e034804b147104ae271813082530c9403c8657048104561de87ed08860414023803f0dc1044e2b1855d04f2163a088c773172a1e72087c4c908b5043628289e50a0d042624380e3046d03ce2aa82cc81df12942f740eb8ad2275a06fc2f30ea9037606e87c9062e1f1a06ec31d06321f3206dc0590fad035e2e58b04818b031406b87de804f0064013810481af0d743ee40c586c21f72061c72b0f3e03dc3af40bf80862a8a05ec159007e055a052c0e91741026e2b58a68812f159c2b582a8812b07f4474409393f628cc29e85331155024626d8130811f16d44f6408d8056089c116827916c101ae013801703a9018e2b689d280bf0d9c34e405b8d822ae2028c57104b1013e1598ab90d8e0cf41728045168d00d603b840b167100ce4fc84e4805f2f141d0890a804723040a5401f8ade15c421540118ace2ffc2ae400f864a2ea2006c3bd1569002e0e8810105a100262bb8513047d001e3b3832b065a1de2001c5870b1e10342b14001801a245c29780010006248a000c925000e0364496800b123e00240068917002223340008095012202d40e3805b0c1a07cc276400b84d60002004c0111051000e1bc8001800e0004001800b165d000e0008011001e001c06d8003125600240114003801a245c00883f907ee000a007c001000e0364496800b801224a400888cd07e2025a004c00d122e001c00883ef07fa0fec4968b2f000724cc00789308003001c0508011119a000449180d900a224b2000c0030022233400081ff03ee017c48e81ad123d000600380b5002223340068917124a05bc00086e3123d00060068917124a05bc00888cd0096001c05a80010cfa18340048927003e00bc019891d035a001c04d80990022233400580dc803f003448b892502de0044466804b000e02d40008a14801300444668035009d00060018925001a245c03680010012248400f891d035e017c2cc804e80bf001c04f8011119a07bc0fb81e7123d013e00380b50022016c466401f924a00444668009001a245c0b78007016a0b640314003924a013c48f805f0006249c005806d124206d4037892b000e026c5e1891d00120b54006891702de02d400888cd003e248c031ca1f14420f62001c00700222334001892301b20e84496400380be01ac48c800905aa003448b816f000e0044466800b0006018c597891b066e287c0868629027e19e4047406380220e84466405f801a245c0b78011119a0b5400f8601124501461d08927072a2784494404f801a076c171400d800e003406c892d018a004446683ab125e11d4142400d818a00344948475125e004446683ab00a224b2006c011119a248c027891f018a118c006893108e2035a006c25f002223340fb800707f600340b38c20801b001c05a800c809f030c001800b02320b7c06285e3000e028445f8ac113ed008e5858928800f018c046891f04be02f400888cd03ee001c02f8924800f001c4948011119a002c001811b08ea17da003c00b0006001c0498022800f002c001800705aa308c003808d02d5001e046891f009e24b42918011119a018c0fb825f03c2190c306864d0d0a029405e8399125e002c001805b000e2f2c1bd891b08c6046c48b8171126210145a040a58016000c011c023154a02fc1fa83fb1256029449840bf80c6023448f825f002223340fb80bd001b148c00640a5809e24b42028011119a0e3c53a8c0f0851008e031808d123e0044011408d80222334052892d050a0294496808d016202fa04bc097126102960468277124209ec4998063017a004446682070b2e029448e82230a9a153c49583cf0a9502960d68011119a0234052805700160e9c493804901bb00b41a3858a811b0234061c0c312510236046892d00ae000c20180b3004a2af2061c01104010236008825c80c7007c4914021885600844f6404f8022305200fc011119a007c2c580110afa233200fc1090022233400180b10736007c4944011809e24a4008808d00c624b2046c129009f013c499808d01a624b420880bf93ee0d1c616408d986a013e02780eb1259018e4ee8c12809f04a40af8180802304240298003011a248c02780bf125a0044077404f811a248c107891f00a6013c132826d125a24cc0db8128809f0424001808d1246014c0278933002206dc094892c809f0424001808d1246030c59483eb041e247c0278211123a07bc031891b0a4225f452580dd1482059c498840502c2103c49681a5125d037637e891e81870234491820f123e07bc031891b04b609d41388933124a2484290816516060fcc1ff80dd12590236046892d01a61b4406189330b2e0424029808d125a034c00180f3080602cc12d80bd04fa07bc031891b123a043c48f822b06762484128833901be) (ReplayFast.packedGroup 6 0x24542a7891083132e740cb85ef0bd616f416682cf039e1b44082802906de0e0c282841a80630c0c334866b0c7618440188189073625020c4c0bb031102e629f863b03e20c0c33386210a36149405c81888a7f19a41814533808e0124169452f875a0e9c4a74525919e234c54f88d08a4714c429d888b1076204c49f885c8a3723644718a9f11c1145e2b98bb707c1144e368806102020b4a282c503067d13ee22b847b86ca11ea277c7b309261eb2264c4c90872043c22e836501f6017e02f826a89db294403282d289d702c405089f912b513a65088a55059a1c5416944e38b820d6226dca3d1031126e29887b4892f214c10f880a8923087c406447f83b620841a143e9859a0b3c02283e888fb011c530802902090a4e14982d2811f17ac2de808f0851111e562844688f7017c1674471892e1e3a236c4970e4911a625682368897019c3378a5117d5088656d80ff0442015a1fcc8af169e22a218fc14d096509e613981ec8447174c099412d815a09e2076c11d023e03b4096405f8b86017a0b4c1690445097e265825e838f04940e341a7897e069a036c5c700d9045625f8114860b12fc3f64293808e2aa2145cb99172e04720a1c1e702022e44149814317120fe212bc2570ffa0c644234257863a0c5c3f8407d81fe0c1403e422f8e460c943a241ad835a200c18c884c835b0c7418b87f681030c7418f871c80ff15c40e681e717360adc0288aa900fe09640d6825680a3020402881ad851608ba0a1cb9b039a084c33780610286027c0d643d995862e8c22543c587a60f14057810b07b1119e1b0835f0f191196203897287f307341fc81428017174c0058be888c70494221836500ad0f761ee8ace80bf0adc1cb805f057510e62e1843908c310dc135445f8526086a144c289061d112e26b8134849309245904139827212da1fec1eb04310ef61de831d062e1fd20c5c33d067e062c14143ed87fa0fb2223c10b059d110e21e81cf0392099209ac12b087604d45df443f8b860ae411b443d859a0b4c07e82ba84cb0aec13282ce88630ad44f98add061d10a616682cf00d62ee20fcc2b703f1094e23c81cd052e2f22042c08504a5108e1ae80d688372d543798903073e2422178c73305e21cc21e5c2bb072e0b3a078c433097a12c425b83cb09c603c2206c7ff10de087c424440b88160c5c18e87f88817201418c884e8813041c00041b7864606da1ffc4bb03550bd617a878487fb0c5c18e87f287f319bc10d43f7927e217a1fac27504310fce2f8810487e30284041425589361e82042c08504a90fbe394879300f21d221dac79505821ef20ecc3b50ada108434681d887db1ffc18c8848877b200418c884a86370acc6048a03087d037606e83bd06360c943f743eb8056006c0ea43e595920b8a1f1c27b085d0f7e29e85330f690f665b4840b07a504ae21d812a837b06f42b043d3886a12f40d580e5096d0f3e04e8be285fb0bf43ae43cb8ba210d42e2439782020e5a05fc3df017e0f921dec31f01b90ed62b68bae8767099436343a5951a298a1cec53d0a861ee21cbc0fb005906de21880f7036e111a0cbc19707170a741a14381856a0b340e7837b86222bec072810486f3106c37241b98ada06e2086c433098604320e1c49f03850436339849f0219078e26b81e282cf10840b343778ada1bb21b3c21f076d0d162628710837711541674183837608b2011c18300f2008a19bc04904f90cd605080af03310cce1368564865f2c240c0432b842e2a9c10a4315813a1f82183ca4d179d0c1607f88ea85bf2a5c3378ace831b0b7c0c680b3019a2b3a0fcc02705a10226065808880a7014c0fc41fb80a607ea0e3c053038d0c060298bb0806b014c01a40a580a6029216fc0530e110b760298a3685ab014c51142c980a62f0a161c05315bd0afe02985da82f3014c0bc42bd80a6280215dc05310650a9e0298a068473014c11c428980a629ca142c05316750636029818c8507014c502427f80a627c2059c053016500b6029802c84fb014c4e8427980a602bc5fc870884ef15c453442718b9e018a040c5710102095a137c05303f22f34016426d80a6145a135c05307a5099e1b2810e84cb014c07e883681c7038c08d42618ad21314578425f81fe2b8c2e1845c84bb15b4578415382a62b82120c5c316e108ce07f845e846315fc1db420d897a2bf202cc0ff04190146040805080af03fc475845e80ab172c5d240538922016402b8055046208cc029839b047f265c4b6405380ae015402988ed05b62372119c05900ae015402982d905ae236c1cd896484631c3c29586fa845715bc5784225932e25b416b89648447088c29b85411159088e3f3852b0fd5088602481d2841f15742b18279180107fe19181fe841b132c2304207978222c429d88ba8407033c1a14201871a2dca0ffc44b01ee06da037c20d00c901b62e485cb112101a6036806900de25120fdc43d057907e62218441005907de1f783f307da27220fac4250b5107ce2558b0883e31c84470816311ad07a627b842683cf073416941e3887612120f0c817103e149c40d41df8a2a0f0c2b241dd82ea0cfc52c41db81b210b20ecc4c5084216b41f280cb016d071e2e18437087208e457140b787ca2d741ef4015802a300a018c0b70061070e2198b1283831e8c39780f70ec906e621085ac82bf))))) (q (q (q (ReplayFast.packedGroup 6 0x13b414e82028007023c49b808f00ca00c40d481430a66000c2c68ab9059a27cc169821b028a0adc06d82bb15d6115c146829d06ca05944b94003811e00c40a181c902da000c19e416d8a6601dc1a483ca8007023c0e481430a6605b401885d3000605141e5802903660ad42f282d48367023c01880650286000c0a281c90a660f2c28a802908722cd42b185f3035505965fc83328007023c146820b0392050c299806500621b1c0d980fb08ae144459a80030ad20054136856508ca163a0a1c08f02862ae4166821b042e0adc14681ec82870cf404781c9039e0194018829d028601dc1bf83cb07820eec215841a8287023c10581c9039e06a40b680650062174c0b2814508720f2c28a835902860eac57541658d8e06cc59a816515a20cfa0b2c2b305d205942dc807502860d641e541b387ca266a0d4c1cd08bd05b6047806500622bdc07785eb132a02540e781c9084e16ec2dc8371079607bc1ac838502d327e419f415182da1ec420c879082870dfc1c3408f80ca00c42e9808f05a6050c586845503d1050e0478af70a51043e1bf8b37070a260c2b2408f80620194047809b8ace031a047c031011e14a404ac5eb0bde16f422b82ce811f14a4032803101de17ac2f78995084e16f42dc82cf0202115404d8b6b07d6023c20d40658062050c03284c3021e2ae416682d302820adc0808af1079605441b28573126e043c55c82d30062054422b80f3035202520a8c10f02d2054410b41698062019408782cd0b862c4c252816882a300c4032810f09862bc416981011572050c0a881a9067a0a7c12141a989d20cf20a8c03100ca043c16685c30a0a2c4a087c10f126e050c087803102a22ab4189415180ca00c40a88b130b761a440b4415180ca043c0a185d307d60e0c20d85210605043e0a18151028200c4032810f0366130c0dd84c903510546018810f0d8e114407d814300ca074c0e4815105922c6c1ff41d38062050c032810f037706cc26183130a222bc41eb89728367130c22b86c7028213ec0d4410f8062043c587414195fe05020a8c229045a027c05680b10585043e0188065098625640a1810f02a2130c20d837f07c206a20a8c50500c9043e522815080cb050c01885d303662ae416689f305a60adc0a081010796043c556806508ae0d1c22c8973155e0982032c1b3059a00c40878aad02862ae44f981410b86174c0dd80f308b601942f9883503a62cdc2d241d395d2100c2a682a6821f00c40d982cd056e0b4c0808143157227cc0a083cb021e11641b281a98ae62bc2087c14303660b3415b89f3045a170c01881d301e6043c0328427005e0dfc294821707aa06a410383a703e1074e01881b3059a0adc169810102862ae44f981410796174c22a81d30be906ce0d9893706610eae2f28bde86630cc425581e887330e6428085a48733276441a4331836624dc2f781b3028600c42e985eb0b7a2ef4167845708aa17d41f585250b4609861a189f90da906ce04985ef028600c42e984ab0366073c0e4833d0bd62b4c2dd85bd0b72051416783cb08aa17d42b9845703f2090e0f7851683f314d41e8835883ab031c0e9c1a70ae506ce01884ab028613ac23f81b30bd616f4167810103aa00ac29241b38092115c0e941438062050c0d98af702d106ee57b84aa836700c40dd85d3036507be1bf841a83770cf40188143049606ec0f4c5ef02d106ee25585eb14d216f40dd41b3962a092c19e416d882e10743cb4065913e13ba018c5d3006201941f94031867a06cc1468031157207e40f68216811f0dfc5e38564806306cc14f80930366073c04785eb0bde2e742de8261059e0da40828029070600c4281841a806306cc0e785eb0b7a0b3c08280290706023c5ce826106d200c420d40b9875623bc28f88f2806306cc5ce85eb0b7a0b3c0e7810501ca023c14f826100520e0c1b484e70bde179c1058a45048607bc19882c503d202e41d3839b006205b44c043338856101c16e80a706650e1e59b8564836713b41c38af702d612a414982d3155220d400d8382800706944f380030a2a06ca0d2c55f0ac201dc136408f811e01940d2839914c6150633082d2873313b40d2c08f126e01944f9833d011e01940fc8399034a14e45c0439980ca2bdc04782a302d612a41d2839912e614444b9837f07aa03142b683e10b4a30a404143d5938e0eb448343998ba62abc1cc854a874b15041ef87ba812b02541ef8740808f011c1b74065811e0f541d2806487ab023c49b8387867e153c2aa83d50aae17cc21482b703aa006c1c389728aaf0f542a78555011e169421482b703aa006c280cbc712e50f5604783d50b460cf21eac33f0a9e15542f785d315e215342808ae907aa05ac2a54555811e12a42f585bd126e10a22a7cb8b011d0e1e1c38a0f13f115362808a308a9714d441a45218b462d621d5c521121d0e661ea8368836301140d84391873223c41c888ee87330e641d5899c8a93152416d82d712e115264b389988a7f226c1ae88808a4b0e0c20d423d847a0dba047c3df011d0fce16682d30b7a170401c83f28a3700a400d810486d72aa4169419b813e02b40cd428b951a25fa047c08f1465090e14582b307d1076e12186928313100c0ed408f831213b42f785eb0b7a0b341678045173a041401483830a0a023c1b5841a8607140c1a141f191ea) (ReplayFast.packedGroup 6 0x12f410682bd035506a600180650392073c1e5827d0072174c22b8455035216e404984a10bea15cc0fc803103a20fc41c241a980ca0b2c0e481cf0796174c084c71907a5019616682d30202019402782b7013e07b419540e9813e07b2032c18f05a500ee15b810100c900e60018039173607340f3856b0b8616f42e082b50116094c0748aa90526006c01f8259052a00ec08481a90062045421341a9870622845eb41099732289453d81088223044447f403b8006129c0d4803b03a227ac55e848a83a30f8458580308077109c0188abb007506f6213800702a226c41d388fc8353129c0018475144a098c01840e980722e6c15a85c3056e079c08081a90795022e2e9804f0cde034404f800a8093129c22284ac807300e40e7808b03120b3c024810501d203945f24189856a0aec0468188811701245ce808a837714ec29587be8367028415483fc827327dc55d8b0b016206f2045c039039e07240248003012604e415d802d059e039424e84ad01160674188800702ef252c2a24139805214540828afb07860472093c0290a2a04141678afb0b7a04741a7843e81030204117409b8f760bd43b740498136012208ec56702ee1572008c2bd02ee0042024c0390392073c1e5802904fa000c02481a9056a2bec08e804f079e12f4137411d8052047428a827d033a12f41e1813904de0f3c2728481081e104c058835916c20aa4093813d036605441c881bb05ae0b6c4b741bb8ed6124c3b641b38f3615243b441a9805212f4073c3c30355012601c81c9039e0f2c28a827d0ba6039c15a804881e302b404e82a881cf0f2c07382cf0b7a14541e180f0831724ec2a240e78796145413e85d3059601262e285df012500e600185d305a60b344f980e70b8616f42e0818b15520a4c01c81a90ace083c2f584ad093a01241bf8007136623fc1c789ba809317ac02484688353062c14982d3155200e400d800313e60b3415b81a90142045421389f70063001c01841a9822a109c00381a9016227dc01841a985521aa20c5c2cd05a627cc15b818b072d063e08082cd056e0196032832a83170f0c1e941898b82038415d4169834e12fc25a802c82a70f0c1ff414180ea07ea070c3bb1569036e28a8564818b2224259405b86c62272027c6d100c200e4169400b84a209642b580e08007002c00189e9002a0d0a010cac1090d002e00182d30cc20d0c0018abf05a5000e0058aef0016013c363800302d2054c1154003809e000c2f1800b17b60acc02d85d302d22a8c06d8099014e008456980c481b7013c02d82b30006178c0058bdb0ba605a455180db15822b4c0a041698352013a0a0c4ad0129013e0058aef009e2e2c0018445009e2b6429440db887a072c0e88264809f0cf40a0800b0006013c06d8169053e0a8c0c482cf01fa08f422284ad0ba6031404a8a9b099a2aba0c4c00b028205a4027829f07d6062c05785bd0b8601ac06d800302321114256886708d105e62608af082d3000c2228092821b20e442c88a512a62042047c815011e20fa06dc00b0006015c1108533024a0db41a4828d053a05e2027c1410016000c56d82d3059a10f407c85c30b7a013c06d837d0315036e2f58468809f002c16685bd05a603e40a08adb000617ac027408f911e0fdc457404f8b7a170c24e84ad08d2062406d808e80170cf4001810d0bc60acc0b4818f009e070c1a2800a831f178c1598ab907d22d14174410d867a05a40d98003053e0a640a0833f031e0a0c26e810d08522b1458841b382d2000c251809283630fa457c41a98006178c0274169800611140b44195820a03941884049895a2aa400d88a113ee01242424169812605a4222800282d3000c19e829f053205a455c86c7056610a42f185d3086606c20b4c33d054605a4057895482d30cf414f829905220a8c0a080b303ba05a4001833f095a0a145eb842882d305a40ca40db8a66036a0cac33d05320a44151814101660cfc0b9828516d1051654a8b97023103160a284ad01890596286850701b22abc202842a828b10cc119412788ae27fa088c9bf074226ca062c08f075e0e8c1d48904812b20d45a58b4c80630254018838f074226e204ac9b111f20e544d640598ace049a024c0af1449005654685408007000c00a828b05a5000e00a800301fa1984528838b00c100560018aef0006012400a84a7012a015a024c01500062bbc25540158bde01640888049000600540628125824a03fc23d411180b214cc001825f002a03161b7834712e60f5c376401580b20054001406584f2086a00ac14306d200543f480ff04be0cdc22e405980062bbc001805902d6023c032800300b205ac41a840308fd023e1ea839f074e244a032c08f0006019406280950221031600184a90956031409284fa818b03fc5968043032a2b8460380c50fc101960478003028a059407f825f00ca11720b2c08f04ba0da20a2c08f0006050e26584cd06d1023e047800300ae044657784a6818b09341a0408f9716023c062853502220a7c59b85aa82230fac1c140c5800617bc02b816b1069023e04780030bde015c0b58af10ada20d429a83d50caa0e94062408f8006132c26384a70006131c26685f30d362e2c04780030996131c08885f307d60e62047c0030be6174c58e82d280cb10dc0248aad06d900c647d838911f9000e01880030a26)) (q (ReplayFast.packedGroup 6 0x3e42b8737101d002e01c801d009e005406880d30016004c0d4400b803a013c02e800b06d6073400e804f013a000c02e800b002e0dac03780d30142034400a80390ba6003c01784a30bd60e142de82cf0a36298401f8007007608fc023c393071a26c201fc059165500be00b844706d606fc24685d3000e024c03180590136062c1ef87c301ea1e8c1608798802f0ad41bd400f802e0462005c01d009e027c01c85d30986129400582b513e60c3c5cd81c904522c34049400b803a013c337809f01a2174c0078b9b039a170c2de800a801f00740278039094a130c06980030132034400a85d3001e0b3416781c9072e03ec227802f161a14242d583df099e15d43e1877f0e9e1ddc3c582b1043e0c22007c039094a130c2e985c3057200fc03183df03560ec43dd874f0e5e1e642e4835f001d00fe00e804f0b86174c04c805d05760ae401c802f834e130c2fa81530ae5007601785ef003a0ad457d89f3039e00e401784a5032900ee3ba87710a4e1dba017c01d056a2bec4f981cf032a007415a8b9b0072174c261803b003a2bec57f89f30ba6072415a8039098600bc0e7827d08b60e5c1a3816d04ce03d45cd8003007e0cd450d8972807f0d6c261850d082a0c440918ac3065e13645fd803f0e9e1e64319872e807f00fc29e879b0f0900fe3a384710c6611b2017c01d056a2bec4f981cf032a007415a8b9b0072174c261802f00772c340f68430805f007457d84570072127c01784f71646106a017c01d13e62bec22b8039093e03ec26182b5039e07245cd8aff0ba600bc20d8b5904de06041e88572805f2bec57f89f303920e5c15a85d30bca2b0200ec003005e02640518199003900be00180390ba600ec02f802f173607340f382530b8616f415c8aa9052603cc28d803f008e001c032816b17ae228411b4065822226cc47f838f013626ec23389d90ae21314032404781e62aa401f8a4d00e2001c0bb8a330a860952017c05f005e0b3c2de8691005e0b3c16981cf057600ec02381a706d1011e001802f05a60b3c0e782bb055a072402f803b0072174c0238063000e01fc0b589b308ce026a03fc12703a5011e0018047000e03c40b5807e81e316f40f140478572000c08c80ad01e100be01d851b00be011c2f780030076146c02f802f028a01c40cf816513b202520a2c03b0a36017c01c8093097605120b2cabd091105160b385d302ca20ac04a407f93660e9c47f406589ea120c1f3402f800600ec28d805f005e019419a89f680cb017c017803b0a3600e4450850a80bf00ec02f81e7039a2aa400d82931736170c1298003007201942518383068a00c427b84fd17f2111c259406584a6024a02fc03900ca017c16784f909fe170c15c8bbb096501c60ba814480bf019401d805f08fa000c01c833509460e14281803080cb019416785bd0bd6019416782b905a607240e7802d007600e4254807100fd03c607883fc80ff0b3c2de85c300fd062e5d6818a80ff135c561834f091501c65268b1080cb00ec23e85d3007201fc262800300e213dc2fa83d1034e0c142a38064837b000c003407f80be00e425180f5000600ec2e9807f0bd616f416681bf039e2eb4082802907061234003803109fa2c340c787b507de1e9c1ba8948831f14ac1da879e80ff00e42e9807f0ae62e9a03fc03b004e00e400184bb00e213dc5fc854704de111c00d84b300cb170c135405f807611f401c85d300be0f7c0318a3280bf000c01d806d00be0f7c33887c30db61d3a02fc03b000612a424680390ba6017c586856709fa00c4235813908e62c2c1a9820e80bf000c07a80dd073a1e8c21187988077017c5cd81cd0075017e01c806500be0904167405f80ca00e426180fb00fe116c02f80c480ff170c230405f86ca017a032c0390986019416982cf12b207240e785c305720af41ff40658072130c07d844f00ca2eec27c84b280cb115c01c84a50986019400180390ba60f7c397874f01ba018c03f84150f761e642e483cc80ff000c038c031164a1422032c0fb031e08e40ea80fb031e0b2c01c84a5093e113c08085d304da17942e240398006067401c8aff003b00740388073000e24ec36f403980ca07340f78b9b0b860ad42de808b04a600e403f8293000606f20f7c065173607342e182b50b7a022c01dc03b03cd031658483d280cb01941c080650072031400183df0bde001c24e874f0efe1ddc3e188cb0c15031602480658072019406282b50862027c28981ed851e077609e8218818b000c06285ef00720f7c0ee40c5800600e406282cf055a16f42f581d283d3034c02741d387be001c3a7877f0f761f0c2e4895c818b11540e981c9039e09f40328039000607a40f684ab177a2ba422380c483db0f7c2f681dd800e1d3c3bf87bb0f861f0410f81dc83d3074c0e481cf0796019401c81e9009e27a459541e988ae000c018834f07a507762ec823083a70b342de85eb03a30f7c3dd80c78a561f02032c03900ca27cc57d84310392073c1cb809f016209f4041842d03a2099c06341d188ae07441dc80c683a30f84063c573018d019603281a98bde024a032c1a9009e027422380650392073c1e5827d03a22c5c04941d1813a174c1658455021203142378b68835301940e481cf079606a458080290392073c58782bd07a506a603281c9039e0f2c014827d0352) (q (ReplayFast.packedGroup 6 0x2c8a028c0ad0d5d004e0288012809f10840d18bd5016d013659b85350b49012658581390056025201bc03711f20e6c4d64037874e0e3447d40318f8615443e0402981ae044200ecbf9018a042c27b8b6880371f4c3e787d106161f2a008c861043e205a005c5d300160044263801b161a007457a8431056a0a3c04f804f03b9007600885d30036018c008800b098e174c00d8b0d006207340148ab7039e06fc001801d0bde17ac07780370b7616f42dc836902660b3c00380770972110c1ac804909f20c7a024c0f5091a131c0ac84af0a12167c5c280f1031e1ed42bf87b680770e9c1d689b0803b0f7c2638671003a03fc16780c9055a048c3bf87c30e9e0c343e040399136095c5a18896805300442e9801b00c6000c00884a30062002c26385d300362c341ef867115aa073455b81cf039204fc1b48015134200a41678a2b025606d41ec82bf16222b0c26b8a2508e605341df89b512d626b44c2830102e201341fd8a29135100c6001800b0022131c2e9801b161a0f7c1668adb0b8616f45af80630bd6060c3388031003b0da4254816b003900c60058011059a00a62de85c30091006e00d82b51766002a012caff0062110a00dc00b00720094008800b0ba6024c2518441174e01dc00d81e7059e15cc2de83b90d2216cc06884f907b9006e00580110126128c22080770ba62e9c01480910242006c01580250b0e000c273813f000e015c2f785eb039a2adc2dc857300ca0ee42d9871709f2053c034805900de084402780b5007601c411f851f03761ed202cc58700b206ec3db85790f7101de03b80da80e325d44e089a5131201340fb826902c6061a032c3d703f1009600580250073019422140258016009416780ff0022024c16685fb0ad20da425181c917361454087803880cb1c0c37f85270df100de1248087006e01c2012c00b0b8201d42218011098e006c03281cd03120b2c01281df011e2cd44ea821880cb002c2e080750886006c15b8057807e0cac074804e804b000c012405186320c744284049898e26ac56184d708860d3c09a40118016004457f8443056a2e6c03d8031826e130422083c3096d009603e804f00fd004600580030022019422140138ff60c5c40340118062094c001800b00620124008805107be19c400d8025005608b402b8347069602340098099134a14ac08880e110c902360a180ff08ba13ec16782ad011e03c4046881d0b9214ac40d895d116d03c64de839b1201023e01b898680af00ac116800307be015c5ce86710026023c04cc81d013214ac070405184a60142070c81b116e24fc422409994b6226a047c9b7134a0d84088408d915a15fc4584059937a27041ca890080a3006c014802b16c2159c04a81a50782089c575809f104500c601580110006002c0188b6100a202340708125000e016407880990c121b5c047808b0a7614ac45a881910c624fc42140f1934a046407840e1802200c400581bd01c1023e079808e81c3000c0158b6100a2015c046805902260fb4047810d01c2182420e84990d6e1b5c27880f3134a167419c840c8227015c0158b6100a20234089808b06c2268408cc52b0a76136c45a411380ae26dc1b0852b0f3d044644d849110a903ce2bc886f07f220f2070c853111a2c7c40540db964616ca045c895112501460e68050806300c41a3800b00ae0d4401580db037a022c07080f1811e14c429188a881c3109c29d852b10fa2dbc45384171361036e0188353001601dc01580110aba036c2b5822715d6273c04f842e8133102c0d68577077901c604f83fc806301c400585d30062050c1b480ff03ce1382018c03101a22e6c04c40d18b86138a045cb9b039a16f4045803e80630d540018099173607342de808b084e0d24018409980e215cc0bc800a80e3004428a83c30aba15ac06d89d50056089c04f8aeb085d011e02389ad073e26e2008c0030016004403b8071099a2a14221834701a20ddc2c3407180222aec005801100ee1044015834706a62dfc02b8071013203842f585bd059e25a42c886bd07e90386015853908f2000c1ef8671005614e41a3801b082200544d789a112d2164454d808704ea26c44a389a9079208d4404409984a60472038c01100562dfc00580930b0e0d4c00d80770822000c2e9807d0b1e279c0898385015a17cc2b585df010e013c0d08ac100e2084a03bc077069e110a008c00b00220ddc04c401390c2210440b8013112103462b484cd16f6177422185150137023407040998016004426685d31522161a008c00b002201262f785eb0b7a0b3c07f804880fb027c050858e8023002c008807c812b145408e407d80fa0da404a81e9002d01c6165815c8023000c0058065088600440e68adb095901962608a848023019400d80290056002c00184ad095603fc02b84cb038e0b3c038834d002203242de848b12d205ec3f081a102b901c60388119062a264a03fc07f04f60fd203fc1b30b1d01960058003095a12ac07f84cb038e0b3c18385bd0916104c58c858f013e0f8a02cc5c900b1005e3508201138e0e4c4e24015802a005c448405f900e01e4435405d90c222cc43884df115901662e588c9092e223201fc21b04f2085a01cc3c308820d6200ec9b3003a268a017c52b166222da00ec53f002a125c00bc35d06c221ea00ac35f06c221e2009c93f1161) (ReplayFast.packedGroup 6 0x1f54018803b8a2200ea014c4a300521af416f804680d700440f583fd0cc500ae02785cf098e17d402780b115de02bc2e784c700d6142406a80090022128c077806f008e0e0c014802b007e092c361404795de0044023406f814202c40168373055101ae0278aef0bde004407784c709f2103c037800900a201aa037c0af014202c405382a504fe0aaa027caef0017002c02740518cde0142034c5eb0b7a2ecc577806909460e14008806b800e00c601889b9073623f2034c0ef098e19bc034866114a2002402840698bd616f403482df00d501b63b882ed0f0d01a62638069089501ae3378b2d094600441c2804680d319bc2638011159e056c0b980cf151a04f41448214808f001c023405f80be1dd202cc52b00b214ec03482ed10e501a6295853b108500362b68069009e2e7c034804f00221d442f585df0eb217bc24685cf0eaa1d6c5f985fd02be1b5c38f818502c2154c3a98743064e2d4410e800d0ec101a63af875d067a0a7c296873080cb14ec3ae405385f2014a00fc3db003e2c1a022c107020a01144f9400d801a16fc2798aec80bb00443b5873b00ba0bcc001878280c702ec0c3400b8012002a02fc76305da1e2202ec73b05de1d6202dc9cf0ade021202cc53b0a5620ba02bc0191809014e3a880df0e61002e008800a80a305740ac80e517dd013e0088b86807300e41c683a711cd01260d781d700122daa01dc03b11fa0e7c47c403993160e6c4724031875a0e4c47d4029870a0e0c0508c32804b289c3a74023897612c2008c0390046178c0148009004a17ac0084023805200e400480250046004600887ba80470acc00485e100461b1c07d8031157100e60018028802b20941ae8014805f290c0448bad043500a60248039009200bc49b802880932b4c01287ba8073009417e402f804a0bea013c49b0f71008e15980230d8e00bc0e58ab880470acc011802705a201ac018c2e514260b9c056811a80470acc55c86c701fa008a013c027005f0b9c172873501c500b65048368801f173c007402995a6024a012cad307be031a011ca4f05c900860228287020500763f48be080372e345c782f0802f002427640158d162eaa009c01306460c8438e40138e860c9438f40118e7a0bfc3c2400b8db21acc17b400980162b4c004400f898a2a42004c00900162b9c00883df0ba6004c075800e8027002400586c715ce0ad4041800900162ae40e786c7056a00440328194801f02a43dd40098022000c2e9800f099a004c004800b05661b1c55c85e301fa03e40e480930ada005454283b3014a12b40fd82d50e362b0402c802111320f9c20f8117105900560088ab90566006c17240098022003c26683df0006002c57386c7157203f407c81bf039200b4004856d002a2a1422184cd00a60ee435885b30bfe053c240893c802b15b411140098262002443b8869103e22cc45d85d706520d9a004c0870262002400b80150a4e22dc2eb8329076d0056004801703c2149c10f88b680132184456881711620a0400440138022118c007c01d001e023c005400f803a024c001800b15ce0f7c008802300f603d403481cf0026125400740138ada1314027400f81ba01b4365868f002a004c3c5832902aa01542d8800e80470074008811500f5007604980110ba601a40e481cf00f603ec03181688037082c0dc401790ca21842938868802b215442b848f10b500460058011056a2e6c00d8afb01f2014400d80250023002c569801700162b9c00d8ab9156e07240df86c701ea2f6c15983df0006174c008401390da00e2008c013002a0da4008807d095a127401489a680230da40b580150952269c08880110a3200ba00bc01b07be174c00b800b05661b1c55c85e301fa03e40e4814104da17ac382401780360074011800b15ce1b1c55c80fd01f2072403a826d0886005c1e18094802f0da421384a7021e005a011c01d00360f7c00185d3098e2c340058ae70d8e2ae407a81bf15a6004c02d401d80362f6c005401b803a006c15a8b9b062204ec028800a803b00741c0801a803b174c25e8b0d003627cc0e481cf15f6024c57f80fb04fa09b4535800a8037002c569800b0036007403f800b15ce006c03d87e501ea0f7c00e843b0006037402e856700460124588816f0215007600585e30566174c03d80fb020201c4046401b87be000c0058ae701ba006c0b584a906d2005403d80f50a360e0c4e280d7110e0dd444b401b8006002c57382b307be174c02b807b01f604041e980c503e6115c038808d00d201dc0f282e100de106c06283d3076203d4374801d084a0b7427b817f0246006c2e488b1115a11dc2a8401b81ba1b3c3628635148e006c0a4805f151600c2038c697097a002c0388ab8811f0acc0d8405d87be002c0018bd900b701b430486d700ba023c43f852700b6220a047c6cf0d9a1a54352851d0b5e143c224889680230044458408d82120f12011c19d0f161d3c3cc872f00461eca043c8710a4e21d2041c31101ca014203fc5d30635016638d80be809f01fc02782a100b101fe04180cb00b101f63838357158500b603a802c80f71b1c005407785d60b8c0be8acb16d100b6136809b005901d605180750236209a038c1c900a6039c11c4051856627cc0e480510862079417540699572002a032c569141901664b481f480af2c2c0c088a11666)))) (q (q (ReplayFast.packedGroup 5 0x13f4212822b00520a5c02d842e802b00540dd87b8802b06ec24d400180021d2c295874880030f1c1ef800500f2009c004802f0002002c00f80150f8a008c3dd829f00f20f1c1af801d032e0184368803d12850076004821b003a1b0c0e188d5073614bc4ec894c804700241ef8024802b27ec000c005078e009c017800900f203bc08380010186008c3ab82ed058e1e0429880148047001400480ef020e01e400085ef091a128c19280f702961d6200ac5eb0baa16ec2f7848d01de128c0138009002a24dc3d0401580561d643af835d002a0dd41d880ab099e008a015c2af06ba07fa013c32507be00ac0168741004e03bc34a87390b961b3a016c1bf05de00b425185ef01de17ac018848d17a2052c3ab402d87be002c0018764805701e41e3802b07be00142e5802d0e8203bc39c402d802208140168089118607f41048a1113d222f2016c8c5175a231a015c32507be04a43678695040a009e3a084a301de1cec4128738803f07042044019853e06e2002caef0016128c00c80690bde140c27b8385003e004401380ef0b9e131c00282c5005614c402f842116be0104451402b802201b2002c09f0da20044056811f0016173c01880050f0e1d7c3b882f300121cfa002c7e304b6131c09f84e70a6e14ac37b8375005a263c486897702c602ec01580050b06267c13d89cc806301740048758805b14dc12d84d509a600ac4738187018223dc13a8273017100ae02580630072093c4a040298022014a013caef001600442f585bd059a014c577800b0bd616f416680190bde01a428180ef098e009c028821a804f2bbc00585eb0b7a0b3400f828f00220164013401f80220064577800b094617bc07780690bd60e142de85bb09ee140c2638193003e01cc015809d01b2034c0c683fd00d607ac07e82cd0d5a00a43ea85b317aa00da015c011098e0064577800b00d217bc28185eb0326007c03984a301de0e142de84f7016604bc015815d170a00b409683d7000e00da016c00b0022168c01683fd03d61ab43ea8036805719bc0a783db059e10ac2d1806a803f056405e80cd003d006e008801b04761d9200ccaef0032101420084c7001617ac2dd84b0805300ac1874019814202c42638011009e17ac57785bd00520c3c53489cf006201840338019085e091404b82288063004402785eb15de02c42de8029061e273c2638a69014200c404b82a503b6085a018c031009e2bbc0588029094601ac57d841b16ee2c8c38040318022013c2f58aef016216f4014830f139e131c53480ef014201bc217806b059a14cc015c24716d500a60278aef0022128c05080b1005600a40f583fd0d5a) (ReplayFast.packedGroup 4 0xc005800507360eb44af82c713210016002830f001e00ac46f82d911f500ae1c9832d11f9006e0e880ef0bde0034569815716b624dc00c80230a2217ac2de84cb000e113410b8b3d00360c3c0028225001e0cb41cd839311f900a63d784d10f51009e21a84bd004605340c88b69096e00d405686ba804b15b449c40238bda074200fc53b0e9100763b782ed0f09005e00b800a80130024006c00d003a000c00282f30f0a14b43c3401d80160bbc002401b848e012200cc3d7084d005e1768004801f1dec295877c801b1cfc295873c80171d74295875e800f2e645ee80ec800b0044002400180220004002c7710a561dba000c00500021cac29587288003000400387950a561e4a003c00b098a09dc00585ef091a03bc2518007001a0abc00782710e9a1e843d581b7038a1ee2007c00b000e001400980ef0bde1234251800f0a621e7c0618054801f14ec3d3400d801a01943b14007801617ac2de85ef091a03bc251800500220b1400480030062020400781d90036001c00e80170076006200ec48d17ea14d400c401b95f60c4407280448033161c078803701160d6c442400b8016000c1ef800b00021e6400d801901250006000801d00162e2c049401d80020f1c0778369002a15bc251804d003a16b414d841a803b2e2c2f780050022)) (q (ReplayFast.packedGroup 3 0x24dc3a64007803e000e0088003004a0052001c1d10bde00140778023000627e45a081d1001e2a5c00280ef0336001c1fe400383a217bc001800b0b9a00140098023001e144422b835b01de123453181510036008401383750f561e941bc878e804f00a43df87af12c21e52010c95f12a2051c4c6401b8e561c9439686d30e4d003e0078343001a0a7400d86bd0419006e10681d1001a2b4c56c80050006015c010803e801f074400280ef004600cc19e800792c62da2002c1d1000a03bc1068027067d00160e884cb14d2074426580230bde2b4c003845701de17ac2de8511001a055c5ad89370032006c4e7833d0416) (q (ReplayFast.packedGroup 1 0x7440008b9d00060014007800716ba010c35380cb0675000e001800795b20032001c1d10bde003c00180ef001a24dc229801914d1000e0068003000e) (ReplayFast.packedGroup 0 0x2400580030a56005c000878680070004008801c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18030 : (runProg 6 (evenMask 217) (s18030,get4 s18030 0) p18030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h109 h114 h115 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s18030 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5242 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u52 (R u28 Z985 28) 52),(R u71 Z2007 71),Z3318⟩,⟨⟨Z293,Z5748,Z293,Z293⟩,Z1197,Z2236,Z3647⟩,⟨⟨Z486,(R Z6855 u95 95),Z486,Z486⟩,(R u28 (R Z1419 u12 12) 28),Z2495,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z758,Z7370,Z758,Z758⟩,(R (R Z1814 u100 100) u115 115),Z2837,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5324,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,Z2070,Z3422⟩,⟨⟨(R u71 Z322 71),(R Z5809 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1227,Z2271,Z3763⟩,⟨⟨Z545,Z6889,Z545,Z545⟩,(R u62 Z1518 62),(R u52 Z2620 52),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z7652 u95 95),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u36 Z1831 36),Z2914,(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5497 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1102 u54 54),(R u121 (R u109 Z2126 109) 121),Z3489⟩,⟨⟨(R u7 Z342 7),Z6041,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1279 121),(R u126 (R u109 Z2384 109) 126),Z3866⟩,⟨⟨Z653,Z6939,Z653,Z653⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u52 (R u36 Z2682 36) 52),(R (R Z4766 u12 12) u76 76)⟩,⟨⟨Z869,(R Z7790 u95 95),Z869,Z869⟩,Z1909,(R u121 Z2962 121),(R (R (R Z4896 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5575 u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u7 Z1137 7),Z2188,Z3550⟩,⟨⟨(R u1 Z398 1),Z6764,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1387,(R u109 Z2438 109),(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),Z7173,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1726 36),(R Z2769 u125 125),(R (R Z4795 u12 12) u76 76)⟩,⟨Z942,Z1972,(R u121 Z3048 121),(R Z5151 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5266,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u52 (R u28 Z990 28) 52),(R u71 Z2016 71),Z3331⟩,⟨⟨Z297,Z5772,Z297,Z297⟩,Z1207,Z2240,Z3670⟩,⟨⟨(R Z490 u76 76),Z6864,(R Z490 u76 76),(R Z490 u76 76)⟩,(R Z1469 u61 61),(R Z2504 u128 128),(R Z4172 u115 115)⟩,⟨⟨(R Z783 u12 12),(R Z7460 u95 95),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u36 Z1819 36),(R (R Z2873 u115 115) u127 127),(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5371,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1072,(R Z2078 u100 100),Z3428⟩,⟨⟨(R u71 Z327 71),(R (R Z5853 u114 114) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1232,(R (R Z2292 u76 76) u100 100),Z3800⟩,⟨⟨Z620,Z6894,Z620,Z620⟩,(R u63 Z1557 63),(R u52 Z2668 52),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z7697 u95 95),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u52 (R u36 Z1835 36) 52),(R Z2928 u128 128),(R (R (R Z4871 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5515 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1114,(R Z2161 u46 46),Z3503⟩,⟨⟨(R u71 Z362 71),(R Z6457 u95 95),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1313,(R u126 Z2391 126),Z3875⟩,⟨⟨(R Z677 u46 46),(R Z7002 u95 95),(R Z677 u46 46),(R Z677 u46 46)⟩,(R u65 Z1692 65),(R u52 (R u36 Z2686 36) 52),(R (R (R Z4778 u12 12) u76 76) u114 114)⟩,⟨⟨Z892,Z7822,Z892,Z892⟩,Z1928,(R u62 (R u57 Z2970 57) 62),Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5584,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1145 7),Z2210,Z3583⟩,⟨⟨(R u65 Z422 65),Z6793,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1391 u92 92),Z2463,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z7229 u95 95),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1759 u100 100) u114 114),(R u126 Z2806 126),(R (R Z4800 u12 12) u76 76)⟩,⟨(R Z966 u115 115),Z1976,(R u52 (R u28 Z3091 28) 52),(R Z5184 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5292 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1008,(R u71 Z2022 71),Z3355⟩,⟨⟨(R u7 Z314 7),(R Z5777 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1217,(R u36 Z2244 36),Z3710⟩,⟨⟨(R Z518 u12 12),Z6870,(R Z518 u12 12),(R Z518 u12 12)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u57 Z2512 57),Z4548⟩,⟨⟨Z798,Z7547,Z798,Z798⟩,(R u36 Z1823 36),(R (R Z2877 u115 115) u127 127),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5413,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1076,(R u57 Z2086 57),Z3447⟩,⟨⟨(R u71 Z332 71),(R Z5858 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1248 57),(R (R u109 Z2342 109) u125 125),Z3806⟩,⟨⟨(R u109 Z629 109),Z6898,(R u109 Z629 109),(R u109 Z629 109)⟩,Z1606,(R u52 (R u36 Z2672 36) 52),(R (R Z4752 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z7771 u95 95),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1871,(R u57 Z2947 57),(R (R Z4886 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1123 u94 94),Z2171,Z3519⟩,⟨⟨(R u71 Z366 71),Z6715,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1339 u94 94),(R u63 Z2407 63),Z3879⟩,⟨⟨Z689,Z7017,Z689,Z689⟩,(R u65 Z1700 65),(R (R Z2740 u54 54) u61 61),(R (R Z4784 u12 12) u76 76)⟩,⟨Z907,Z1953,(R u126 (R u121 Z2997 121) 126),Z4989⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5641 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z1158 71),Z2222,Z3591⟩,⟨⟨(R u65 Z430 65),Z6813,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u28 Z1398 28),(R (R Z2480 u46 46) u64 64),(R (R Z4021 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z7261 u95 95),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1763 u114 114),(R u126 Z2818 126),(R (R (R Z4808 u12 12) u76 76) u115 115)⟩,⟨(R u28 Z972 28),(R u7 Z1986 7),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z5225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5304 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1021 u92 92) u116 116),(R u36 Z2042 36),Z3385⟩,⟨⟨(R u71 Z318 71),Z5783,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1223,(R u36 Z2253 36),Z3716⟩,⟨⟨(R Z540 u76 76),Z6885,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u62 Z1509 62),(R (R Z2556 u114 114) u115 115),Z4716⟩,⟨⟨(R Z805 u76 76),(R Z7601 u95 95),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u36 Z1827 36),Z2888,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5488 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1082,(R u121 Z2119 121),Z3469⟩,⟨⟨(R u7 Z336 7),(R Z5866 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 Z1271 121),(R (R u109 Z2347 109) u125 125),Z3830⟩,⟨⟨(R u109 Z641 109),Z6920,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u28 Z1623 28),(R u52 Z2677 52),(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z7777 u95 95),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u109 Z1902 109),(R u121 Z2955 121),(R (R (R Z4891 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5566 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1128 u94 94),Z2180,Z3545⟩,⟨⟨(R u71 Z370 71),Z6749,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1347 28),(R u109 Z2429 109),Z3883⟩,⟨⟨(R Z702 u94 94),(R Z7059 u95 95),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1706,Z2758,(R (R Z4790 u12 12) u76 76)⟩,⟨(R Z916 u114 114),Z1963,(R u63 (R u57 Z3029 57) 63),Z5102⟩⟩,⟨⟨⟨Z267,Z5715,Z267,Z267⟩,(R u71 Z1171 71),Z2232,Z3611⟩,⟨⟨Z472,(R Z6848 u95 95),Z472,Z472⟩,(R u28 Z1405 28),Z2487,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R u71 Z742 71),Z7294,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1782,(R u63 Z2827 63),(R (R Z4813 u12 12) u76 76)⟩,⟨(R u52 Z977 52),(R u7 Z1993 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5243,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u28 Z987 28),(R u71 Z2010 71),Z3319⟩,⟨⟨Z294,Z5750,Z294,Z294⟩,Z1203,Z2237,Z3649⟩,⟨⟨(R Z487 u76 76),Z6856,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u28 (R Z1420 u12 12) 28),Z2498,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨Z774,Z7440,Z774,Z774⟩,(R (R Z1815 u100 100) u115 115),(R u63 Z2842 63),(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5325,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,Z2072,Z3424⟩,⟨⟨(R u71 Z324 71),Z5812,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1228,Z2274,Z3778⟩,⟨⟨Z599,Z6890,Z599,Z599⟩,(R u62 Z1519 62),(R u52 Z2623 52),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z7656 u95 95),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u52 (R u36 Z1832 36) 52),Z2920,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5500 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1103,(R u121 (R u109 Z2128 109) 121),Z3498⟩,⟨⟨(R u7 Z343 7),Z6045,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1280 121),(R u126 Z2386 126),Z3868⟩,⟨⟨Z654,Z6951,Z654,Z654⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u52 (R u36 Z2683 36) 52),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z881,Z7798,Z881,Z881⟩,(R u109 Z1914 109),(R u121 Z2963 121),(R (R Z4899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5578 u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1139 7),Z2189,Z3566⟩,⟨⟨(R u65 Z415 65),Z6780,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1388 u92 92) u95 95),(R u109 Z2440 109),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z7199,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1729,(R Z2770 u125 125),(R (R Z4796 u12 12) u76 76)⟩,⟨Z943,Z1973,(R u121 Z3060 121),(R (R Z5178 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5271 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,Z997,(R u71 Z2018 71),Z3341⟩,⟨⟨Z298,(R (R Z5774 u114 114) u115 115),Z298,Z298⟩,Z1209,Z2241,Z3675⟩,⟨⟨(R Z492 u76 76),Z6865,(R Z492 u76 76),(R Z492 u76 76)⟩,(R Z1471 u61 61),(R Z2505 u128 128),Z4201⟩,⟨⟨Z787,Z7461,Z787,Z787⟩,(R u36 Z1820 36),(R Z2874 u115 115),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5380,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1073,(R Z2079 u100 100),Z3443⟩,⟨⟨(R u71 Z329 71),(R (R Z5854 u114 114) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1233,(R (R Z2293 u76 76) u100 100),Z3801⟩,⟨⟨(R Z625 u45 45),Z6895,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u63 Z1560 63),(R u52 (R u36 Z2669 36) 52),(R (R (R Z4746 u12 12) u76 76) u115 115)⟩,⟨⟨(R u1 Z823 1),(R Z7701 u95 95),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1836 36),(R (R Z2929 u116 116) u128 128),(R (R Z4873 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5516 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1115,(R Z2162 u46 46),Z3505⟩,⟨⟨(R u71 Z363 71),(R Z6585 u95 95),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1322,(R u126 Z2393 126),Z3876⟩,⟨⟨(R Z678 u46 46),(R Z7005 u95 95),(R Z678 u46 46),(R Z678 u46 46)⟩,(R u65 Z1694 65),(R u52 Z2688 52),(R (R (R Z4779 u12 12) u76 76) u115 115)⟩,⟨⟨Z895,Z7823,Z895,Z895⟩,(R (R Z1949 u46 46) u54 54),(R u62 (R u57 Z2971 57) 62),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5606,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1146 7),Z2217,Z3585⟩,⟨⟨(R u65 Z424 65),Z6807,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1392 u92 92) u95 95),Z2472,(R (R Z3997 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z7257 u95 95),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1760 u100 100),(R u126 Z2807 126),(R (R Z4804 u12 12) u76 76)⟩,⟨(R Z968 u115 115),Z1977,(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z5185 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5298 u114 114) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1017 u92 92),(R u71 Z2023 71),Z3357⟩,⟨⟨(R u7 Z315 7),(R Z5779 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1219,(R u36 Z2247 36),Z3712⟩,⟨⟨Z519,Z6874,Z519,Z519⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u57 Z2518 57),Z4584⟩,⟨⟨Z799,(R Z7569 u95 95),Z799,Z799⟩,(R u52 (R u36 Z1824 36) 52),Z2878,(R (R (R Z4853 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5415,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1077,(R u121 Z2112 121),Z3455⟩,⟨⟨(R u71 Z333 71),(R Z5860 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u121 Z1265 121),(R (R u109 Z2344 109) u125 125),Z3808⟩,⟨⟨Z631,Z6900,Z631,Z631⟩,(R u28 Z1611 28),(R u52 (R u36 Z2674 36) 52),(R (R Z4753 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z7772 u95 95),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1893 u45 45),(R (R u57 Z2948 57) u61 61),(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5545 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1124 u94 94),Z2173,Z3524⟩,⟨⟨(R u71 Z367 71),Z6718,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1340 u92 92) u94 94),(R u63 Z2418 63),Z3880⟩,⟨⟨Z691,Z7037,Z691,Z691⟩,(R u65 Z1701 65),(R (R Z2741 u54 54) u61 61),(R (R Z4785 u12 12) u76 76)⟩,⟨(R Z912 u114 114),Z1960,(R u126 (R u121 Z2998 121) 126),Z5052⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5644 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u71 Z1161 71),Z2223,Z3594⟩,⟨⟨Z436,Z6817,Z436,Z436⟩,(R u28 Z1399 28),Z2481,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z7262 u95 95),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1764 u100 100) u114 114),(R Z2821 u114 114),(R (R Z4809 u12 12) u76 76)⟩,⟨(R u52 Z974 52),(R u7 Z1987 7),(R u126 Z3207 126),(R Z5229 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5305 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1022 u92 92) u116 116),Z2044,Z3386⟩,⟨⟨(R u71 Z319 71),Z5784,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1224,(R u36 Z2256 36),Z3756⟩,⟨⟨(R Z541 u76 76),Z6886,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u62 Z1510 62),(R u52 Z2576 52),Z4724⟩,⟨⟨(R Z806 u76 76),(R Z7602 u95 95),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u52 (R u36 Z1828 36) 52),(R u52 Z2897 52),(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5494 u114 114) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1084,(R u121 (R u109 Z2121 109) 121),Z3471⟩,⟨⟨(R u7 Z339 7),Z5869,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1274 121),(R u126 (R u109 Z2377 109) 126),Z3837⟩,⟨⟨(R u109 Z644 109),(R Z6923 u95 95),(R u109 Z644 109),(R u109 Z644 109)⟩,(R (R (R Z1653 u92 92) u94 94) u95 95),(R u52 (R u36 Z2678 36) 52),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z7778 u95 95),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1903,(R u121 Z2956 121),(R (R (R Z4892 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5570,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1129,Z2183,Z3546⟩,⟨⟨Z386,Z6751,Z386,Z386⟩,(R u28 Z1349 28),(R u109 Z2431 109),Z3884⟩,⟨⟨(R Z703 u94 94),Z7070,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1712,Z2761,(R (R Z4792 u12 12) u76 76)⟩,⟨Z917,Z1966,(R u63 (R u57 Z3030 57) 63),(R Z5122 u115 115)⟩⟩,⟨⟨⟨Z288,(R Z5741 u114 114),Z288,Z288⟩,(R u71 Z1174 71),Z2233,Z3613⟩,⟨⟨Z476,(R Z6849 u95 95),Z476,Z476⟩,(R u28 Z1407 28),Z2489,(R (R (R Z4030 u12 12) u76 76) u115 115)⟩,⟨⟨(R u71 Z746 71),Z7295,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1791,(R u63 Z2830 63),(R (R (R Z4820 u12 12) u76 76) u114 114)⟩,⟨(R u28 Z978 28),(R u7 Z1995 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5244,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u52 (R u28 Z988 28) 52),(R u71 Z2012 71),Z3322⟩,⟨⟨Z295,Z5754,Z295,Z295⟩,Z1204,Z2238,Z3651⟩,⟨⟨(R Z488 u76 76),Z6858,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1447,(R Z2501 u128 128),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z7453 u95 95),(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z1816 u100 100) u115 115),Z2855,(R (R (R Z4832 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5349,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1049,Z2076,Z3425⟩,⟨⟨(R u71 Z325 71),(R Z5839 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1229,Z2280,Z3780⟩,⟨⟨Z602,(R Z6892 u95 95),Z602,Z602⟩,(R u62 Z1520 62),Z2632,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z811,(R Z7659 u95 95),Z811,Z811⟩,(R u36 Z1833 36),(R (R Z2925 u116 116) u128 128),(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5501 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1106,(R Z2157 u46 46),Z3500⟩,⟨⟨(R u7 Z344 7),Z6057,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1288,(R u126 Z2388 126),Z3873⟩,⟨⟨Z657,Z6976,Z657,Z657⟩,(R u1 Z1672 1),(R u52 Z2684 52),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z882,Z7799,Z882,Z882⟩,Z1920,(R (R u121 Z2964 121) u125 125),(R (R Z4901 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5579 u115 115),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u7 Z1141 7),Z2198,Z3570⟩,⟨⟨(R u65 Z418 65),Z6785,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1389 u92 92) u95 95),(R Z2452 u127 127),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z7220,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1743,(R Z2771 u125 125),(R (R Z4797 u12 12) u76 76)⟩,⟨Z948,Z1974,(R (R Z3069 u115 115) u127 127),(R Z5180 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5275,(R u1 Z14 1),(R u1 Z14 1)⟩,Z999,(R u71 Z2019 71),Z3351⟩,⟨⟨(R u7 Z304 7),(R Z5775 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1213,Z2242,Z3677⟩,⟨⟨(R Z514 u12 12),Z6866,(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z1472 u61 61),(R Z2506 u128 128),Z4248⟩,⟨⟨Z788,Z7469,Z788,Z788⟩,(R u52 (R u36 Z1821 36) 52),(R Z2875 u127 127),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5388,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1074,(R Z2081 u100 100),Z3445⟩,⟨⟨(R u71 Z330 71),(R (R Z5855 u114 114) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1235,(R (R Z2294 u76 76) u100 100),Z3803⟩,⟨⟨Z626,Z6896,Z626,Z626⟩,(R u63 Z1566 63),(R u52 Z2670 52),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z7769 u95 95),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u52 (R u36 Z1837 36) 52),(R (R Z2930 u116 116) u128 128),(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5517,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1118,Z2164,Z3506⟩,⟨⟨(R u71 Z364 71),Z6713,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1336 u92 92) u94 94),(R u126 Z2394 126),Z3877⟩,⟨⟨Z679,Z7009,Z679,Z679⟩,(R u65 Z1695 65),Z2719,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨Z901,Z7831,Z901,Z901⟩,(R (R Z1950 u46 46) u54 54),(R u62 (R u57 Z2972 57) 62),Z4966⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5615,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1148 7),Z2220,Z3586⟩,⟨⟨(R u65 Z427 65),(R Z6809 u95 95),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u28 Z1395 28),(R (R Z2475 u46 46) u64 64),(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z7258 u95 95),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1761 u100 100) u114 114),(R u126 Z2812 126),(R (R Z4806 u12 12) u76 76)⟩,⟨(R Z969 u115 115),(R u7 Z1981 7),(R (R Z3120 u92 92) u128 128),Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5300 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1018 u92 92) u116 116),Z2030,Z3382⟩,⟨⟨(R u7 Z316 7),(R Z5780 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1220,Z2248,Z3713⟩,⟨⟨Z535,Z6880,Z535,Z535⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2550 121),(R Z4688 u114 114)⟩,⟨⟨Z800,Z7587,Z800,Z800⟩,(R u36 Z1825 36),(R u52 Z2884 52),(R (R (R Z4854 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5429,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1079,(R u121 (R u109 Z2115 109) 121),Z3456⟩,⟨⟨Z334,(R Z5863 u115 115),Z334,Z334⟩,(R u121 Z1268 121),(R (R u109 Z2345 109) u125 125),Z3823⟩,⟨⟨(R u109 Z632 109),Z6901,(R u109 Z632 109),(R u109 Z632 109)⟩,(R u28 Z1612 28),(R u52 Z2675 52),(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z7773 u95 95),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1897 u45 45),(R u121 Z2949 121),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5549,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1126 u94 94),Z2175,Z3527⟩,⟨⟨(R u71 Z368 71),Z6723,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1341,(R u63 Z2420 63),Z3881⟩,⟨⟨(R Z699 u94 94),Z7055,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u65 Z1703 65),(R (R Z2744 u54 54) u61 61),(R (R Z4786 u12 12) u76 76)⟩,⟨(R Z913 u114 114),Z1961,Z3018,Z5088⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5645 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u71 Z1165 71),Z2224,Z3609⟩,⟨⟨Z440,Z6825,Z440,Z440⟩,(R u28 Z1401 28),Z2482,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z7264 u95 95),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z1773 36),Z2825,(R (R Z4810 u12 12) u76 76)⟩,⟨(R u28 Z975 28),(R u7 Z1990 7),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5230 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5308,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u36 Z2047 36),Z3388⟩,⟨⟨(R u71 Z320 71),Z5786,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1225,(R u36 Z2259 36),Z3759⟩,⟨⟨(R Z543 u76 76),Z6887,(R Z543 u76 76),(R Z543 u76 76)⟩,(R u62 Z1515 62),(R Z2585 u54 54),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z7613,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u36 Z1829 36),(R (R Z2902 u54 54) u64 64),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5495 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1093,(R u121 Z2123 121),Z3472⟩,⟨⟨(R u7 Z340 7),Z5977,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1276 121),(R u126 (R u109 Z2380 109) 126),Z3854⟩,⟨⟨Z646,Z6934,Z646,Z646⟩,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u52 (R u36 Z2680 36) 52),(R (R (R Z4762 u12 12) u76 76) u114 114)⟩,⟨⟨(R u65 Z856 65),(R Z7781 u95 95),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u109 Z1905 109),(R u121 Z2957 121),(R (R (R Z4894 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨Z179,(R (R Z5572 u114 114) u115 115),Z179,Z179⟩,(R u7 Z1132 7),Z2185,Z3547⟩,⟨⟨Z387,(R Z6755 u95 95),Z387,Z387⟩,Z1358,Z2432,Z3885⟩,⟨⟨(R Z704 u94 94),(R Z7073 u95 95),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u36 Z1723 36),(R Z2766 u125 125),(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨Z938,Z1969,(R u63 (R u57 Z3031 57) 63),Z5138⟩⟩,⟨⟨⟨Z291,(R Z5744 u115 115),Z291,Z291⟩,Z1182,Z2234,Z3620⟩,⟨⟨Z483,(R Z6851 u95 95),Z483,Z483⟩,(R u28 Z1409 28),Z2491,(R (R (R Z4031 u12 12) u76 76) u115 115)⟩,⟨⟨(R u71 Z749 71),(R Z7298 u95 95),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1802,(R u63 Z2833 63),(R (R (R Z4821 u12 12) u76 76) u115 115)⟩,⟨(R u52 (R u28 Z979 28) 52),(R u7 Z1996 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5245,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u52 Z989 52),(R u71 Z2013 71),Z3326⟩,⟨⟨Z296,Z5759,Z296,Z296⟩,Z1205,Z2239,Z3663⟩,⟨⟨(R Z489 u76 76),Z6859,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1461,(R Z2503 u128 128),Z4116⟩,⟨⟨(R Z780 u12 12),(R Z7457 u95 95),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1817 u115 115),(R (R Z2872 u115 115) u127 127),(R (R (R Z4833 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5350,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,(R Z2077 u100 100),Z3427⟩,⟨⟨(R u71 Z326 71),(R Z5844 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1231,(R (R Z2290 u76 76) u100 100),Z3782⟩,⟨⟨Z605,Z6893,Z605,Z605⟩,Z1554,(R u52 Z2667 52),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z7663,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u52 (R u36 Z1834 36) 52),(R (R Z2926 u116 116) u128 128),(R (R (R Z4870 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5511,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1109,(R Z2159 u46 46),Z3501⟩,⟨⟨(R u71 Z361 71),Z6357,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1302 28),(R u126 Z2390 126),Z3874⟩,⟨⟨Z663,(R Z7001 u95 95),Z663,Z663⟩,(R u65 Z1689 65),(R u52 (R u36 Z2685 36) 52),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z887,Z7808,Z887,Z887⟩,Z1924,(R u62 (R u57 Z2966 57) 62),Z4923⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5582,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u7 Z1143 7),Z2207,Z3581⟩,⟨⟨(R u65 Z421 65),Z6786,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1390 u92 92) u95 95),Z2454,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z7223,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1756,(R u126 Z2800 126),(R (R Z4799 u12 12) u76 76)⟩,⟨Z964,Z1975,Z3071,(R Z5181 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5283,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1002,(R u71 Z2021 71),Z3353⟩,⟨⟨(R u7 Z306 7),(R Z5776 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1215,Z2243,Z3707⟩,⟨⟨(R Z515 u12 12),Z6868,(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u57 Z2509 57),(R Z4346 u114 114)⟩,⟨⟨Z794,Z7471,Z794,Z794⟩,(R u36 Z1822 36),(R (R Z2876 u115 115) u127 127),(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5409 u115 115),Z35,Z35⟩,Z1075,(R Z2082 u100 100),Z3446⟩,⟨⟨(R u71 Z331 71),(R Z5857 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1239 57),(R u109 Z2336 109),Z3805⟩,⟨⟨Z628,Z6897,Z628,Z628⟩,Z1574,(R u52 Z2671 52),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z7770 u95 95),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u52 (R u36 Z1838 36) 52),(R u57 Z2945 57),(R (R (R Z4884 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5518,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1121,Z2166,Z3517⟩,⟨⟨(R u71 Z365 71),Z6714,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1337 u92 92) u94 94),Z2401,Z3878⟩,⟨⟨Z683,Z7011,Z683,Z683⟩,(R u65 Z1698 65),Z2735,(R (R Z4782 u12 12) u76 76)⟩,⟨Z904,Z1951,(R u126 (R u121 Z2992 121) 126),Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5639 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1149 7),Z2221,Z3589⟩,⟨⟨(R u65 Z428 65),Z6811,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u28 Z1396 28),(R (R Z2477 u46 46) u64 64),(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z7260 u95 95),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1762 u100 100) u114 114),(R u126 Z2813 126),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩,⟨Z970,(R u7 Z1984 7),(R (R (R Z3123 u92 92) u116 116) u128 128),Z5222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5301 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1020 u92 92) u116 116),(R u36 Z2041 36),Z3384⟩,⟨⟨(R u7 Z317 7),(R Z5781 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1221,(R u36 Z2250 36),Z3715⟩,⟨⟨Z538,Z6884,Z538,Z538⟩,(R u62 Z1504 62),(R u121 Z2551 121),(R Z4700 u115 115)⟩,⟨⟨Z804,(R Z7598 u95 95),Z804,Z804⟩,(R u52 (R u36 Z1826 36) 52),(R u52 Z2885 52),(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5441,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1081,(R u121 Z2117 121),Z3458⟩,⟨⟨(R u7 Z335 7),(R Z5864 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1270 121),(R (R u109 Z2346 109) u125 125),Z3827⟩,⟨⟨(R u109 Z635 109),Z6919,(R u109 Z635 109),(R u109 Z635 109)⟩,Z1614,(R u52 (R u36 Z2676 36) 52),(R (R Z4755 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z7775 u95 95),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u109 Z1899 109),(R u121 Z2953 121),(R (R (R Z4890 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5557,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1127 u94 94),Z2177,Z3531⟩,⟨⟨(R u71 Z369 71),Z6748,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1346 28),(R u109 Z2428 109),Z3882⟩,⟨⟨(R Z701 u94 94),Z7056,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u65 Z1704 65),Z2757,(R (R Z4789 u12 12) u76 76)⟩,⟨(R Z915 u114 114),Z1962,(R u63 (R u57 Z3019 57) 63),Z5089⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5650,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z1167 71),Z2226,Z3610⟩,⟨⟨Z459,Z6832,Z459,Z459⟩,(R u28 Z1403 28),Z2485,(R (R (R Z4027 u12 12) u76 76) u114 114)⟩,⟨⟨(R u71 Z740 71),Z7275,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1779,Z2826,(R (R Z4811 u12 12) u76 76)⟩,⟨Z976,(R u7 Z1992 7),(R u63 Z3231 63),Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5310,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z2059,Z3390⟩,⟨⟨(R u71 Z321 71),Z5800,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1226,Z2269,Z3762⟩,⟨⟨(R Z544 u76 76),Z6888,(R Z544 u76 76),(R Z544 u76 76)⟩,(R u62 Z1516 62),(R u52 Z2619 52),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z808,Z7615,Z808,Z808⟩,(R u52 (R u36 Z1830 36) 52),Z2907,(R (R (R Z4863 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5496 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1098 u54 54),(R u121 Z2125 121),Z3473⟩,⟨⟨(R u7 Z341 7),Z6030,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1277 121),(R u126 (R u109 Z2382 109) 126),Z3861⟩,⟨⟨Z652,(R Z6937 u95 95),Z652,Z652⟩,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u52 Z2681 52),(R (R (R Z4763 u12 12) u76 76) u115 115)⟩,⟨⟨Z864,(R Z7787 u95 95),Z864,Z864⟩,(R u109 Z1908 109),(R u121 Z2961 121),(R (R (R Z4895 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5574 u114 114),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1135 7),Z2187,Z3548⟩,⟨⟨(R u1 Z389 1),Z6757,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1381,Z2434,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z705,Z7153,Z705,Z705⟩,(R u36 Z1724 36),(R Z2767 u125 125),(R (R (R Z4794 u12 12) u76 76) u115 115)⟩,⟨Z940,Z1971,(R u121 Z3047 121),(R Z5142 u114 114)⟩⟩,⟨⟨⟨Z292,(R Z5745 u115 115),Z292,Z292⟩,Z1193,Z2235,Z3645⟩,⟨⟨Z485,(R Z6852 u95 95),Z485,Z485⟩,(R u28 Z1412 28),Z2493,(R (R (R Z4032 u12 12) u76 76) u115 115)⟩,⟨⟨(R Z754 u95 95),(R Z7366 u95 95),(R Z754 u95 95),(R Z754 u95 95)⟩,(R Z1813 u100 100),(R u63 Z2836 63),(R (R Z4824 u12 12) u76 76)⟩,⟨Z982,(R u7 Z1997 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5241 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18030 ok18030)
