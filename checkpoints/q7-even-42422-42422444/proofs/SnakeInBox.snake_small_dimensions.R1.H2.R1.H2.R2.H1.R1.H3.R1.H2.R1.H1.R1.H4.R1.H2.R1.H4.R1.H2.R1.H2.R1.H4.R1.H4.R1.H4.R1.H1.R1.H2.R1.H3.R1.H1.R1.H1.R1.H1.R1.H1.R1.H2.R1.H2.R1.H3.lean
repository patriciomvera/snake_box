import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131948912394264) (lf 90117) (lf 90117)) (node (lf 11068532865973856059404) (lf 9150548930943806783542) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 66526963769369) (lf 1130500274231050272) (lf 66526963769369) (lf 66526963769369)) (lf 3195149)) (node (node (lf 647199) (lf 8855446047466539712540) (lf 647199) (lf 647199)) (node (lf 8120606745) (lf 126458199326806) (lf 8120606745) (lf 8120606745)) (node (lf 1153045214564942040) (lf 16846274664) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244369)) (node (node (lf 2214797333) (lf 8412535047308448284716) (lf 2214797333) (lf 2214797333)) (node (lf 13758931077) (lf 1117009263874228308) (lf 13758931077) (lf 13758931077)) (node (lf 7584194667) (lf 7969714097152671875092) (lf 7584194667) (lf 7584194667)) (lf 3375485)) (node (node (lf 1859747) (lf 125356405981236) (lf 1859747) (lf 1859747)) (node (lf 12396716473473078771728) (lf 1130491476527284232) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798679) (lf 1071964475265417264) (lf 7986798679) (lf 7986798679)) (lf 1116987273641295896))) (node (node (node (lf 1089541) (lf 8412526031313100505116) (lf 1089541) (lf 1089541)) (node (lf 1958055) (lf 117660227125306) (lf 1958055) (lf 1958055)) (node (lf 50033349713947) (lf 1130525563401519142) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 10134659219) (lf 9150359772062875484200) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486385306) (lf 15301689444) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1035953273856082082) (lf 7969714090555602108424) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490139)) (node (node (lf 10470252690) (lf 131952938975276) (lf 10470252690) (lf 10470252690)) (node (lf 14564253893) (lf 1035945568885227606) (lf 14564253893) (lf 14564253893)) (node (lf 1080994217999302828) (lf 747680008495218710) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 11543085067)) (node (node (lf 810742502202294404) (lf 8265105214304626065460) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 102762974726248130400632900) (lf 720652914045222924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315284696) (lf 1071978769856315454) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 100062672109592))) (node (node (node (lf 73735) (lf 117658213859356) (lf 73735) (lf 73735)) (node (lf 3959873587) (lf 1008908577555562554) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 999895882152001584) (lf 15101305045) (lf 15101305045)) (lf 3375405)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (lf 3359079)) (node (node (lf 86322065875085) (lf 963864884297777196) (lf 86322065875085) (lf 86322065875085)) (node (lf 13691871426) (lf 125351439925338) (lf 13691871426) (lf 13691871426)) (node (lf 974947) (lf 972862188887408666) (lf 974947) (lf 974947)) (lf 14227767307)) (node (node (lf 15503532199) (lf 8855473082258443518004) (lf 15503532199) (lf 15503532199)) (node (lf 52232775721031) (lf 1130496974890811412) (lf 52232775721031) (lf 52232775721031)) (lf 2007277) (lf 868376))) (node (node (node (lf 24740152582149) (lf 954848888949997596) (lf 24740152582149) (lf 24740152582149)) (node (lf 65425170161703) (lf 125358016593996) (lf 65425170161703) (lf 65425170161703)) (node (lf 1835231) (lf 138004682801220) (lf 1835231) (lf 1835231)) (lf 3211583)) (node (node (lf 84023517546408279781031942) (lf 8855401018067335692328) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235342531) (lf 9150611993433217990732) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243881) (lf 675616915288408076) (lf 62129454243881) (lf 62129454243881)) (lf 3441009)) (node (node (lf 6375858207) (lf 1080958476085968940) (lf 6375858207) (lf 6375858207)) (node (lf 990904631520952460) (lf 8855473108646722584676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 991349) (lf 792724800862027814) (lf 991349) (lf 991349)) (lf 819747494782369816)) (node (node (lf 11879653543) (lf 125356540198966) (lf 11879653543) (lf 11879653543)) (node (lf 9076798002144061571270) (lf 138004682424342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139) (lf 117654858416152)))) (node (node (node (node (lf 286731) (lf 7527028272577902870556) (lf 286731) (lf 286731)) (node (lf 11879686285) (lf 8855446061760190873654) (lf 11879686285) (lf 11879686285)) (node (lf 15101272279) (lf 137999447359520) (lf 15101272279) (lf 15101272279)) (lf 3211535)) (node (node (lf 3288473613) (lf 8855464061865049227292) (lf 3288473613) (lf 3288473613)) (node (lf 34638710399019) (lf 15033172058) (lf 34638710399019) (lf 34638710399019)) (node (lf 1153045214430691488) (lf 630578719991365640) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3424597)) (node (node (lf 2214797321) (lf 7527109346167288709164) (lf 2214797321) (lf 2214797321)) (node (lf 125908377247941) (lf 8855446078252865290324) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584194661) (lf 1071961174851436564) (lf 7584194661) (lf 7584194661)) (lf 3473789)) (node (node (lf 15369314467) (lf 136351522422836) (lf 15369314467) (lf 15369314467)) (node (lf 6107603027) (lf 1130507969201946632) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 130853695717424) (lf 16712130743) (lf 16712130743)) (lf 1008905279020367896))) (node (node (node (lf 1409392645) (lf 7527091322972686172188) (lf 1409392645) (lf 1409392645)) (node (lf 62125695672337) (lf 126456320278586) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765561280206010400794) (lf 855777395541000234) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3522845)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 131956831289446) (lf 4094124077) (lf 4094124077)) (node (lf 13134604255219359170628) (lf 747672311913824264) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3318163)) (node (node (lf 1286173) (lf 8265060173910305767468) (lf 1286173) (lf 1286173)) (node (lf 14497136836) (lf 8855446079352376918102) (lf 14497136836) (lf 14497136836)) (node (lf 62129454063665) (lf 855766399552307222) (lf 62129454063665) (lf 62129454063665)) (lf 94564040146955)) (node (node (lf 1026919682631024772) (lf 1026919677798596660) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 102762974726248130400518164) (lf 1130500272888872972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 893021) (lf 8191327257303536304202) (lf 893021) (lf 893021)) (lf 954865381221548056))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094074901) (lf 1008908578226700346) (lf 4094074901) (lf 4094074901)) (node (lf 14832803997) (lf 1130512370872401982) (lf 14832803997) (lf 14832803997)) (lf 3211569)) (node (node (lf 117110136283269) (lf 131952670539816) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819316918) (lf 1008918473160212556) (lf 12819316918) (lf 12819316918)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191)) (lf 3178857)) (node (node (lf 8117414157133615939732) (lf 1035922479141044268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663170) (lf 1080990361923141722) (lf 1663170) (lf 1663170)) (node (lf 811059) (lf 7231979448788838760480) (lf 811059) (lf 811059)) (lf 15301640203)) (node (node (lf 1035927981128999074) (lf 9150666023434607001652) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 103367511432038939215151126) (lf 1130525562193559572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445858999802391134396) (lf 1117004865827602456))) (node (node (node (lf 81000834017446539126980612) (lf 954848890023739420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252682399910) (lf 136353133035596) (lf 135252682399910) (lf 135252682399910)) (node (lf 53332690051161) (lf 138004682817606) (lf 53332690051161) (lf 53332690051161)) (lf 3350935)) (node (node (lf 117659959222418) (lf 9150593959243499175976) (lf 117659959222418) (lf 117659959222418)) (node (lf 1613893) (lf 1080976068272013388) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 1071953477733056524) (lf 66527500738601) (lf 66527500738601)) (lf 3391859)) (node (node (lf 53328528744465) (lf 7896026217641687826484) (lf 53328528744465) (lf 53328528744465)) (node (lf 1062970472097415308) (lf 9150666049822886068324) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2040053) (lf 855775195645329446) (lf 2040053) (lf 2040053)) (lf 1008898681950502936)) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061472918) (lf 1130500273828397082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3285391) (lf 7114276888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150341751067296202780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450155) (lf 8855464076158700388406) (lf 1450155) (lf 1450155)) (node (lf 16711885013) (lf 138004682506272) (lf 16711885013) (lf 16711885013)) (lf 3195157)) (node (node (lf 5435957257) (lf 1116978477548781596) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 16107044954) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 7010429355525432049672) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 50031738724379) (lf 112161729380396) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 8855464092651374805076) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 999880488116797460) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 11611218053) (lf 7896161325630509187124) (lf 11611218053) (lf 11611218053)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 1117028512710705334) (lf 1071965575716585534) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 837769590141796376))) (node (node (node (lf 1122437) (lf 102265050841116) (lf 1122437) (lf 1122437)) (node (lf 1369155862660448272) (lf 918836584605384762) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6241869901) (lf 138000118448170) (lf 6241869901) (lf 6241869901)) (lf 3162407)) (node (node (lf 29139004497941) (lf 819747498272145448) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 136355548954736) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 7969849198544423469064) (lf 15906676933) (lf 15906676933)) (lf 3490145)) (node (node (lf 15944730714125) (lf 8855355984270085161004) (lf 15944730714125) (lf 15944730714125)) (node (lf 14497136776) (lf 1035945569153761366) (lf 14497136776) (lf 14497136776)) (node (lf 140753663541484) (lf 909809593470238742) (lf 140753663541484) (lf 140753663541484)) (lf 12080021511)) (node (node (lf 56628540153895) (lf 8412724202890844700724) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307415701) (lf 137998105182220) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105595) (lf 122052770775120) (lf 2105595) (lf 2105595)) (lf 1116994970222805016))) (node (node (node (lf 9740061028098951421958) (lf 7822338307344378200092) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1499191) (lf 9150611983537613340730) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 999903578733396030) (lf 6510338139) (lf 6510338139)) (lf 3522869)) (node (node (lf 954862087049461892) (lf 8855355982071061905448) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033746499) (lf 8412724216084984234060) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 7453151215494289850380) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391851)) (node (node (lf 2214846491) (lf 1008900881645305900) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 1026943867457142880) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 855771897110446112) (lf 2056437) (lf 2056437)) (lf 1080976068271767563)) (node (node (lf 57727649128487) (lf 8412553067204515938358) (lf 57727649128487) (lf 57727649128487)) (node (lf 122610110881943) (lf 1130494776001740822) (lf 122610110881943) (lf 122610110881943)) (lf 25636356158) (lf 1035944469373550616))) (node (node (node (lf 94568470126724) (lf 1008892084881145884) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691421737) (lf 125358553464916) (lf 3691421737) (lf 3691421737)) (node (lf 53332555800657) (lf 1130525565817438282) (lf 53332555800657) (lf 53332555800657)) (lf 3162439)) (node (node (lf 13745439023113) (lf 8855473075661373751336) (lf 13745439023113) (lf 13745439023113)) (node (lf 13758931139) (lf 8265105231896812109908) (lf 13758931139) (lf 13758931139)) (node (lf 13282196226605860028456) (lf 1071961174314565644) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375481)) (node (node (lf 15033704604) (lf 8412553066105004310580) (lf 15033704604) (lf 15033704604)) (node (lf 5302214727) (lf 138001997799494) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 7969849217236121141290) (lf 2023543) (lf 2023543)) (lf 819749693805658136)) (node (node (lf 10994736881380117200906) (lf 8486421108292781178934) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426882133) (lf 1130514567479771162) (lf 66526426882133) (lf 66526426882133)) (lf 3514795) (lf 123152416636952)))) (node (node (node (node (lf 1335443) (lf 774704904928591900) (lf 1335443) (lf 1335443)) (node (lf 1400999) (lf 1080963973644107830) (lf 1400999) (lf 1400999)) (node (lf 51133398212635) (lf 1130512369261789222) (lf 51133398212635) (lf 51133398212635)) (lf 3227927)) (node (node (lf 1204243) (lf 7527046293573482151976) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 15033253984) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 7969669054559328321544) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 85232590957988797898440714) (lf 123156845821996) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15503777987) (lf 1080980466318524500) (lf 15503777987) (lf 15503777987)) (node (lf 16175177901) (lf 8191075027137100775446) (lf 16175177901) (lf 16175177901)) (lf 3506559)) (node (node (lf 15369314437) (lf 954862084163272756) (lf 15369314437) (lf 15369314437)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164312) (lf 130854635044926) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 963870381587218456))) (node (node (node (lf 13221601413) (lf 837755299711893532) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833321) (lf 8412670162993851039802) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510321693) (lf 1130507971886301232) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 46732801122309) (lf 112161460944936) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107357) (lf 8412670172889455689804) (lf 12685107357) (lf 12685107357)) (node (lf 57731273252903) (lf 909801896888844296) (lf 57731273252903) (lf 57731273252903)) (lf 3391845)) (node (node (lf 85837127663780156267462668) (lf 8486457131592242069548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 58829979639883) (lf 1026943867054456922) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541424) (lf 7969714100451206758426) (lf 140753663541424) (lf 140753663541424)) (lf 12214255627)) (node (node (lf 10847144912192639614982) (lf 1026919678201331764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9003002017000365523092) (lf 1130488178797658132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105589) (lf 130856782725214) (lf 2105589) (lf 2105589)) (lf 737304))) (node (node (node (lf 221195) (lf 8412634117704157593628) (lf 221195) (lf 221195)) (node (lf 4228309015) (lf 116561923440716) (lf 4228309015) (lf 4228309015)) (node (lf 6376087639) (lf 138004682752062) (lf 6376087639) (lf 6376087639)) (lf 3473723)) (node (node (lf 47832447000599) (lf 8855392010868080934952) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 666609717644263436) (lf 62129454243941) (lf 62129454243941)) (lf 3539307)) (node (node (lf 4228112411) (lf 8855464070661142249516) (lf 4228112411) (lf 4228112411)) (node (lf 100344827939107644646129676) (lf 9150621011627589025888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056419) (lf 972865487422292000) (lf 2056419) (lf 2056419)) (lf 1026906483658555416)) (node (node (lf 3288670217) (lf 116560447045686) (lf 3288670217) (lf 3288670217)) (node (lf 122609976631495) (lf 1130514567211335702) (lf 122609976631495) (lf 122609976631495)) (lf 17248952545) (lf 117653784674328))) (node (node (node (lf 253969) (lf 1116978477548650524) (lf 253969) (lf 253969)) (node (lf 8120623145) (lf 136353669906516) (lf 8120623145) (lf 8120623145)) (node (lf 12986944728738600452128) (lf 16846274640) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195211)) (node (node (lf 1677910025) (lf 98967589650476) (lf 1677910025) (lf 1677910025)) (node (lf 125907840311491) (lf 1008922871206723668) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630362445917274154) (lf 7010438369321756573716) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 3473785)) (node (node (lf 2886000675) (lf 116560312827956) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192781) (lf 1130480481410842632) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 972870984980430890) (lf 8121147447) (lf 8121147447)) (lf 94564040146968)) (node (node (lf 26941055131661) (lf 8412670160794827784246) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882073) (lf 137999044902938) (lf 66526426882073) (lf 66526426882073)) (lf 3227913) (lf 1080989262411497496))))) (node (node (node (node (node (lf 155653) (lf 136347495776280) (lf 155653) (lf 155653)) (node (lf 11068532865974057410572) (lf 1008906378532306998) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 123709622509781) (lf 855771897982861344) (lf 123709622509781) (lf 123709622509781)) (lf 3244301)) (node (node (lf 9961593097067841011718) (lf 9150593952646429409308) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 8120508441) (lf 14362165334) (lf 8120508441) (lf 8120508441)) (node (lf 1013431976714764448) (lf 5460866824533992112136) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342673)) (node (node (lf 1677893641) (lf 819749697295401004) (lf 1677893641) (lf 1677893641)) (node (lf 15369674949) (lf 8412724220483030745172) (lf 15369674949) (lf 15369674949)) (node (lf 7315742821) (lf 8191075026037589147668) (lf 7315742821) (lf 7315742821)) (lf 3391869)) (node (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (node (lf 12396716473473078755344) (lf 1130494775062216712) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986667575) (lf 1071967773800349744) (lf 7986667575) (lf 7986667575)) (lf 12080021528))) (node (node (node (lf 872488965) (lf 810733701947621404) (lf 872488965) (lf 872488965)) (node (lf 1958079) (lf 12482986042) (lf 1958079) (lf 1958079)) (node (lf 12765570287955625001034) (lf 137999850209318) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277083)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 131956697071716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 720650714149552136) (lf 1876069) (lf 1876069)) (lf 3211615)) (node (node (lf 12483526811) (lf 136350985551916) (lf 12483526811) (lf 12483526811)) (node (lf 13356277897) (lf 1117010363385856086) (lf 13356277897) (lf 13356277897)) (node (lf 16175194343) (lf 855766397941694486) (lf 16175194343) (lf 16175194343)) (lf 918828887084204043)) (node (node (lf 1026919682631073954) (lf 963869283418030132) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 102762974726248130400632852) (lf 1130491476795719692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708437720) (lf 130854635241534) (lf 136905708437720) (lf 136905708437720)) (lf 1080963973643681816))) (node (node (node (lf 188423) (lf 10469720092) (lf 188423) (lf 188423)) (node (lf 1482805) (lf 1035930175722438714) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 1130525564072607792) (lf 15101305037) (lf 15101305037)) (lf 3457325)) (node (node (lf 99516339626117) (lf 125355600674856) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228341815) (lf 8265105227498765598796) (lf 4228341815) (lf 4228341815)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631)) (lf 3408231)) (node (node (lf 121506572230805) (lf 8265105209906579554348) (lf 121506572230805) (lf 121506572230805)) (node (lf 13691871426) (lf 1080989262411497562) (lf 13691871426) (lf 13691871426)) (node (lf 974931) (lf 765699904562872352) (lf 974931) (lf 974931)) (lf 737287)) (node (node (lf 127005875314855) (lf 9150620987438333214772) (lf 127005875314855) (lf 127005875314855)) (node (lf 48934106488855) (lf 1130500273425743892) (lf 48934106488855) (lf 48934106488855)) (lf 1941725) (lf 16107044888))) (node (node (node (lf 42334217805837) (lf 8265096193911231774748) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 126457528238156) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034212566) (lf 1130514570432561222) (lf 15034212566) (lf 15034212566)) (lf 3244351)) (node (node (lf 118209782145171) (lf 9150548923247225389096) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161633475) (lf 1035940071595622476) (lf 14161633475) (lf 14161633475)) (node (lf 66527500754985) (lf 7969687071156861091852) (lf 66527500754985) (lf 66527500754985)) (lf 3457393)) (node (node (lf 1318945) (lf 1116987273641803820) (lf 1318945) (lf 1318945)) (node (lf 1062962225558880396) (lf 9150621013826612281444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958565) (lf 1071953479477887014) (lf 958565) (lf 958565)) (lf 11274616856)) (node (node (lf 11342766217) (lf 126456051843126) (lf 11342766217) (lf 11342766217)) (node (lf 8191327264458147414166) (lf 1130491477735243802) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3219847) (lf 1080981565829988376)))) (node (node (node (node (lf 286739) (lf 7822176177757792567324) (lf 286739) (lf 286739)) (node (lf 12684992653) (lf 9150593966940080570422) (lf 12684992653) (lf 12684992653)) (node (lf 136904298930391) (lf 999887086058979360) (lf 136904298930391) (lf 136904298930391)) (lf 3244303)) (node (node (lf 5435957261) (lf 9150611967044938924060) (lf 5435957261) (lf 5435957261)) (node (lf 33539064422427) (lf 15301640282) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859683) (lf 7969624018563054534664) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 5972959257) (lf 7896044227642150830124) (lf 5972959257) (lf 5972959257)) (node (lf 117111747289221) (lf 9150593983432754987092) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584194637) (lf 130851816472596) (lf 7584194637) (lf 7584194637)) (lf 3506557)) (node (node (lf 12148121763) (lf 918833286070501428) (lf 12148121763) (lf 12148121763)) (node (lf 6107619411) (lf 1130514566271811592) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 7969876249829001691198) (lf 16577781975) (lf 16577781975)) (lf 1026919677798285336))) (node (node (node (lf 4630618117) (lf 7822239228152575868956) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227708629008) (lf 12483117114) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1810525) (lf 1130507971483648042) (lf 1810525) (lf 1810525)) (lf 3178785)) (node (node (lf 14161240211) (lf 7822239234749645635624) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 136354877866086) (lf 4094124061) (lf 4094124061)) (node (lf 13134604257418382426180) (lf 1071947979906400264) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375457)) (node (node (lf 18143888236565) (lf 8412634126500250615852) (lf 18143888236565) (lf 18143888236565)) (node (lf 118760544960648) (lf 9150593984532266614870) (lf 118760544960648) (lf 118760544960648)) (node (lf 1657386792527921232) (lf 1071961174985654294) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 94565113888779)) (node (node (lf 1026919682631073924) (lf 98963160776756) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 119311307530389) (lf 1130507969470382092) (lf 119311307530389) (lf 119311307530389)) (node (lf 892989) (lf 999917870841004112) (lf 892989) (lf 892989)) (lf 963872580610506776))) (node (node (node (lf 79790579942186610048679940) (lf 10469851164) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11363716799950764785684) (lf 9150593969139103825978) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14832738461) (lf 1130514569895690302) (lf 14832738461) (lf 14832738461)) (lf 3309873)) (node (node (lf 810733704834072708) (lf 136350717116456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 1026932871938129996) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295)) (lf 3228009)) (node (node (lf 8117414157133615939724) (lf 94565114265644) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1679437) (lf 1117019159478976602) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 855771895499833376) (lf 679987) (lf 679987)) (lf 868363)) (node (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (node (lf 119311441748167) (lf 138004682407956) (lf 119311441748167) (lf 119311441748167)) (lf 25636552798) (lf 963886874261880856))) (node (node (node (lf 112710479093893) (lf 8855392004271011168284) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252682399894) (lf 117661971955796) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332690018385) (lf 138002265931850) (lf 53332690018385) (lf 53332690018385)) (lf 3547567)) (node (node (lf 14362787991) (lf 8486529186987256873000) (lf 14362787991) (lf 14362787991)) (node (lf 55531042086981) (lf 1117004865827848268) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642281) (lf 7231979437793722482700) (lf 66528037642281) (lf 66528037642281)) (lf 3424627)) (node (node (lf 10625473221738958618640) (lf 8855256909476329340980) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436465227) (lf 1117019159479009382) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 1071961176059396134) (lf 2007269) (lf 2007269)) (lf 92366090600472)) (node (node (lf 58827831877675) (lf 7822338321638029361206) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798001593970114710) (lf 1130507970409906202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163) (lf 136347495645208)))) (node (node (node (node (lf 1204357) (lf 6641602571436743295004) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 9150611981338590085174) (lf 1450151) (lf 1450151)) (node (lf 16711950553) (lf 1130496976098770982) (lf 16711950553) (lf 16711950553)) (lf 3227925)) (node (node (lf 3288604689) (lf 9150666010240467468316) (lf 3288604689) (lf 3288604689)) (node (lf 11584834534455804051498) (lf 16643981402) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 7181459523) (lf 7969660047360073564168) (lf 7181459523) (lf 7181459523)) (lf 3408215)) (node (node (lf 85231410240267290920763402) (lf 116559775957036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027664488512300269574) (lf 9150611997831264501844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315497005) (lf 1071978767037743124) (lf 7315497005) (lf 7315497005)) (lf 3408255)) (node (node (lf 15369347241) (lf 954862083089530932) (lf 15369347241) (lf 15369347241)) (node (lf 14430134467) (lf 137997836943368) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7969903271426765963326) (lf 2039929) (lf 2039929)) (lf 12214255640))) (node (node (node (lf 13221568645) (lf 7527109337371195686940) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 8486421110491804434490) (lf 11879686313) (lf 11879686313)) (node (lf 6241869853) (lf 1130522265135022122) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (node (lf 11658617006051033448476) (lf 7896161338824648720460) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1099008066820260036) (lf 1071961174046130184) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3514795)) (node (node (lf 33537051025429) (lf 9150503889449974857772) (lf 33537051025429) (lf 33537051025429)) (node (lf 14497120392) (lf 9150621006130030886998) (lf 14497120392) (lf 14497120392)) (node (lf 1153054011731837104) (lf 1071975468637028374) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 12080021515)) (node (node (lf 10846928731713944436742) (lf 1008905279691817012) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9003002018649834406084) (lf 1130525561656688652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 999917871512141912) (lf 2056429) (lf 2056429)) (lf 13690830872))) (node (node (node (lf 11342520453) (lf 7896125283639350624284) (lf 11342520453) (lf 11342520453)) (node (lf 4228309043) (lf 9150620990736868098106) (lf 4228309043) (lf 4228309043)) (node (lf 6510338135) (lf 1130525565012131902) (lf 6510338135) (lf 6510338135)) (lf 3211577)) (node (node (lf 7822230220957683957892) (lf 9150503887250951602216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5570650179) (lf 8486511192379956658252) (lf 5570650179) (lf 5570650179)) (node (lf 1108012517094375590) (lf 666609716033650700) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441003)) (node (node (lf 2214846487) (lf 8855446056262632734764) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 8855464099248444571744) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1071961175656742944) (lf 2056439) (lf 2056439)) (lf 131948912394251)) (node (node (lf 2751782921) (lf 837769593363054646) (lf 2751782921) (lf 2751782921)) (node (lf 135804250415303) (lf 1130496975025029142) (lf 135804250415303) (lf 135804250415303)) (lf 210014640521278) (lf 116555346771992))) (node (node (node (lf 112160656171140) (lf 1026906483659063324) (lf 112160656171140) (lf 112160656171140)) (node (lf 3691421721) (lf 126458065109076) (lf 3691421721) (lf 3691421721)) (node (lf 53332287299617) (lf 138002266128458) (lf 53332287299617) (lf 53332287299617)) (lf 3211591)) (node (node (lf 1677910037) (lf 9150620980841263448104) (lf 1677910037) (lf 1677910037)) (node (lf 14295802051) (lf 963886875604074580) (lf 14295802051) (lf 14295802051)) (node (lf 58830516477995) (lf 8191327223218675843084) (lf 58830516477995) (lf 58830516477995)) (lf 3408249)) (node (node (lf 1835169) (lf 8486340042399976734772) (lf 1835169) (lf 1835169)) (node (lf 6375989323) (lf 138002266234954) (lf 6375989323) (lf 6375989323)) (node (lf 991351) (lf 8191210146121038413866) (lf 991351) (lf 991351)) (lf 837764092583575576)) (node (node (lf 102266125508770) (lf 7896161326730020814902) (lf 102266125508770) (lf 102266125508770)) (node (lf 48934106603545) (lf 137999044706330) (lf 48934106603545) (lf 48934106603545)) (lf 3383707) (lf 1080987063388209176)))) (node (node (node (node (lf 1597587) (lf 8855211860285916020764) (lf 1597587) (lf 1597587)) (node (lf 1564843) (lf 9150666024534118629430) (lf 1564843) (lf 1564843)) (node (lf 52232909905995) (lf 1130514568285077542) (lf 52232909905995) (lf 52232909905995)) (lf 3277079)) (node (node (lf 1543675923) (lf 8412490009113151242280) (lf 1543675923) (lf 1543675923)) (node (lf 1126004373065261226) (lf 131956428636256) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 15369789603) (lf 675614717875765256) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 85232590957989897410068490) (lf 125355869110316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503909063) (lf 1117009263874359380) (lf 15503909063) (lf 15503909063)) (node (lf 15906676941) (lf 720658410730946582) (lf 15906676941) (lf 15906676941)) (lf 94560952975371)) (node (node (lf 12148121733) (lf 8855392017465150701620) (lf 12148121733) (lf 12148121733)) (node (lf 48933972369477) (lf 1130484879725854732) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956299993) (lf 8191327250706466537534) (lf 141303956299993) (lf 141303956299993)) (lf 1008906378532012056))) (node (node (node (lf 1220741) (lf 8855274910680699322396) (lf 1220741) (lf 1220741)) (node (lf 131953275011240) (lf 954865382698156090) (lf 131953275011240) (lf 131953275011240)) (node (lf 6241820749) (lf 1130512369932877872) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 83417800140907063963435012) (lf 116559507521576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058221) (lf 8486457149184428113996) (lf 12685058221) (lf 12685058221)) (node (lf 13208400238713586335814) (lf 1071975467697504264) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3424613)) (node (node (lf 85837127663781805736230924) (lf 954857686116761644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 58829979607107) (lf 1035951066443415642) (lf 58829979607107) (lf 58829979607107)) (node (lf 140753663525040) (lf 7231979445490303877146) (lf 140753663525040) (lf 140753663525040)) (lf 12482723847)) (node (node (lf 100616656707747) (lf 8855464075059188760628) (lf 100616656707747) (lf 100616656707747)) (node (lf 9003002018649834291348) (lf 720657312091734036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105581) (lf 15033171992))) (node (node (node (lf 352267) (lf 8486421093999130017820) (lf 352267) (lf 352267)) (node (lf 3691307031) (lf 117661435084876) (lf 3691307031) (lf 3691307031)) (node (lf 6376087631) (lf 1130512371275055172) (lf 6376087631) (lf 6376087631)) (lf 3506491)) (node (node (lf 84022336846697872777953286) (lf 9150539916047970631720) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 1071938084570038284) (lf 66527500755045) (lf 66527500755045)) (lf 3285391)) (node (node (lf 6375596059) (lf 9150611975841031946284) (lf 6375596059) (lf 6375596059)) (node (lf 112713566560397) (lf 1080987063388291168) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 999887085186564128) (lf 2056403) (lf 2056403)) (lf 85769020735512)) (node (node (lf 7046832169) (lf 117659958689846) (lf 7046832169) (lf 7046832169)) (node (lf 122609976631447) (lf 137998776270870) (lf 122609976631447) (lf 122609976631447)) (lf 141303889133792) (lf 1008923970718318616))) (node (node (node (lf 647185) (lf 8412724189696705167388) (lf 647185) (lf 647185)) (node (lf 8120623129) (lf 14362034262) (lf 8120623129) (lf 8120623129)) (node (lf 12986944727638820388896) (lf 138003205652568) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260747)) (node (node (lf 48929945346057) (lf 7822230229749414133804) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182403) (lf 1026937269984641108) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355929156955920744490) (lf 7969669061156398088212) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506553)) (node (node (lf 3422904355) (lf 117659824472116) (lf 3422904355) (lf 3422904355)) (node (lf 12396644407632502292496) (lf 1130484879457419272) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974951) (lf 1071978768514138154) (lf 974951) (lf 974951)) (lf 1008900880973791256)) (node (node (lf 59926672416811) (lf 954863183674900534) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526963769429) (lf 138004682457114) (lf 66526963769429) (lf 66526963769429)) (lf 3260681) (lf 1117018059967332376))))) (node (node (node (node (node (lf 286725) (lf 1117024657037197336) (lf 286725) (lf 286725)) (node (lf 11611234445) (lf 1116992771199811638) (lf 11611234445) (lf 11611234445)) (node (lf 14564384981) (lf 1130507970812559392) (lf 14564384981) (lf 14564384981)) (lf 3293453)) (node (node (lf 1140957193) (lf 8486529180390187106332) (lf 1140957193) (lf 1140957193)) (node (lf 1405189058061565992) (lf 131955757547606) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1153045214564941984) (lf 7231754255613330292744) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375445)) (node (node (lf 48929945329673) (lf 8855256905078282829868) (lf 48929945329673) (lf 48929945329673)) (node (lf 14295801989) (lf 8486511196778003169364) (lf 14295801989) (lf 14295801989)) (node (lf 7315742797) (lf 720657311219318804) (lf 7315742797) (lf 7315742797)) (lf 3416479)) (node (node (lf 11611218083) (lf 12080463924) (lf 11611218083) (lf 11611218083)) (node (lf 1728595) (lf 1130496974085505032) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 972874283515314224) (lf 16712130791) (lf 16712130791)) (lf 954862082686615576))) (node (node (node (lf 1409359877) (lf 8855247889082935050268) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625000986) (lf 138004682555430) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3440925)) (node (node (lf 14161191059) (lf 8855247895680004816936) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 136354743648356) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 6494001586253917896712) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244383)) (node (node (lf 102265051635858) (lf 7822338316140471222316) (lf 102265051635858) (lf 102265051635858)) (node (lf 14564253833) (lf 8412724221582542372950) (lf 14564253833) (lf 14564253833)) (node (lf 16108085478) (lf 7969849206241004863510) (lf 16108085478) (lf 16108085478)) (lf 954857684640038923)) (node (node (lf 1026915284316078212) (lf 8855401024664405458996) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 102762974708232082422267924) (lf 1130494775330652172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140754200461528) (lf 130855037894724) (lf 140754200461528) (lf 140754200461528)) (lf 1116992771199516696))) (node (node (node (lf 319495) (lf 123155772080156) (lf 319495) (lf 319495)) (node (lf 4094074931) (lf 1080966172667232314) (lf 4094074931) (lf 4094074931)) (node (lf 15101304989) (lf 138000521297968) (lf 15101304989) (lf 15101304989)) (lf 3522861)) (node (node (lf 117108525670533) (lf 126455112319016) (lf 117108525670533) (lf 117108525670533)) (node (lf 1432179320012849182) (lf 8855401037858544992332) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 135805726941383) (lf 6124985642184786214924) (lf 135805726941383) (lf 135805726941383)) (lf 3424615)) (node (node (lf 88521223348365) (lf 963864885371519020) (lf 88521223348365) (lf 88521223348365)) (node (lf 1671371) (lf 1117018059967332442) (lf 1671371) (lf 1671371)) (node (lf 974899) (lf 7010555469509138186272) (lf 974899) (lf 974899)) (lf 737291)) (node (node (lf 127005875298467) (lf 1080962874132480052) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232641372183) (lf 1130507970007253012) (lf 52232641372183) (lf 52232641372183)) (lf 1941693) (lf 16643981336))) (node (node (node (lf 80999653353768227677749252) (lf 8412670146501176623132) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135801968320663) (lf 13691076684) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827030) (lf 138001997496390) (lf 1827030) (lf 1827030)) (lf 3277119)) (node (node (lf 12215050386) (lf 1080956277062582312) (lf 12215050386) (lf 12215050386)) (node (lf 15235375299) (lf 8855473095452583051340) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 7969714092754625363980) (lf 66528037642341) (lf 66528037642341)) (lf 3482023)) (node (node (lf 53328528793625) (lf 9150666019036560490540) (lf 53328528793625) (lf 53328528793625)) (node (lf 1062970472097464460) (lf 1080989262411546724) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 958549) (lf 7969849215037097885734) (lf 958549) (lf 958549)) (lf 954855485616750616)) (node (node (lf 11879653513) (lf 12214681654) (lf 11879653513) (lf 11879653513)) (node (lf 9076798002144061571222) (lf 1130494776270176282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3252619) (lf 1117010363385823256)))) (node (node (node (node (lf 548883) (lf 756690505345335324) (lf 548883) (lf 548883)) (node (lf 15906218125) (lf 8486529194683838267446) (lf 15906218125) (lf 15906218125)) (node (lf 16711885015) (lf 1130525562998865952) (lf 16711885015) (lf 16711885015)) (lf 3260687)) (node (node (lf 2214731785) (lf 9150620974244193681436) (lf 2214731785) (lf 2214731785)) (node (lf 34638576115755) (lf 15435874394) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 5534689829625983565832) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 5972893705) (lf 837764094731173932) (lf 5972893705) (lf 5972893705)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584194605) (lf 972858890352525332) (lf 7584194605) (lf 7584194605)) (lf 3539325)) (node (node (lf 15369412771) (lf 8265060178308352278580) (lf 15369412771) (lf 15369412771)) (node (lf 14430150867) (lf 137997836746760) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 1071964476204941374) (lf 16577781943) (lf 16577781943)) (lf 98963160465432))) (node (node (node (lf 9463472261) (lf 8264961085922410414108) (lf 9463472261) (lf 9463472261)) (node (lf 1369155862660481064) (lf 131953878499386) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 6510321755) (lf 1130512369530224682) (lf 6510321755) (lf 6510321755)) (lf 3244321)) (node (node (lf 1220629) (lf 8412535045109425029160) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 16107044970) (lf 4094074925) (lf 4094074925)) (node (lf 13134604257418583777348) (lf 7969786148149640167432) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3408225)) (node (node (lf 18143888236557) (lf 8486421102795223040044) (lf 18143888236557) (lf 18143888236557)) (node (lf 13289160840) (lf 8855464093750886432854) (lf 13289160840) (lf 13289160840)) (node (lf 1657386792527921200) (lf 7453367393773962166294) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 1080958476085461003)) (node (node (lf 1368103) (lf 1080962874132348980) (lf 1368103) (lf 1368103)) (node (lf 117112149942421) (lf 1130512367516958732) (lf 117112149942421) (lf 117112149942421)) (node (lf 761917) (lf 118754235842640) (lf 761917) (lf 761917)) (lf 102260621656088))) (node (node (node (lf 9739988966106397196292) (lf 131951865233436) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12685058197) (lf 1026922976736215098) (lf 12685058197) (lf 12685058197)) (node (lf 1826911) (lf 138001460625470) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 954848892909928580) (lf 7822338313941447966760) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 112157300310092) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 7231790286609372577804) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309929)) (node (node (lf 8117414155484147122316) (lf 1080958476085837868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388921925) (lf 131948912394330) (lf 44535388921925) (lf 44535388921925)) (node (lf 13651122103079349665842) (lf 7969849211738563002400) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 112156226453511)) (node (node (lf 3288670247) (lf 7527109351664846848054) (lf 3288670247) (lf 3288670247)) (node (lf 119311441748119) (lf 1130488178931875862) (lf 119311441748119) (lf 119311441748119)) (lf 25636552766) (lf 1008922871206674456))) (node (node (node (lf 112711552835717) (lf 9150539909450900865052) (lf 112711552835717) (lf 112711552835717)) (node (lf 135252212498582) (lf 14227816532) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332690018337) (lf 1130522267282505802) (lf 53332690018337) (lf 53332690018337)) (lf 3178821)) (node (node (lf 117659959222418) (lf 8855464068462118993960) (lf 117659959222418) (lf 117659959222418)) (node (lf 11953868503918561476612) (lf 9150666036628746534988) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282160193960349040680) (lf 7453340366678639755276) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473779)) (node (node (lf 10625756950164884619280) (lf 102266661453876) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436465223) (lf 9150666050922397696102) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 130853024628774) (lf 2007253) (lf 2007253)) (lf 1116985074618007576)) (node (node (lf 10994520700901422022666) (lf 918834385582129206) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1777753) (lf 1130511268944838682) (lf 1777753) (lf 1777753)) (lf 3449251) (lf 1026943867054456856)))) (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (node (lf 1564849) (lf 8855473083357955145782) (lf 1564849) (lf 1564849)) (node (lf 1117015867454570708) (lf 1130500274633703462) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162391)) (node (node (lf 5436088337) (lf 6715389554328785485864) (lf 5436088337) (lf 5436088337)) (node (lf 11584834534455804051482) (lf 125359358771296) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 7181459491) (lf 5903633718300100444168) (lf 7181459491) (lf 7181459491)) (lf 3424599)) (node (node (lf 85232590831888008332066826) (lf 117659287601196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736546106338197510) (lf 1035944469642133588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 7010483406417541988374) (lf 16175177957) (lf 16175177957)) (lf 3441023)) (node (node (lf 12148088965) (lf 8265096207105371308084) (lf 12148088965) (lf 12148088965)) (node (lf 14430134419) (lf 138004682309640) (lf 14430134419) (lf 14430134419)) (node (lf 8121147497) (lf 1071967774739873854) (lf 8121147497) (lf 8121147497)) (lf 918834384642424856))) (node (node (node (lf 10000375941) (lf 837755298638151708) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 954865381624414266) (lf 16174686381) (lf 16174686381)) (node (lf 6510321749) (lf 1130525563669954602) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 46732801155093) (lf 837761895707918376) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 954875277229064268) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 7453367386077380771848) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 18143888187405) (lf 8265096202707324796972) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 1080981565830152278) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 1071978767171960854) (lf 132507124990128) (lf 132507124990128)) (lf 837769590141796359)) (node (node (lf 10847144904496058220550) (lf 8855446060660679245876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9003002018649834406036) (lf 138004682342412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 1071978771601145944) (lf 2056413) (lf 2056413)) (lf 14227767320))) (node (node (node (lf 11275411588) (lf 918820091930968092) (lf 11275411588) (lf 11275411588)) (node (lf 3691405335) (lf 1080966172667363386) (lf 3691405335) (lf 3691405335)) (node (lf 6510338127) (lf 138001460822078) (lf 6510338127) (lf 6510338127)) (lf 3359035)) (node (node (lf 954862087519248516) (lf 7896161319033439420456) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 13356277955) (lf 1008918473831350348) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 7969660049559096819724) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457387)) (node (node (lf 4228128799) (lf 9150593961442522431532) (lf 4228128799) (lf 4228128799)) (node (lf 44535388872717) (lf 9150612004428334268512) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 87967910199328) (lf 2023651) (lf 2023651)) (lf 774704900767711256)) (node (node (lf 7046766631) (lf 8855274924974350483510) (lf 7046766631) (lf 7046766631)) (node (lf 119311441649815) (lf 1130500273559961622) (lf 119311441649815) (lf 119311441649815)) (lf 17249018097) (lf 1080980466318344216))) (node (node (node (lf 112161729912964) (lf 85769021243420) (lf 112161729912964) (lf 112161729912964)) (node (lf 8120623157) (lf 14227947604) (lf 8120623157) (lf 8120623157)) (node (lf 12986944728738600517712) (lf 138004682850378) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)) (node (node (lf 18143619768329) (lf 1116985074618548264) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369543875) (lf 8855401042256591503444) (lf 15369543875) (lf 15369543875)) (node (lf 1630362445917470794) (lf 972854492306014220) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3424633)) (node (node (lf 15033704604) (lf 837768493851426868) (lf 15033704604) (lf 15033704604)) (node (lf 6375989319) (lf 138003608412254) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 855777394668585002) (lf 8121147495) (lf 8121147495)) (lf 11543085080)) (node (node (lf 1417261) (lf 954863182601158710) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 1130522264061280282) (lf 66526963769431) (lf 66526963769431)) (lf 3178761) (lf 1117015860944044056)))) (node (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (node (lf 1958059) (lf 112162668904506) (lf 1958059) (lf 1958059)) (node (lf 52232909905947) (lf 137999850012710) (lf 52232909905947) (lf 52232909905947)) (lf 3293463)) (node (node (lf 1812111379) (lf 774711501998358568) (lf 1812111379) (lf 1812111379)) (node (lf 1126004373065261210) (lf 136354475212896) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15504007363) (lf 7969687068957837836296) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 102814874558611) (lf 126455380754476) (lf 102814874558611) (lf 102814874558611)) (node (lf 127008023044291) (lf 9150666041026793046100) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 7969741119849947774998) (lf 15906676909) (lf 15906676909)) (lf 196615)) (node (node (lf 15369412781) (lf 9150539922645040398388) (lf 15369412781) (lf 15369412781)) (node (lf 46734814781461) (lf 1130485979237498892) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284696) (lf 972881980096708670) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1026920777309929496))) (node (node (node (lf 13221666949) (lf 112160655638556) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 9150539925943575281722) (lf 3691421747) (lf 3691421747)) (node (lf 6241820701) (lf 1130514568956166192) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058205) (lf 954875278302806092) (lf 12685058205) (lf 12685058205)) (node (lf 13208400238713586335782) (lf 130851011362824) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3457381)) (node (node (lf 88521223397525) (lf 8855392013067104190508) (lf 88521223397525) (lf 88521223397525)) (node (lf 99739700883462732043010058) (lf 123152416637018) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974965) (lf 1071961175254089754) (lf 974965) (lf 974965)) (lf 12482723851)) (node (node (lf 127004935774371) (lf 9150611980239078457396) (lf 127004935774371) (lf 127004935774371)) (node (lf 1761367) (lf 1130491477332590612) (lf 1761367) (lf 1761367)) (lf 2105565) (lf 15301640216))) (node (node (node (lf 614411) (lf 918820093004709916) (lf 614411) (lf 614411)) (node (lf 34638307680295) (lf 13690945612) (lf 34638307680295) (lf 34638307680295)) (node (lf 105784551419033653416149022) (lf 138001863278660) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522875)) (node (node (lf 84023517438318590189256710) (lf 8265105207707556298792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624729795) (lf 1026932872340865100) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 7231799293808627335180) (lf 57731273498665) (lf 57731273498665)) (lf 3375473)) (node (node (lf 4228112407) (lf 1035922479409578028) (lf 4228112407) (lf 4228112407)) (node (lf 130305886871693) (lf 1117015860944126048) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 130852621975584) (lf 1859795) (lf 1859795)) (lf 1080949679992307736)) (node (node (lf 57727649128457) (lf 12214550582) (lf 57727649128457) (lf 57727649128457)) (node (lf 135804653068487) (lf 1130522263792844822) (lf 135804653068487) (lf 135804653068487)) (lf 3162371) (lf 1026938369496236056))) (node (node (node (lf 253963) (lf 8486511165991677591580) (lf 253963) (lf 253963)) (node (lf 3557105689) (lf 123159664394326) (lf 3557105689) (lf 3557105689)) (node (lf 123710025179297) (lf 138004682965080) (lf 123710025179297) (lf 123710025179297)) (lf 3490125)) (node (node (lf 5972893719) (lf 8486313016404165951532) (lf 5972893719) (lf 5972893719)) (node (lf 14295867589) (lf 1035944469373599828) (lf 14295867589) (lf 14295867589)) (node (lf 1630361895557480490) (lf 8191029990041315360788) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075)) (node (node (lf 1368227) (lf 12080332852) (lf 1368227) (lf 1368227)) (node (lf 12396716465226540220432) (lf 1130485978969063432) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974935) (lf 7969849220534656024624) (lf 974935) (lf 974935)) (lf 94565113888792)) (node (node (lf 33538124898317) (lf 9150539923744552026166) (lf 33538124898317) (lf 33538124898317)) (node (lf 53332287332377) (lf 1130494776672829472) (lf 53332287332377) (lf 53332287332377)) (lf 3293449) (lf 126450951569432))))) (node (node (node (node (node (lf 548869) (lf 92369446043676) (lf 548869) (lf 548869)) (node (lf 15906218155) (lf 1008906379203444790) (lf 15906218155) (lf 15906218155)) (node (lf 136903762043093) (lf 1130514567882424352) (lf 136903762043093) (lf 136903762043093)) (lf 3162383)) (node (node (lf 2214731789) (lf 1026906484061798428) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 7453115184498247565320) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391829)) (node (node (lf 5972893717) (lf 102266124582956) (lf 5972893717) (lf 5972893717)) (node (lf 15369543813) (lf 1008922871877861460) (lf 15369543813) (lf 15369543813)) (node (lf 7315742765) (lf 1071944682176774164) (lf 7315742765) (lf 7315742765)) (lf 3441021)) (node (node (lf 12148088995) (lf 131953475846196) (lf 12148088995) (lf 12148088995)) (node (lf 5839167571) (lf 1130500272620437512) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 1071975470381858864) (lf 16712130775) (lf 16712130775)) (lf 963869282075574296))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 62125695672361) (lf 125356808634426) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765570287955624935450) (lf 1130500274902138922) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3490077)) (node (node (lf 10403111059) (lf 6863008542915004121128) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 15435907174) (lf 4094124085) (lf 4094124085)) (node (lf 13134604257418583777378) (lf 7969741112153366380552) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3293535)) (node (node (lf 12483518610) (lf 918828888023990316) (lf 12483518610) (lf 12483518610)) (node (lf 14564237449) (lf 8486511197877514797142) (lf 14564237449) (lf 14564237449)) (node (lf 1974385) (lf 8191210135125922136086) (lf 1974385) (lf 1974385)) (lf 963864884028997643)) (node (node (lf 1026919682362589316) (lf 1008905279020679220) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 102762974726246480931749908) (lf 1130496974353940492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056379) (lf 130855172112454) (lf 2056379) (lf 2056379)) (lf 12482723864))) (node (node (node (lf 581639) (lf 125354795368476) (lf 581639) (lf 581639)) (node (lf 3557187605) (lf 1116994970223067194) (lf 3557187605) (lf 3557187605)) (node (lf 14832804045) (lf 138004682637360) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 117110136348821) (lf 11275157544) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325111) (lf 9150548943038434689100) (lf 12819325111) (lf 12819325111)) (node (lf 135805726941351) (lf 6272559594774731063308) (lf 135805726941351) (lf 135805726941351)) (lf 3457383)) (node (node (lf 103914654638221) (lf 9150548925446248644652) (lf 103914654638221) (lf 103914654638221)) (node (lf 13691871426) (lf 126450951569498) (lf 13691871426) (lf 13691871426)) (node (lf 811091) (lf 792721502327144480) (lf 811091) (lf 811091)) (lf 15033171979)) (node (node (lf 15503646887) (lf 1116991671688314932) (lf 15503646887) (lf 15503646887)) (node (lf 103367511432038939215151174) (lf 1130514567077117972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1810621) (lf 1080976068271767576))) (node (node (node (lf 81000833945388945089052676) (lf 8486457122796149047324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104465886920854) (lf 131955086458956) (lf 104465886920854) (lf 104465886920854)) (node (lf 1843297) (lf 1130525565549002822) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 14362534034) (lf 1116985074618417192) (lf 14362534034) (lf 14362534034)) (node (lf 8338874188302428700867) (lf 9150621000632472748108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227497) (lf 7453250294686092181516) (lf 62129454227497) (lf 62129454227497)) (lf 3359091)) (node (node (lf 53328528777241) (lf 100067638165556) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854107422429315212) (lf 1117018059967381604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 8191210143922015158310) (lf 958517) (lf 958517)) (lf 963862685005709336)) (node (node (lf 96768366002312) (lf 131953610063926) (lf 96768366002312) (lf 96768366002312)) (node (lf 9076770979996205891734) (lf 1130496975293464602) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675) (lf 123151745499160)))) (node (node (node (node (lf 548899) (lf 8264898035527627112476) (lf 548899) (lf 548899)) (node (lf 8707709976289488486540) (lf 1026920777712959542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272277) (lf 137999447556128) (lf 15101272277) (lf 15101272277)) (lf 3293455)) (node (node (lf 3288473609) (lf 1080949679992946716) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115739) (lf 868442) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 5903624711100845686792) (lf 7181475939) (lf 7181475939)) (lf 3539285)) (node (node (lf 1269787) (lf 837764095804915756) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 1026937270387376212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693645) (lf 1071975468502810644) (lf 7315693645) (lf 7315693645)) (lf 3359103)) (node (node (lf 12148121769) (lf 9150503893848021368884) (lf 12148121769) (lf 12148121769)) (node (lf 14295916739) (lf 1130522262853320712) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 7969885257028256448574) (lf 16577650871) (lf 16577650871)) (lf 1080962874132037656))) (node (node (node (lf 10000343173) (lf 8855256896282189807644) (lf 10000343173) (lf 10000343173)) (node (lf 11216124826914660876304) (lf 136351925076026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6241869909) (lf 1130514568553513002) (lf 6241869909) (lf 6241869909)) (lf 3277089)) (node (node (lf 46732801122323) (lf 8486322021404397453352) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094074909) (lf 16643981418) (lf 4094074909) (lf 4094074909)) (node (lf 15369789637) (lf 792708308187611144) (lf 15369789637) (lf 15369789637)) (lf 3440993)) (node (node (lf 33537319477275) (lf 918828889097732140) (lf 33537319477275) (lf 33537319477275)) (node (lf 118760544960648) (lf 9150611998930776129622) (lf 118760544960648) (lf 118760544960648)) (node (lf 1657386792527724592) (lf 882787995705966614) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1116987273641295883)) (node (node (lf 56627600613411) (lf 1116991671688183860) (lf 56627600613411) (lf 56627600613411)) (node (lf 121510599237781) (lf 1130514566540247052) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711431637323710524) (lf 130856379940944) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 1008908577555300376))) (node (node (node (lf 9740061023700435124228) (lf 136349911810076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134153036538004) (lf 8855464078357723643962) (lf 134153036538004) (lf 134153036538004)) (node (lf 53332690034775) (lf 1130522266477199422) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 954862087519248530) (lf 8265060171711282511912) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5033730115) (lf 1117004865827717196) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 7305577262904345001996) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359083)) (node (node (lf 8117414157133615890572) (lf 1116987273641672748) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132727140427) (lf 136347495776346) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023669) (lf 8191210140623480274976) (lf 2023669) (lf 2023669)) (lf 112157300195339)) (node (node (lf 26940786663433) (lf 837769592289312822) (lf 26940786663433) (lf 26940786663433)) (node (lf 122610110881991) (lf 1130491477466808342) (lf 122610110881991) (lf 122610110881991)) (lf 210014640521278) (lf 1026937269984591896))) (node (node (node (lf 112711552966797) (lf 9150548916650155622428) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220062870) (lf 123159530176596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332689952801) (lf 999910175803162698) (lf 53332689952801) (lf 53332689952801)) (lf 3195205)) (node (node (lf 18143619768341) (lf 9150611973642008690728) (lf 18143619768341) (lf 18143619768341)) (node (lf 11953940561512599404548) (lf 963886874530332756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004648) (lf 7969849200743446724620) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3252619)) (node (node (lf 1319068) (lf 7822257255745224917044) (lf 1319068) (lf 1319068)) (node (lf 6376005711) (lf 1117024657037197418) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 1071953479746322474) (lf 2007221) (lf 2007221)) (lf 810742494416699416)) (node (node (lf 10994736873683535806474) (lf 8265060179407863906358) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53332287348821) (lf 1130512368456482842) (lf 53332287348821) (lf 53332287348821)) (lf 3482023) (lf 1035951066443415576)))) (node (node (node (node (lf 1597573) (lf 7822194192156302082076) (lf 1597573) (lf 1597573)) (node (lf 1958065) (lf 9150620988537844842550) (lf 1958065) (lf 1958065)) (node (lf 52233044189211) (lf 1130507971215212582) (lf 52233044189211) (lf 52233044189211)) (lf 3211543)) (node (node (lf 5436219409) (lf 94569274638376) (lf 5436219409) (lf 5436219409)) (node (lf 11584825526706189451290) (lf 126458870415456) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15504023779) (lf 7010438362724686807048) (lf 15504023779) (lf 15504023779)) (lf 3490135)) (node (node (lf 85232590957989897477251082) (lf 11543461932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14430036163) (lf 9150621005030519259220) (lf 14430036163) (lf 14430036163)) (node (lf 16175177933) (lf 7969714098252183502870) (lf 16175177933) (lf 16175177933)) (lf 3473791)) (node (node (lf 15369412777) (lf 8412670159695316156468) (lf 15369412777) (lf 15369412777)) (node (lf 963886882651390098) (lf 666609718516678668) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121032793) (lf 972881979022901310) (lf 8121032793) (lf 8121032793)) (lf 954863182198259736))) (node (node (node (lf 1155205) (lf 8412553052910864777244) (lf 1155205) (lf 1155205)) (node (lf 16174686377) (lf 8265096210403906191418) (lf 16174686377) (lf 16174686377)) (node (lf 6510321741) (lf 138004682588202) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 46732801187861) (lf 9150422822457658785832) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 8265096220299510841420) (lf 12685107373) (lf 12685107373)) (node (lf 65427989127239) (lf 882780299124572168) (lf 65427989127239) (lf 65427989127239)) (lf 3375461)) (node (node (lf 85837127663781805736280084) (lf 8412670155297269645356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979623499) (lf 1117010363385987158) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153054011731837104) (lf 130851950886934) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 12214255623)) (node (node (lf 10847144912192706764806) (lf 9150593965840568942644) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9002984002601856041108) (lf 1130485979774369812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 130856380072024) (lf 2056381) (lf 2056381)) (lf 14362001432))) (node (node (node (lf 106507) (lf 8265060165114212745244) (lf 106507) (lf 106507)) (node (lf 4228309031) (lf 9150666026733141884986) (lf 4228309031) (lf 4228309031)) (node (lf 6510338079) (lf 130854635348030) (lf 6510338079) (lf 6510338079)) (lf 3391803)) (node (node (lf 1237015) (lf 8265096200508301541416) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 8855446073854818779212) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506539)) (node (node (lf 2080595991) (lf 1026915280154820652) (lf 2080595991) (lf 2080595991)) (node (lf 100344827939109294114947084) (lf 1035951066711900256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023635) (lf 8191327234213792120864) (lf 2023635) (lf 2023635)) (lf 10469212184)) (node (node (lf 57727112241161) (lf 112162400469046) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804250415255) (lf 1130507970141470742) (lf 135804250415255) (lf 135804250415255)) (lf 17249018081) (lf 1117009263874179096))) (node (node (node (lf 918828892453707908) (lf 1080949679992815644) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691323417) (lf 131955623329876) (lf 3691323417) (lf 3691323417)) (node (lf 12986944728738600517664) (lf 138003608223824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293511)) (node (node (lf 2214797335) (lf 9150666016837537234984) (lf 2214797335) (lf 2214797335)) (node (lf 117111747289283) (lf 9150548947436481200212) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630362445917470762) (lf 5903633724897170210836) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 3449251)) (node (node (lf 1335331) (lf 112162266251316) (lf 1335331) (lf 1335331)) (node (lf 62128917192783) (lf 16846274677) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 1071961176327831594) (lf 8121147479) (lf 8121147479)) (lf 954857684640038936)) (node (node (lf 33538393350187) (lf 8265096208204882935862) (lf 33538393350187) (lf 33538393350187)) (node (lf 53332287348761) (lf 1130525562596212762) (lf 53332287348761) (lf 53332287348761)) (lf 3211529) (lf 125351439925272)))) (node (node (node (node (lf 106663500726404) (lf 7822230220953321111580) (lf 106663500726404) (lf 106663500726404)) (node (lf 1564839) (lf 116560715481146) (lf 1564839) (lf 1564839)) (node (lf 52232909840411) (lf 1130522264866586662) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 1812127763) (lf 8855211866882985787432) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 126459138850916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007331) (lf 7010483398720960593928) (lf 15504007331) (lf 15504007331)) (lf 3473755)) (node (node (lf 102265051635858) (lf 11543593004) (lf 102265051635858) (lf 102265051635858)) (node (lf 126458200121538) (lf 1026938369496268886) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906480301) (lf 8191102048734865047574) (lf 15906480301) (lf 15906480301)) (lf 196619)) (node (node (lf 15369412741) (lf 963869282344288308) (lf 15369412741) (lf 15369412741)) (node (lf 48933972254741) (lf 1130488178260787212) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200477940) (lf 1071975471321382974) (lf 140754200477940) (lf 140754200477940)) (lf 1035927976698888216))) (node (node (node (lf 1613957) (lf 116558702215196) (lf 1613957) (lf 1613957)) (node (lf 3959857203) (lf 9150548933142830039098) (lf 3959857203) (lf 3959857203)) (node (lf 6241755165) (lf 138000521101360) (lf 6241755165) (lf 6241755165)) (lf 3260715)) (node (node (lf 117108525670547) (lf 11275026472) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 8855392030659290234956) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599)) (lf 3506533)) (node (node (lf 88521223397517) (lf 9150539918246993887276) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291233317385855918090) (lf 1117015860944044122) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958547) (lf 8191327230915257237530) (lf 958547) (lf 958547)) (lf 13690830859)) (node (node (lf 12282306727) (lf 1035926877456089140) (lf 12282306727) (lf 12282306727)) (node (lf 52232775721043) (lf 1130494775867523092) (lf 52232775721043) (lf 52232775721043)) (lf 2105533) (lf 15435874328))) (node (node (node (lf 1155085) (lf 9150503880653881835548) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034212566) (lf 1130525565414785092) (lf 15034212566) (lf 15034212566)) (lf 3195197)) (node (node (lf 84023517546404981246148614) (lf 963862686348263464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14161600707) (lf 8855464088253328293964) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 7453160222693544607756) (lf 66528037642343) (lf 66528037642343)) (lf 3408241)) (node (node (lf 6375596055) (lf 9150620983040286703660) (lf 6375596055) (lf 6375596055)) (node (lf 1062970472097464516) (lf 9150666047623862812768) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1126035163149254866) (lf 7969786164642314584102) (lf 1126035163149254866) (lf 1126035163149254866)) (lf 1116978477548142616)) (node (node (lf 7046766601) (lf 123157516910646) (lf 7046766601) (lf 7046766601)) (node (lf 122609976533143) (lf 1130525562327777302) (lf 122609976533143) (lf 122609976533143)) (lf 3187075) (lf 1035945568885194776))) (node (node (node (lf 253959) (lf 1008892085552283676) (lf 253959) (lf 253959)) (node (lf 8120606761) (lf 125358687682646) (lf 8120606761) (lf 8120606761)) (node (lf 141302345441441) (lf 138004683014238) (lf 141302345441441) (lf 141302345441441)) (lf 3178833)) (node (node (lf 18143619751945) (lf 100067101294636) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369609413) (lf 116555346821204) (lf 15369609413) (lf 15369609413)) (node (lf 1941613) (lf 7969687075554907602964) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 1400995) (lf 123157382692916) (lf 1400995) (lf 1400995)) (node (lf 101553901350691461298487312) (lf 1130488177992351752) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974903) (lf 1071961176730484784) (lf 974903) (lf 974903)) (lf 1080958476085461016)) (node (node (lf 11068532865974057410602) (lf 8486466144289054965814) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 66526426865689) (lf 1130496975696117792) (lf 66526426865689) (lf 66526426865689)) (lf 3326217) (lf 1117019159478976536))))))
set_option maxRecDepth 524288 in
private def p29560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183e03f8119842a04621adc6ff0c3d04662db85b30436083a03fc21b186e183c10a8c4700fe07e45da803700b601c403a8145179604fc5fd835b025204621adc037188e16d42d985b10ab2154c083810318fa2e541938055190214cc63c835f064a078c294809706b631a42668c2509722d2208cc07f043630dc3078215188e07e45da803700e205145e5807500b60274485811917c2010c0ab862b01b6185c30c85e30bca187c305811501060d6c63a894586d631e208cc90b00fe086c61b860f042a311c0fc8bb5006e01c403a834b00b604641ad8c75083e31fc63c8465077a25141ef8c68928b0dac1688047062619c42ef867f06fa14a4640435b86962b941ad8c6918c231e4023836d059a17a463f846108ca119c1de8de88cf71bf433845e986da011c0ad80830c0e182c2ef85e50cfe19d41bd844f0625046662381f9176a05145e5809d00b6046463a8ae506b631a463c804706da17a463f815b022a188e041861f0dfe18222f4cae508c211f41944119988e07e45da8145179602741a5805b18f20dac4a2867b0bd2188c08c81eb151d251602d85a7067e07ac3d6490b842a2514623462b84b6087c612460f9822183c31581291c2239245fd460f843630dc7208e4f04c630940bc804504a2304472d805b0202042c0848bcb18fa2e5401780a101ce0f4463f8dc91c96015404181cb1216183a315c21b186e39047278263184a05e41288c111cb6392c3158215188d18ae02281cd036605ac31886fd0c5539be0b580831cdb394c3154e4b9c963042727ce410aa63992708c5a702452dde2ef85f500951b8e05080e48517036c0258615045b1bf42fa407f80fe087c10a8c25039a311a03fc917051601fc371891b0b4e0b241288263042a086c6128c47186e01140bc81b300b618c431986350bbe178c2f286470c7a182c0f78503045a31fc6e48083128b025c63c422d984a15642a9844d08ca0f7c63484d7008a2474728822d0af612e4708428b80fe2f841458c7f0436119461b83bd128a026404f8e4e85172f8403f85a708b20a2c20f8bfb024e086c04c8c37128b010c2d382c904a2087c0708c250c3a05e4485c1b30be717ac31c428b88b21134371891b16ee169c2ad855318ea2b9410d83eb186e242c4a2848f0a0613d436785f30e020a2c5fd8e6b824e39a600d83488517140c20b828b0b5d399610f826c9cc31c4c368c7050da1396631c80830bd6183a0d5c5a71cb101fe03f8e6117f6055c5f086e3039639940d580e504c630940e98b951ccf00ec02a41ab839616dc2a8824f0347068c00a81aa9ccb072c731c01300320692730c6e30b4e049c009801900fe072c0d24e5b8b4e05440a98e5a9cbf05e40d9407f80fe01e42d3821f042a086c6128c47186e05e41648e5d84a206cc115c6310bbe191c1154e5b97c22fec72cc0a7024d395e1158e558106191c729c6fd0c0d394604b822b0c8e177c303808306d60db44a44e4b812a31e2724c129025604b45e58bb51c8700d40384dc986ea0dcc4a4cc6915ca31d2371c9490b62154c2a8859e8bdf17bc371495d8ae617344a6cdc90b31252672185b30b6215642a884b31c962524298894c929332042a885b30ab212cc2a984df12920c84266494d92c2253417f82f51c9224c24a4c95d12920bfc17a8e491259392e2ac85510b66392c2594e4d8ab2154c7284e439c863932728c1c3099d393e7228bfa9c9b16cc2d885590aa61544259859d1c970bfc17a8963129e24cc724c347066e31d22f6c70f0e2a17cc2f686dd0d8a14b40e684bc9c8f244c1f889149c8b169c0934e4398fa165c6404e418b4e0b2271fc56d05fa111c1d94e3d8ad210442ce45f18be21bea71dc43902ce11da71cc111026d38de2b985ce9c5315bc12744798b5e11e471487029c6b162470f4e338ad217542ce4e319bfa007a717c4770aca0e1c3578689074538ae2b4838d080e38aa716c57f0b9d38ae06383b49c531c1435646eb8dd61532312c6250d131bdc3444e278ad216142cf4e258d421acc32d4e238d0a1a6638886989c431a6438886f09c3f15a42ce43c7878e387634286918e221a4214ec5a70539193637b864c9c37006400d84a09c33160c1fb8e1781b20f2270ac5af0e0e17b435d84a69c27111c28d830906bd38462e5852b0e1e1c4436e4e0f8ad612cc2e183b29c1b05fc7024e0b853a086c7024e0983ca0152572c2dd06912b6e56d8ae509b213945734ae595da136c5724adb95c22b7c26f8ada8b4b175c2d24e078c621bf432342a18b4e0adc1504e058b4e0a82701c6db0c3538062b184ad1bff16bc35d86f70e0d37f60c0855e9bf714c410b853a9bf302941cb4df788860d926fac5850b450dfe1b5837e9be702840664df188860da26f7c923056e28ba6f6c4130b4937ae2b485a49bd30c4c1bd867107d31bf433f43e387d2155c1f14de79716107c5c84de5833e063400f4de388960afc2e44de1889617226efc431066e14146eec4231bb716bc34c8dd98e221c026ebc505066e13e26eac6f30d731c1435c4dd38b5e190c37287089ba3110c2e4445b88b6172a6e7c431066e10a26e6c42d0849372e05280ab029137263788dc78e221c3a6e2c0ab0241370e6e18b0907e22ca26e1c3f507f62bd26e0c2b1124136fe1c78391003d36f6216844f0716108a6ddc8bd07ea23022ccc5610b31) (ReplayFast.packedGroup 6 0x7c40d9850703ee124412e4f0d877a039a785c41f043a3c2c75145e98bd2088c7868c529df7149c11845e99df60164787834506920d2c1658223189a17a477e4f0f9df6107c1118c4a9e1b0a4410e8c349df70a44786821d1df53c361488f0b883e3c141a2834906960b2c7838f09843a30c2783c0590bd302442f44f05843a30ba781cc7f078a2f82780cbdf083e2f6277fcc7f083e252277ecc4918a62b9420f8c4a9df73a8c20f8c349df3392476a811b013e2f8277bceef06c93bd61a583449de700e4038404d81e20132778c0f101b93bbe16b83489ddb0db463c4eeb85960b443194ee985220034007811b067607c22f2c0410bc93b9e634837118e93b9602080509ce339c463842618106181c37e85f5009d0976130825d1bb1396672c81b48dd31c14374854c8c0b019430286389dc7169c4ee82c314453b8614882c49217242c0284edf842230da76ec04100993aae0118025174a3aac5df4edb84b2312a72ec5b10b6614ea145c0411c9a1aa431c81b3001600141454e4d808217f430e8e5c836f39340db4e6d8db619920b6c0831cda05b276cc37301053b5e61c825f17a93b565fd8291186d3b4e0bf81a09da3182404143e981060dec1f486069d9f309c1488c389d9b0bd46f24ecb807605f40d04ec780820214032804d1d3a180a32bc42d0716113c212412380b607b2082c10501f62eda07fc7050cad03d62db85a7024616d472280a3029e017c0d580f5176e03fc5e74ec5809606ac75b855317733994135404b9d8a2ee402581cb1cce3b1c5bf4ec98aa609a2763cec717f1181635486049d8f077c0254ec5815a16dc2a88ec7049e3b12763c04b04fa1f023adc75b016202d4434475b8fa602dc3ad4ec5809615442a985b10f1a0a0c2cf89c69d8716bc37987050e0518ae041862b00993b06009802d029e049275fc6751d7b0b441894eb986360faa2f8c5f10d193ade4f2804b04ee1f0237ac7130d371c1434d46878dee1bd2324cbeb03562f5a119c6970d661c620f7c7050d0d012e463804b04663a6c75c8eb71d7a301475f81ee8c670d2462541ef987230ac02d809318b2088460b863302f212d40f785250c7a149c3244ebd9d6e37a475e8ebf843a316275ec5b70b66083c48f4eb783563adc2a9826a9d733a6c0258ebd1d7e070c48f85510aa616c40c9859f17f22a8475c8aa69d7f2fac75bc5a71d6e28aa75ec5a714563a6c5f5855304d23ada119c04b0466247a75bc2c313c9012e0258eb58b4e28aa759c4b51d5f08c4293852480973a6c0254e418afa114c2e7404b9d6a012c7598bea80973ad4720804b1d3606ac12d8bd68c23169c75b404b83563a6c5eb804303ea15442a985b10b4e305c0f1817d03c22e240f9859f18723ab407c8c2b011e07e40258bab0bee3aac37f8bc50c22026c7578275155d390675a8beb04a2390275bc1f3003239120bbc17703e53ad61608eb505863ada75dc027009d3ade2a98eb70aa2154c2d885b313ca09a40e18aa70b3e2fe455784df0a762ab275cc4db155d3ade0f0826913c93ad616182c11d6706ac2a9826b13c93ac60f18c169d5f169c7558bc5017604a40914eab8b4e3aaa756c5a7004600945d58bc51d57028c0a081249d530dd41b9836f1d262fc25dec24105860a5207ac0f501e22ef46f48b9a8e1f1c443878e369d4f073460d4ea5839a2f926f3cde716fd3a6e111807897470dd41b98e9a973f2e8c7528b9b02562e7a752c135025a2ee25d1cbbd17c604c45d14ea3985e2b946164ea18dde18d274fc0f101b53a7637785f89d1f01140e78e8e9d37306c5728c189d33010c0418e4f01c13a5e1de83c508ca308274ac0970105195638886549d272b946324e918126023c5c046498c9208ba747c02500953a3637f86009cab39541174dd98a9a16bc6ec86e69d173a1c2e74e898ac238dc743c5af1bb21c3a742cdc70d6d3a0e6328e7318ed2eb65d68e7317653a0601b80708c67016c02281791cee07bc31986ff0c79393672686349cff00e403a4e4b805a01c22f5c5b70b6a00b4017814c8bbf18c431c85df0bd617d433b8e4a9cfb182c04145e58106181c30585df0bca17d433a8e4b9c96013a73dc6ef0ce939e60228047183139de0bc81b49ceb37a46004e7387be1192738cae518cd3976025800301b5192637f86489cb71bbc30c4e538126395a728c5b30b6214ca727c6191c9b1bbc305464b8bd6192a725c0070629392602c805b17cd2d260a28e429217020c315ce530be901fe1f080e680f3087c03f8b95184a01e44858c1080f3183c03c422d845a18c2307c12902dd178e7288c7880ff01e4094816f184a18ac60840799c820944307807f0412311c03c8b9500822d246088205186e087c61281cf1cbe18c42ef85e29bd304fc70845e383b2023c02085f502de05145e580250206012a03cc5a70592183c03f8209188e00dc5a48c11043e30940e68205186e05e4022805b03ea16cc2d885530aa2094413681ab03662fec02a86310c66064c2ef85e31902167c2998e4d0c8e187c31e81ef02de05140378bcb068a2b6c04e8c75066e045403c822f0a5231e25a4c21f184a2d243158b949693087c612890b8b4e0b24307807f0412311c0e78205186e05e4022809303ea3972315c60f00fe081461b8179008a08246238093006e07d402a81cb1cba390230bc6fd0c61)) (q (ReplayFast.packedGroup 6 0x1046128f03039e013c00281b304a203aa006c22303f60884006815906f6119423083bd08ce17e2006c0590082313c04186070c12182c37e86ff0dde17d430f863d0cea18d40068c5b0522305c0e78e5f009e0144128800706260ef406c80eb17ad316e0fd85b10b6614ec005400d80b201040fd80830c161bbc33a86090dfe187c0f481f11d9e046c04c800d013e0c4c7868bd4989f313c62cc21d00b2010404186070dfa191c60981cf1d6619c2627c1fb043a309a522c2910831002e0f880590082169c08d8a450006002c027822703d9306662183c517a907ee10981fa8cdf1194337846086ff056420c437b82b2056c62941fb842a07ea0dbc1b7010507ee1bd81fb06fd2dc633989458dfe19e20fdc1fb06da0dac10b894883f705640fd8059008211941de82170106182c37786750c32319420ec041059507ee0fd890b083a0dfa485c36f06d639c220ec217184a01640ac80410106182437f861f0c0e1bf42fa815903e201640208edf0522046c001841c8ce3010404186070dfa17d402780051cb110760e9804e83f7085c20c821706da07c402c810f0082154c0ac80830c12182c37f86ef0c3e19d416583bd083a0d2400d821103f63be220ec60b0dde19d41b68671083a19de61284b9190119c61688c7485970c4c16582d1069231d2210c55304d203aa0fdc26901d907c60f8842103e2106411181f1189a07c431d81fa8cdf10241f341fb83e207ec20c43838106393c06e41fb83e2085c1c18223189207ec572836b189507ee1c181fb08ca07c402c8041182e312461c81cf1ce60f3c5eb8c4f02ae03ec485438383e210641c181f1044631321c1c1f1070618ee110841887070e0c0fd846108ce11941de81f1083217e61b68041044608746158c17187205e40e785e51dd60c4a2f2c6710cee1bf4354867f0c720e040da8527096a1492279c40909110e0e0f8837f842e10620f8c1f10122023c61f837b842e31e21bac211186107c61ba829106fe0cd41bd81f105db08844a441f183f60d2416b8ae518b62dc4230846705960d141a58059183213cc10b8c3b1d26073c0bc80270082013c2fa85f70bf21bf437f86ef0c6218ec3378681036a07c40f682ed05de0e0c248850703ee10bc26c8e1489e70cd44a4437b86f60dfc1ba836d18f208841a482d7042e010460e8c3f18ba073c013804f0bea1bf43188c5e86f70dfc0fd834908c20d141a582cb08ca0ef402c81590082020c30386fd0cfe182c377867518b2119c1bd8e9286ff05640fd837f08ca17942798c631ce60f3c5ec8c6d01f631845ec8c1b04be0a2c0e78c75042e30f2279c37506fe0a4419c8eb486ff13cc02c81590082020c30586ef0c3207ec23283bd18ca08844a2837f04c2318c7398bd898cb11941de804118d231941e7809f01ba03ec63e437f83f611842338465077a0dd402c81590082020c30586ef0c32182437f863d0c0e1bf433f8291089a25140bc81f1066e0984632821718ce1494293837f1d062f6a633c041096a39640e781d7188931966348e7317c109860ac805904c1307e01b807689e7307c2798c61844231d260fcc1f06ea01640ac80410106182c377863509e6306c61e81cf18bf095c72f4c3388ce0e0260fc4f3042e31d2279c37500b2056402080830c161bbc33a86090dfe18f430f81fb1dd230ca1bac15903f60164279833506ea307c10e8eed1291307e19a8ea306da30c21bac34905ae010460f8219043a08441ba4c5980820c4a60fc46108ce0d24165834506960cd47518c330ce21bf433f837b186125160208c191ce62f44232809f077a0f3c06e80fb183d13ce0fd84f318ea251461b8219184a056402c80410106182c377867518b231a47398be108ca027c12f83bd1d3131661688c3380820c4c5b9c3bd08c913ce110846502b2085c2798b731ce60f3c10e8c131866309c5e980fb039e2dd612f828a96e71794631836b18c917961b8836d18d513ce0ac80590082020c30586ef0cea13cc2f285e988ca0ef40ac80591ce60874609826117a5179610e8c2c89e711941de80411d7a3c12130c09f04be3a620fdc1fb04c231fa210c08f0122313410a8c3e84c307ec130815b00b210840488c788843372402080830c0e182c37e86ef0cfe19d45728c691b9231e4020845908a20c4c1bd82cb06960d1a20cc07918b10dd604186070dfa17d40208c25188e31840e78eba84c3107c0fd8c7484bb095c60d41fb86ea07ec572834918ce0b5c62f802718ee0164020809106da085c11082231886308462981cf02b209820fdc37518e210642108b750bd201640208c7701220dac10b8221044608746218c2118a630d40e7817902b2396404184b50c12182c29286ff0dde149c31e86351caa07c472f81fb03ee13cc12e441d80820c5220bc08f010a2ea21bac223083e0dd477e8c4b189a0d141a4834b05963c1a1bac221042e105c20e841f02b617a402c80411e162dcc572834506920d2c16582d70bca12d429285271e1e307461f8c6518ba073c0478375004e0982787c15b00b20104048836f0106181c37e867f06f917960ad80591e1e307461f8c65039e023c1ba85e49e1f056c02c804101220dbc7838c19187605e40e78e5896e701045b98c6b187a306c048836f02f2073c0418e590c0e182430584b50dfa1bfc37785250c8e18f431a8527045e) (ReplayFast.packedGroup 6 0x18ec60b402380ba000c006864917d6169c09380a3178a03c4708812905da02347568c391d1e17dc37f86010046054c6028c4d1bd22eac1a8806680470bb40068c39000619245f585a7024e028c5e280f1011a3a3c2fa86fd0c2a181c02e80990082020c06e8373077a1194629400d801a008c11085a71cd607ea011c2ed001a169c73581fb15ca000c020821d0692006c16b8e4517da2fa45f78be517ce009c04781cf009e17d437e863103e239da006c00d03f606ac1ba800d0046252400681fb0b4e049c05182ed011a06ac0018ec5008201745f0802501060ce45e580f10f7100965f086070dfa17d4020804d1795008e00682ed004608640fd81ab011a0dd40fd85a7024e028c0d583111dce01040128051083a30ba028c5a7024e02640d583110082154c2ad805d17c2020c30586ef0c32119423083bd07ce11f407a80dc804b07ec2d38127014602640d583111dce0104012805d0106182c377861917c23c0c7788bca804b01046178bd9178e31c402d80f1078a0e0a011c311001a07ec0d58417001a07ec2a981ab0622156c337800d05da07ec0d5808d0b4e049c04c80a306223b9c02080510106182c37786190c56003417681fb035601442d38127013202341888ee70046009430881f51891014602e8c74804b30f476b8bd51832017474c4023810a07ea006c221067e0bb400185a7001a06ac70881270252028c10e802300fa05740aa8049082e2f545db8bd3179e11941e780251bd22f745ce810503f23b1a011c2ed067e00340d5808d0b4e049c051821d013201040118465077a01446098bd1177e306c02d80f101ba186c36d860d0bc2020a028c2ed0b6216cc028802308ca0ef4176833f001a06ac04685a7024e028c10e8099008212d429b81cf0bf239dc02d81790c72319c354861d0bc22f6412f80e08bc3154c13780031d8a0ce4771453785da3b5c5ea8bc3188a03c40eb828a80470bb419f800d035602342d38127014608740208023182a304c7558bd1177e308402d80f11746020c611860703ba2dda011c2ed067e00340d5808d0b4e049c051821d0132006c01181cf0bf218dc29b8bd90bc22f1a31bce5d0a4914de0bc805b008212d46338e7706e618e45ef8bc90d52097c0788e4c80470bb461e8c3b1dae2f54011805d1d3214dc1de831e8bf32f042f08bd28a6f309c011817918cd00360018be917e22fbc5f2808f039e003423283df079e2f345fa815d04be03ec145400d800608745f3817900ba2fa4047804917ee3aa4006433f84420c4429b81ab082e0bb404685a7024e028c10e833f187a306c5ec8bc7039e178612f80f10515105e00185530ab605740aa8049179e1194230847d07cd0236046808f1cea105a19fc2d106e201742d38127014602640d580410106181c304860b0dfa1bfc37785f50bc2186431a833f0bf218ae5e88bbf1d2e3bc22fcc5a7024e028c04c81ab008205e4008802517862edc0e7825f1cbd0cfe2d38127014606ac6138bc117a60cfc609453780062fc411082d106e20bb40018be9011e2f940e7821d17ce05e429b846108ce11941de800300820c4c2f28bf28a6f000c5f281cf043a2f9c0bc837100ba023c02080490106396430384b50dfa14943238efa809b0094026433f81e23a3a176c2170832084c10b85a703f606ac0938099014608440208be1186e30940ae825f067e186c36d86371cbe075c6404085800601242d38127014602640d58041186e31fc19f805b1b92186c36d860d0106023404282ec883b2f645e3805b004a03c4315437582ba2f8219fcc2500822f845e5825f1d3d0bb66088de9176907ee0018bfa83e312e45fc41778cf617d2024c15d02c22f7c0d58bf68007000c0478091187e08540018091011e07c42d38c3f189a0dd414881770092078445a4049800607c42d380490f5905de62685530b4e30741348257139d008e61e83731885002e7648ee28007000c03c82230007000c0058c78801b010404186070dfa191c0e78c671d5d002e005800303e2169c62682911445002e784800383f616c42d9800306da0dac4a482ed044614ec1b6836b1292242c0f885530b4e0874751800b15ca39cc6258c1b04de2f64148825f139d002e1b5836d129214942ac855309a5000e19f8079067e000c10c8059008207ec2d885b30a6e17e420c81590106182437f863d0c3e181c37e85f50015000e19f800d18d2000c0ac8157083a0dea003c1f502ed000e19f80590082020c30386fd0bea00342fc8949184a073c02780590082020c30486ff0cf2187c0f88021000e000c011833d022a313c5da834b025207d403b4c4f80b2312602081cf1cad17e60fd8c47067f088c110800d067e05640ab837b189210767398bd6867f003420e81fb03e2016402085f91892305c572821d039e312c615808302f2182463386ff0a4a187c33c85271caa07d40fc8bab006e01d4038834b02520cfc0f581168bf3107402c80410106181c30486fd0dfe17d430f863d0bf20a4462d45f998b210760fd80590b6216cc61c8159043a08846138c1502f2319c028c53b0a490036006837f001a106400680510432016402080830c121bfc31e861f0c0e1bf42fa81fb0b6216cc29b8c47001730dc148800a80a307ec0068059008201441bf808280a3181c30586fd0dde17d433a8635083a0ef42328c47077a))) (q (q (ReplayFast.packedGroup 6 0x183406e8083077a0dcc2328b90811b028c722408580360c3a033c0671dc500860108ee280ff015403ec02f0b6e16d42d38ec080430cdc010825913ad019e19b89d6801b0034028c0311c1100865e8825713ad003600182171729001e003800d04422fea006c0070042078c006404b85021e9a010c021001a05bc2f58054801b0034003404980620152010c0210c76001a010c00700423182012c17d03490086003800d03c6001c0068219004230dc14880550b6a16cc2d3802f005a17ac0198b9f06ce20d441c8337106500861108006801b0884026400b86360f9a003c021000e2fc4005800d17f62fa45f9809706d6000c5bf8be5008a01745f5846108ca119c1de802504be05745e68e7302de2fbc2f582d100aa0c4c0e5821d0bca05e45f3400d800e2fc402e802117f62fdc5f5804917ca01145f48bf3001a009630586ef0c6a2f940228beb1d4a095c72f821d17cd002e0038bf100422fa45f1802517d62f94025855300160dc419c8bef1dc639cc137400b80ba002c0288bf28017024c0aa80450106181c37e8647001608c2028c52917f10096010800717d22f8c0498beb02aa2f940228bf100ba2fdc75480830c0e1bf43238ea504ae08c40db8527096a14945fd400b83a22fe2003c021000e312c0338419182e30e402280590ab2154c2d885b3004a002c0ab8bd71ce607c2005cc4d012e0dac12f86070dfa19fc0058050804b30e460b855318a6107c1348c5306f6011402c8c4d001a182437f861f004a2f5c04f860f022900962da85b101d605cc012848080cf001c0108c4b187230140a88c17008a01640e68c4d18723014049808d0c0e1bf43238231001714a462a40078016001c63a4051986605ca003c00b004201440ac80590b4e311c6128c79008a0dac04b80830c12182c37f86ef0c3e18f431a806700fa07342f180070365019e0018b9502b2016461b8ed502f207b40fa81f9176a392c5a4812901ea2f2a028c00b18ea01442da85b10109014600585b10b6a12146088c7900ce31fa005c21d0015008e04b8e568017154c2d3800b185e0a44134825d1395003604b836f0105002e010815900b215442a985b10b4e01440068c1d182630541b580970522008c005846108fa01fc0fd81f504d2168439d8e57139609e4517407f982a304c60e85b70b6a16cc2d3820f06ca2e941a881f91211002e0058c208047003460982910b6a16c42d38a23083e0214610400d804201440228023001a041403f811303f5097e1b58e9483f700b42da85590aa616c42d9807506be0c8c0f8c53b022f134c292411382f20a440ac805903ea07b431e86ff04ae1984770407f88ca0ef40ac8059184e30c404b807e820b11941de846108ce113402285b70b6a16cc2d3820f06ca04141488113187e2ec40fc890f121a0cdc4844113808a056402c836b02262ea404b808304c2182c5ce86ef1d7e2eb2089c36b008a056402c808b06a20fa2082c465077a056402c8c27174e30c4044807f86d6020c2f4860b185a1bbc75f400d808a056403f800d052205e40058c7706d6016462180970106182437f861f0c7a07b40fa8e4b169204a45e480f5813a044a03fc5b70b6a16cc2d3820f06ca01fc148810501ea30fc63b81f9083e2432082c00b176503d62d38351121228c40fc841f188501fe2a985a7174e30d4618841f06a228c4161826913d9008e01080510b6a16c4011807f010b1184279846480ff01140ac8059010a0a440bc80f50c121bfc30f863d03da07d4725807f0252045c089809f1e0103d60468c3f181231dc0498ed8811b0dac0418097012a300203fc02d0b6e16d42a985b30ab6392c03a814906be0284193832300fd02162d885b5090a2ffc61a8c3100cf107c2378a88804716c42db85b50aa616cc1b2814b00ce1184232848907a209bc01140678b4e019c1488085083e288a033c5b10b6a12145d38bff186a30c41a8846f14bd01460ac805900062e0c5c68b85170e011404b836b052205e404186090c1a1bfc36d861f0c7a19940f681f503f22de401b805116922dec038809d0252044a028c29102b2000c2da85b100a211842328ee10912097c1e88b7c804716dc2da85b30b4e0d940a5808d0522008c07a825f183a2ff40338ba481eb169c5e78bdb00ce2e72046cc3117fe304c5d38bd306a204b412f8828810b169c5d98c0d18ee019e0968351106501462d885b5090a000c2d38de717222e345c0846f1481008e2d389d3139e0cdc4e640218422008410b837f17f500867248051042e2fec011841918ea154c137802100c3095c03340218522169c39a89cf13a60ce420f8be10676027c6128c7f02f211941de826101c2186c30c86db0dde179c31f8621002207b4089802100c207d409480711769019e12c8bd080a339242da85b10046085c5fd80511ce6019c21083d5090205ca033ce490046085c5fd805108322fec73983111dfe31fc2da85b100cd01462a9805108420ef40b7812904d2039404c8a451dce39e408986210dde19d41658c6880a3106463a85b50b620144230846507a21222028c5530ab2135c6348c7f083e0142033c48500ce31e203ec2571849019e2d38291148211bc60840518b4e0a4433b8a42809b000c5ca4025881205ca011c217186d003661a800b883e002a001ce9b0006169c0068beb024e006c319800d0046) (ReplayFast.packedGroup 6 0x2e161a6835519d92e0e2bd85cc9703006c4e98dbf01992dfe5bf8caf03a635825bfc1db039a07646544b7d8a1220d2387c70f0de12dee18b801e8c631114201838d0c612de624784aa96ef14b45a4c5ef0df103ee66a80fb197d291637a8424948700ec0684a318b420ee2511c09106d60e0e021838293db00fc00f49d3893a273e2c6855e81db029c07649cd857a38a24a4c4f712830b040f481b6921f167c38c869f09e613d42a085ca921b07ac6bb414f889601bc0a7490b8b5a20cc22986851213371c2e548b58b5a0fbc717483984b2347241ac48d094d20ce1c383ef07451cd625e8711882e1ada383c3870e0d1c362d683ef08a63904385c4770e13168438c470787de39041d186890e291c1627485988e0711042e447018882097237fc58901ab175411540cf81aa004c06746fd8582390237bc2fd04c11bbe12e86ed8aba0a2a375c4f30c911b9e12e86e58aae387a36dc5e50da51b562ea85c88d9f145429d46cd8aa20ee2365c5871c3d1b1e2eb8e1e8d8b114421684768d8307bc35c84a50a8e0e8235ec06f06d11aee184824e89f3141c1da841d09f10fae2c783ea8d67163c13546b186060982354c5d90b911a862ec84888d2f0ecc34ac4f309f51a361c6829a8d071074320467f881e097233ec2c1053919e629b83b88cef07bc22986ad08e919d61818e0e8ce717142df85308cdf1144213466b871219a634e86678d120e8a332c0c5049d198624d8499003d197e20e83b48cbb0fec1d082e906d1194602e805b0c93140427c4647856e1722317c42f0c5d19162d282008c87103c240463f876a08fc32a82968c7b3b0c2cc463b847e0a5a1abc05d00ae0d5a31cc05d00b618ca31bc5990c6b1a1c369435786f20d5a319c48f09f518c6063829a8c5f0e2421441a1802606821bdc4bd09660dea316c34506920b5c6f844879d1a19ca0bbc31502ee013a241c027011e0774027411f814e047a045c4870b7a120a034c55f1bfa007c24c81a88057022c015835500d118ae25f84c50abd18a6250855e85bf0b8416f855e845b08b40da462783a60cea310c2570675180e22385c88bc30bf41af42cd880a0e3471f420d859a0c4a05dc1b5001e0c52032c06501761784301420b841a082c2e4461f9bfa069230dc0bd030e007a30cc2d5063d18561de84b5063d184e6fe81a8828f051c0384611803238a40d4460f85b60b642af460d8baa37aa305c3b90b4211d2304c0e70c0f163c13446058c7e39b416245df808a3962023c0470bbd18062d38e0a8bf315a46f6404f8082013a254c563095112ae2b184aa836701140d9406980ae01a208ac0590229046e02c811a862b011c18a406580ae0192189c047062506e602281b8836b01140da40e18086038206ec04301b9037e02180de81b7010c06d433d80ba0cf2125c56704950e962b283a4875315941d443a78aca0e9a1d1c56507450e862b283a08bef370442644ad8ac612b2252c5630949129e2b184a6810715a404145eb8dee1baa2f4c6f70d89179e37b86948bcb1bdc35d43b78e0a0eda2f1c6ef0d9517863778612867f1bf419f45dd8cd619722d7c66b0ca1169633586448b4719ac31445a18d661ac22cfc6b30d41167635986968aa31acc346454d8d6619f229bc6b30c4d13ce37286d489671b9436344218dca1af21bac71106e9107638886ce882f1c4436043e98cd21a0a1e8c6a90d990ace37f82b287771c342d743b98e1616ba1dbc7030b5d0ed638085ae87671c242d7437f8e0e16ba1bdc6ed0a990dd6373854c8567197c15940118bce004219fc5dd00210cee0228e5e867300b402a42ed8b0a38f2165c4491c550a8e2b485a4853f15a46fa429b8ada0ed2145c56b096509862b683ba84bf15b41db425d8ada0eca127c56d077108ae2b4859e83f715a42d141f18b4e0a8a0f6c5a7053d06de2d3829a801b0cd400641ab8b0a38ca001c003172105ae0018b8e82a3000c5c5411380062e1a082c003170903d60018b888137000c5c940938bb61722046c6e50c85020e20685870b3901fe28d82ff06bd01f6354866680cf096c14540618c6a1bbc331402188a62502006c215000f000c2a98007035600341358021171630f45ec8edb00c2078c45481db18e501862a98007035609ac00685a700422f6476d8c3d1396010c0878eb718363a9c0338c071bd22ebc044806080cf00840068c3d1d4e306c2a98007035609ac5ec8edb0b4e272c021810f1d6e024c030c061185e087463a40619cbe07ac115402180c218ec00380211bd201845d58e11027a2f14014810f0c92010c0068c390252017460b825b039a019c615821d0831019e0448e5f03f21812030c007035600846f4810f0aa609ac75b8061011a026c12c806680c3001c0878553035609ac75b80211bd216d42d9806106ca019a010c0070aa606ac135800d010601fc0e58021180a30e4758810f0c92054c021805d1d6e169c12d89dd13960ce472981f503d61844615402180fe001c006808303c6001c2a981ab04d6003404181ab021e3adc010807d0b6e16d42a885590b66169c70881270032028c0a7824f00de06a417f84b280ff001c006807f0105026e2da85b306c9020e0018083171102361108be0810706ac0018b871d222df45c0815d011a2dec04d80ef000606ac5be804300ba3844094816b0c5a18bc37786db0c32)) (q (ReplayFast.packedGroup 6 0xd2416b8cb88dab15a436a4cb986d232be2de853a8ea71f2c3a94ca98e52323c4bc4c958bb21212649c54f0b91323e4be89810c5e1a5624786950d3d31ae63584fc991b197c53b44fd892213f2644c4e5129931f62a886fb17e1104e209848098f31cfc32f8b6898ef139462a4c758e7e197c5884c7389e631c638b85cc98db0bfc1964b7d8ace2df231fc567161e18fc51d4c6b8bd61b4a4cec5610aca2672186c30d06d11d2663486eb8e921cfc1d986eb16a531a6157884498cf0fb40fd4c55876e311e3798bf0852f0eec1d985dd09e60a5a5fdc63517f91d1e3a387cb0e7e0ecc3758b10978b1b6c2534bc184fe231a5bec73f1546197e32485010cbd2de6157884a92df1bcc2cc490f82ce1ef2485c96d05562072419c21d0a691f2e4bc82af107d1d4e4cb89990ac61cfa3a8c27513c11d3e13a89fa8e970fd43e5463f8a1218fa3a4c5010a062d4a3a3c5010a062c423a0c997103e25bc4cc85630a06123c15586968e7f140c24786968e6b0a9c15788308e5f159415780b717891cb613a89e48e572dbc2848b66852f13ec2a4848f052e25c2394c9850a062602393c727137214044dd47278a12140c4e2461b832a186a308c0a10c211c8e26c87348e4315ec25d406783a6019a38dc57d12151b662818c548d7b0aac623467f885e2f0208dc15b023519be2b68bfa8c8b14044874639885a19ba2fcc5d90a75153628b853a8a73110433f42cf86d60b3a28ec44b0d7913e62818b78881714045f4435789b22df21a5c4351065082e2eb85f8840f175c205405786ae1ccc2b384ff041613e428e834b00ae016c02e820719cd147610584f900ae017402d8ce70b760874108853889f31ccc77a86388417082c399434b8e4e1cb2105c34b0b8617042dd85b304150d662e185bb0c850d2e31c834b006e01d21abc7330e9613e41ab851d0e410d5e31c84ff00ba015c02d864509f61b5c2a6859f06ae0d6436c87490e8e0bac2e185bb0902103c3a046d980b2017422684270e891916247874889f3159c02e805b055a13e231cc6390a361cfa31cc74909fe015c02d871b0e521c8c28b87530e5a18e415686450db11c8e39484ff00ae016c39182ad0e9e080434186388e53146428f87508e371ca438d851f0e7d1ca62b384ff0e4f015c02d82ad0e4b374c100471b8b7613fc391872b0c72123c36986d70bca1a242cf871b0e5e1394253471b8e521c9404187270e36319605a8bb68e53016402e8bf7070a10a43944c638afa172a630c40504b9317e15a81b698bb13742888834839305f40e441b9811e003a023c2b50539003e007804682f305e40dc4c5b854e1e0a62cc2ab10812156217885498ab0bac5bc4b9397263154285850915b931565c98b650a1e2ba25c9c5010a0a140c56f4855887a10ec42a412b82562e4c69c4c53982e32640798c92989f110414d4c4d820e3232625c7f90f8e0bac3ea4c498b1e0f7c1364be3962e0bac57343d987b21192256c509095a2f8c2964c47886638e2621c55f0c1e30fe24f801e929b15cc4a685ca859f0b3c1a6833c82a3111415f85d902a11cd6246873516f930f664980f919f530ee1f983f707f22c2a61cc50f094928c62178389074111ee518847a826b0e5c2af412b826a04ac6714c3788921a3261ac28b0aba093a2f8c5f10b31177e0bc85de82a314642e4400d801a0542619ccb906a632225dfc42f177d30c637981ef075130be2478503094d304e2ae855507cd13562b78c1289a313542aa84d0985b111c34646bb871a111c35d4c2b8ae6172a35ec51f0d79309e168833c82ef1444256400f801e00140bb4c258a2a0a2a611c42d1d1530861c383a0983b03f464a4c1b81ee323260ccc9501e6323a60bc109020603e467b4c1592121aaa0a7c2bf029d08c61188e1898270af46f04c119c3a0e82606c49709a508c634886aa82ab055416241b5839a08c2033c0f900cd011e02381b498130adc14e434185ae0d02603c1551cdd107e15c8de08237107c08d4c05827e01c2600c39317ff0b942af45358a6a16ec29c47cf876613cc27a478b89e61a7a3acc78b0f9e1d6405a88648f9f02c405b87ce8f171e2c41080b3132d2ff62ba859897f70e345fcc58f0abd2fde2088e3e97eb123c2524bf38a0211445f985470a8613d473085ca97e71144280890f17d52fc62b98598873b151c1ce84aa8e0f10d43834bef892e0a2a5f6c58f07c12fae216845108452fa624884f497cf0afc28f806f041d2f9617a8307003d02160098084807300e403b4be38bca1b82116c22d009d2f863428bdf8d220f225eec43d01662eda5edc4350aca09041618b8c976b14145da4bd9891a158c6ec4bd797ae33841a68cdc97af0d441a98d2e97ab349c12d8d6697a728c423b4bd18826387a205c40b0d952f3e28a85c8979b112c1b2464f8842193a5e5c0ad02992f262c5800a978f1104201868c978b0eec2d181389787123c2534bc187fa2efe1c483a2976f0e1c1f983a2976b123c0f5833709f52ece1d985ef0a552ec61d9842109492ebe27984f6975b197c27b4bab9d0e17325c6c2a917192ea62288424974f17c41d14ba58bd61c525d1c5ef07652e7e1c48b9d8cce0dfa5cac6cd074118f62b0863c972704c46724b918a0e0edc5c7c71317052e3628381eb076a19541494b8b8d5a11da5c4c47d08c52e1e6a4812d1a75) (ReplayFast.packedGroup 6 0x32362c4822a98f315944ba824b0a96165c1d14c478a06311a298c5d50a6131de2ea8e2698eb0ac447c4c71855a244a635c5e50db12b7656e85110a1e24ba56ec9570a262b72623c5070a0a24aa604c3bb00c6168c09d4b9f94de10e441f4863973e3024428843710c5302621c843f156d2e7e21d8435087a215a5bcc85516f12df6436843f15812de652c843f107d1cfe53c873f12f12d7626d8bfc96a309fc4604b4d8a96092a5a1cc39168337545f84b1f8aa20ea2586c6c1188d295617284a0949b09d44eb4a4992ce09e44514a3b847214ea366c6cd075127ee2c584cc938b169c4e949bb88a62f4a019c32900660cc24d5c2230a6126a60878e0493330adc0698e051cd204824bac48f0a0638523e7c48f0a061f3a323c5a70c8d25c614087ba921f02fc00f490b881618d43a3489189160a2a444c57d08b23a2a442c70908e921c6487884690c311644a6483796f22612332c453163d0c2e223830b0cc920861538a1e8fe30a9c516475b8e321e323a9c27f117d18ee31d897c8e830a043da473f84ea276239ac2810f851cae13a89dc8e530a043e044fd8726007a069c4fd01a51c9e14087bc8c67140c319465d85021ee232dc65b025e2a6232dc2bf0896169c36a8aae8cb327244dc89b68c7f0ba428e463b825e25fa29bc1c309a113f61a482d70a3904de14582e5069104be1c4844b1a3a1a74344865c81a7034c09781338e6a242a097c0d303d20cd40978137026613f436b85670e7e197c58888890e4e293a27ec1e9066a2a442b3865e8267034c0978a8f109604dc0f483350dae04cc088863b0cb6167c317863f163104ce2b38a55147629341c480b70a120dfc1da86890d320e8c68e83ed0266292209bc567043a086457281e9066a1b5c09b873f151614dc51c8865022218ec32c84f309fa134458645378dae04dc19a81e90ace1cfc545821d04322b941c48537106e08fc39484d111091ca6248857b18d514de19a81e90ace1cfc3938a26826f07a419a8a8f0e5228ec43481110c76196c29b859f0c722c1c2218c9502c61d6c09b4729951e07a4425833514561c9e088862f1c4a18ea375c5510d7d04be069812f0daf0d2417282d7051504be0f483350e821ca409742978b1a09a2097c565076a1a64097873f052e25c44d48111104104be4ba89ab1046044431740d383d20cd409780d30f961bac1578b7910861b5c33388488d2f0e241fd8d1d0d2e1a72375c98512fa1b5c33389828cd71bac4c440d3997207a419a866b0ace034c6468a7481a719ac2b38cb901a604bc0f483350e4e1cac32f86670c6e2a3c1c487530de607bc1d180b710951d4e553874789be2ff2395c335155a199c54886d715511c9e2b381e9066a2ac432f8aae87c315742aa83e08daf15ec27e86d709e60b0463846d789fa1b5c2cf8c090c5d19ae19a81e91972034c4ce89850cbe261a333c2ff17dd091626f895c840b36f4711834a825f034c65c8ae503d20cd409786670cd6159c39387470ace081432f8843048a211a393c56718f21bae157884e8cd714043a9864909e61c5c4c485730b9a0b046048c8e8ccf261c4268205855e2df2097c12f155a261453a8b79040a2a845bc85670a12139462a863787fe1f02102c5670e562d3c4488389016e0dfc34483a307da04ce0b7808a825f08142b38133025e31d4157886110c504be2b3812f0dd60abc441887b110221c4122c6490ae6123c1c486d3048a17aa097c12f0a02199c33583fb17e618da34bc68904920e8a31bc8730c9215cc27286368cd72fcc43c46678ace0abc05b8c790d2e0dfc1fd85470ccd04be335812f111119ae2b382af016e31e439f83fb0cd62d0a099c56702662c645838b1b15fe21a458782af0a1213941da8c550d320fb41fa8beb15e609d41c28bed13f504ce2b3813316ba2d4443f8b5b0a1213941578c5507fe1fc2099c727133221d44488133110d26662b382af016e26644d883fb173e31dc5a049b190ee2d3a4ccc5090e561a545a04727969a34e45b786959a3a0e241fd8668840b1c9c4cc8695040a264a34ac695136226dc4da89bb07fe1e2234ac69513720fec4dd8bf3135126ee24784e509f61b4c3438bf093732fcc4d74695935a26ec34a8d1c9333271c4dc89c5135626cc4cc81338ae60fec27281329813043c6044d0b892e1d224d1c679027519ae3358d1c90ef376c68e478d8af6172a102c99b17e62652097c5670a06123c39f84fb055e1b5c697887681a7034c2de834905ae08141b440d38692006c00b80d305ae0b9465c821d0ad20adc2d381e9066a1724221828b025d1d262c284cc825f020c0ba878d025e159c3a48d13055e210c5f9884c8f1b08ac2c281750f1a1d6c6858a988f1b25fc3a989a30f1a26e44df89c51046114c05984d91a21344e2b3873f18ea197c5a1888908a202dc6894d39911e02dc58c412f8ea615940974d0b9a0e344c2378d0a86570154195486190c22fcc4354aef88a2114c57741338b320e240994d2f8b3e34761c48bea99f7007c67bc3950abd33b62ec853099cf0e243178e2307412c9e22c8b2687d70e5407183ea99c702dc05a87569973338c65c4ca999522d72671c34905ae08e400b8ae500aa0cb265cc205197132a62288b4e826738845f5412f92fa20744c0897f1952114439f812f0266340a670c5031529337634c86aa9973)))) (q (q (q (ReplayFast.packedGroup 6 0xecc1da84f31b8e1a640f68ad9080e2b0c22c8c6283db0cdc6eb820109ea07a4160854703da043c6e74eb38a363ac62248367057218040a0851b1869197e19b84310cbe0ecc1da81e909e6371c0db82c104013abe280850712a5101e1c6840704b93aa626f852a8eb72a2409b8ea9153224643ad833714bd3ab654e827513bd3aae1818c788eb70c0c28382ad0ace31e471e875a9d53090c28a8449057215ac2d3830906ce01ac145855d0aaa180408e80688ccf146c3334ea78ad6146c20f4ea585822f2a751c2b90ad6169c28d844b012538465f9892097d710b41da8699076613cc228863917d6043c2a3854309f63a2c0f48e109d3f0c241454e9788a60fd44a6494392860e2c22c8e5f8c8a108a5e5c5891cbd080627a85410b99017e2b3837f07661934046824b0402017c5e54e958b0e07ea749ce4b06593a46556850d123d3a3e1568e869d072dbc286896295ff2bfc7418b1495d310d42168afe92c3114c71d492f925e2ba428989609d1b059c5e943418d3a179c70c4137826e0c241a04137826e0d12484c3b50af6114c484492f8a1614344974e8388a21e3273cc5e70d3904de28d813692af39e4286850912ad39e65b2851112c139de0c48dbe9ceb0ab448f46fd9b8e1bf214cc29904d139ce2d3866e9ce30ab448c466588a21992737c2130a6539ae15c8e69827a1802730ce61086210b456c4e61967e10dc56746f5821e0b042e786f50c71397e15c8bff97fe06da72eca93085a2a7272cc2ad124539562c6849f0abd394e00d80170195393e22c8451165539364c68431134d392610c81b69beb37d40518e049c8b09d414087929c7b38e452f8431151138e62168e2f886e2972715c4a71c4b37542cc4e238a96270a422c843085a2112708c2c103d9383e1968e4b06d137b622c8b249bd309fc14087629bb710cc21c8a88938719342f2824b138612aa6a4c2e9049d34ee4cc8a9c98f314545f74c758b16157a603c5031bd92d460e18d6095a309ec4b349c385d202b412749998872213a4c9c99310be10dc4414993887e10e456c46d78dae10dc21c8858903f1f2c52f843f10891f2e21b843910791b5e568843f10f519f671b8647821e19f204ac09514ea0d1428b86d7103e191c1a2851716a215a42ea841f012a1f2c28b85690baa107c2d38de9173e0cd42b387cf14e114c628b85308c8f0d1428b8b510baa15a44e18646903f02545a883450a2e15a42ea841f1326207c219899911f60ac44cb8563066a1f3a57ecafd08622aea5fdc5690b4e16242af49f593ea10b44fb4b51812a2d443a08a7896a302544bc4acb8a062fa426d8bfa910f2fa4730878c90eb14441db4823871220661c38b228d2b31d440e465b855e352212ac43d1a75051e12a83c881a710bc21d8aca812b025428c85150a2e38441a34095812a034c2d381471bd1025636b809501a617542b48e0f066a051c32d8b3d0aca21fc43a88231032221c68e82ad0a22376a32dc41f0689051e5a880d38cb6051c04a8a8f155e10bc4c2834501a608e45e0465b812a196c36b8335167a2a84547898515321a544d8c511123d1a562b2869512c60ab44d8465b812a2cf432d8344967b10bc21a8b3c8cb70cd404a8e0f109601bc32d8a8e980b02b41254095812a17546fd441f8b4e107a5a8c5d50ad2191c1a289c38856112c4cc40958dae0252406c2ad122d02564068095028f0d142218c95069218b400b8147180a1802406c0950bb2383c19a8345088612041f6862d00de26642d4842f10e621e4247857309ea1b4c3438705101a08e42fc40958dae025243bc42f086a2a223adc3b309e62fa454b463f92fa25fc68e84510c7e167c3ad89c28ea70ee46ec8551048e0e8a399c38917291cc617586c08c7f15cc68e84510c77167c38c85ca852f070c14b412f855a25d204ac12f1c1e159419a80950c7610bc31f8923153a0ab443b463f871210bc2b285730c7e140c247869512320ab463c8697848e376234ac42f0aca347434b8dda8c7f10bc2b28a951236347434b85071bb518ee2b2891715262a2454582ad0a0e15cc21a848f18f20dfc2f28247073a376204ace2312fa2624399873112fe15cc68e845107f61a542cf869b0e321ab422d8e3708ee11d40808095180d034e4cc80d317cd04be31d8345025e2a7419a843513322a9431f8a92825f04bc3a989bd885e2a223a9c12f1332034c5f3823916a104be19a84351332034c0378be7025e08e43a9463b866a0d1471189990c7626f44d789b70c7f347434e85e50c7e13e2711c42f086a269a31dc335133201bc31d4ac9885e10ec21a8ac89c431a2c21086d89c1f1b5c7074e1d8d323472707ce0f0692384600e8017035137a66f483449c1f04a421e8999068926a60f489a89bd3110c6f48c949c17043c0f64de988861b541a48de90c5921de283887698f31594281837f0c9a1a2463c4e0985021dd26fac1211c0937b6283891a9bd3005c0a34de7888612026f0c5e5106918ce0f48632963f2c7c35f4dc988a6172a6b3c27511fd178e2f18e7c9ac316341364b958aca2e52689c5651a260ee26a4c2ad102934ee21a88448d07123c28184f905d20da429d805f044a13d434182029a7317545574d2f84fa1dd2689c55118c9344610e81b6997325042e64bff843209a2397c51300c61cba171c2e317fd323e1d984f317d1) (ReplayFast.packedGroup 6 0x444c48011012625fc4c2897907f60252057ca3112ee1a1419b8e1c812b0ae40498095002225e456480af130e0cfe69c8976815f18040878ac30d3a1a24518897705d20cdc63c863e8023025400880af15250bbe2f184ee815f3964057415586360cc2057c0af01262b24557856708f20ee42cf838914d2373c05cc10f134902be0498a788023025419f880d151219b439580931592249c2b382b90b4e0ed420e8a8f00220e144a58057922e24e45464011924e0fec5478567077215445ca83a3015e02e41748567124e0ed412884a3050e15cc12383750916124c24a828b0a2a015c17783b51b8e1d0c548801106f239b423d81550b990bbe3a682ee8cdb024c536433f812a24f437a42ef867e19b4177493d927a024c56482b908a21804615810f0e261a6c5614ba9934a043c56149a58572180249ece7112791d3e2c6874e927b024c564856712520ee42cf8a9907120ae452f896b1b9d24e65c8849112911d3e18d84d28deb39dc5d48093124a3ad43a783370ace0ae42b9845117d62fcc44382ad127a24e463c830705ea3ac44d28e0d0dea06da75ace771752024c4928ac905723ad419b8567057231c45f54eb58ace24ec156857308a20ee4745859f05820a740db810f0432195c3038af29d4706f47584e77812629625d4c093124a159c5648935156e0ab41dc83b50b3e371c20e8093160e0ae40f64ac995922ea2492c9250a26141449d4925957a141c4924dad87123732673c3891b9d2ea65d48437085a2ad25d4cab708622be24a5c56b092e273a493c94b0a0a141c4934ac387122ea2494cac30a0a141c4944ac395aa144c4a8430d9cb22622035c44b0a3601ac18649c99da606da4e0c49b09323ac204acea70bb60bfc04a49b5886a10bc59f49b384fe09d4454436783123ac204ac2b90c02024c230811d0896146c2b585a7012a0d9c035828b0aba155403449af885e339a4d2c17f1d6111be6d68d5908de36ca4cfc42d1601263604a835e81270c0c0494969892213da4a1c5790aee25a2452c1c109a51bb60638e288dcf16ec14540938126112420886e704ba16ec376465988a611444cf409388922f2c0494645866e2faa049c0931d4627040638ac30cb222944bf82b9018a02fc322896b0572263437989870e8e250a4c6c69b134a137c4a1c4eb1306228c0c4898d036e086410e8942931b088c10f8943803e218618c84d08c8b270432280931d46031c5618659114a0ae406280bf10c22fc416086f30df20a740db84b3021e3ad42a3894302fe007c1a282e706220c6439089828c8b0ae4322896b821e1802430c65910c222964b5897e90c321844ae89ae8c8b27041c280931586031c7518645135e22944b5c40107ea1e1a452c0931d4627040638ac3070a19144d78eb50de602fc5f888a51372039c76588a31ac213ac13c896a8c8b269c4d0898d136626d44e4833708b219124e4c9a7131a373c4d949c1889209841278391071e3a8c5618093135a043c6f28659070a0fb475a86f317e2261c27588a3137306240cc8dbe914b27044528747130526b615c8148934b269432b89ac935f27244e389af131e0cdc4dc48a5914a066473b88a4938313ac27189c08cb3271c4d7898f066e1962751cac31d4521864d389a110c226da561c4490a2a2b0a75ac69b130a25dc6e7897c931710dc216898a9d630ae400f8e83823a1802511c05d144509c6138827304fa22a2138c79304e21d8a724c5790aee276a214c3b50d32195c2148a5b066e2a0a717c3f508021eda0a4c1730291384e72289e904e61f12708c9df04e61eea705ce4904dd31861c6844918c134e619b8bf28dcf10443734bcb871a3182497c92f0a0a141c280893081270c0c0494bc1892225245c140938126112427f8ac3986a0314561475b9d06141c280896488f311e42828507126511e64b1851315d5024e23c880d08f2024c3ad8567026e2f04229857d0b961c4c71783b697831124549840714f504de09b851b08920d9c0358ac392860a2a23cc0930eb604dc5618479055a39d47098e1088f32b0c228842d0ace0ae41d983b509e6371c34c8e1308f2172c2e8854115cf150c16084f71b9a07a47054479885a159c1dc85a1076a371c1bf85e708a21124573878d17820de423c847507da042c12e855703f6200a5e0caeb1d6a2b8a573c45108922dbc2038b35071639041608bcb143238644004ac388a210b42b38449057215ac2d3851518f238f475885c91cb20ed46e38d3917d61e3419b8ae681271d6c09b8449057215ac2d3859317822b0c27f80929d8b141c2808904958704dc3ad8bc115863b1432e488588a60fd44428c2a9d8b3b141568ec71c23244419b8e109d8f39d4762c451085a159c1da8ec39b8e30aa760c58d0386125c2674ac3826e1d6c5618bc19d622f0475fcebb159b141428389109297252c2898acc9d77247c2898a6497833ac463c82b917823aec32e4ebd88a629ea75dc4511d760ab4488891d066e221a75dc451085a159c5f583b5066e371c75bc78d14c53ac628a8eb0978314545e0828b0332250a75ac58517de3ace2dd822a9c7b145436a4dd7821e0a72561c5931d451d6e3ad8a8892a710440fd49438892157424d8499121e093a3adc303153225c43ad813708923acc56185ad055a254c4aa8929080e0cdc4a14ac39d5e159c22482b91c7a)) (q (ReplayFast.packedGroup 6 0x39da167c0110b4e0ae42258ea30c760b3c31fc5870c7d18ee4ab85010a0e140c4ac42cf859e00444d2810f0cca29fc0b48a8a86ef18ec747897c859f269408782cf06ed1d1660a847686ef008448a8169122d0b3e4d2810f0b4e0ae42258ea31d4e0ddc1678435085a29b431d87130d720d5c546858512a50b3e7538563059e0edc1da87130d3218ec3a1cdcd0a86172a31dcc6314f50b3e2d382b908963a8c1bb8ea7055a0594167816912f50dde7538a8515221f0c1c586570d3a167c2f387191c32390475289e6859f3a9c15c816502d21d3471480c714d505a62be863b0cad0596753874314f62a3c3dc87450afa0fdc24785cb0e261c6435c86d10b4213d423b847502ca05a41bb84f91da22514167402188a200823ecc45108a61f62753c4511d7931ce6398e769d47145c36a4e77891e13da736c2ad1235397e2ab81fa9c7b37fc5fa4e1d8b1207ea706c435085a2bea6e4c2b90dd931c61d98baf891e2eba1a0c34114d931ae73c83c8988f1e2c27a474d8712373434e8689124e0e243a64bfb874e1bac5fa49af98d60dfa319c33705d628c44d7868b021e13cc3198e0497d7158c0974add988e2b721a0c9d90f6a29ac1c5844f0682195a55bc389086a0ae405683a312d62ada5d4c53b00a20cb25a4c2df063d2bfe2b1897495af0e1c53d40b994fe02e44f04ab78d0a1a6432b8a5a938311841f24939870e2f82494c583079108061008aac924f0ff41f787b6910b14042838920901b230437ac2830f751b761c98de48c9309e447f45e391720a0c3d9423184f21e4a100c37914c907b6118847480d7089c45d4057858207a462f401180ae164c0088aff040201aa049c33506bd01ae0358a8900d62a64035809314de01ac49480931592015c2c9801105720e240f6893d08f70ffc3dd41ed8d3a1b4c38a81ed14bd01ae02b859300222bfc03582019d4e015c2c985da80d7015c2c98011012601ac54782b9139229d2035c0570b26004457f80931592015c2c98011125e01ac5488a6d07f6067c52e856b0b4e0de423d888514f62a343dc858b06362704141855f09a622fc1c98ea281df03bc23b406b8126015c2c9806b002102be2a8874c80d70ae44e48b4880af01ac54c806b151e02bc02b8984815f024c53a880d07fa1f02035c0af151201ac0578a9300ae08044be452f8e260812100caff152208041bc8a5c8403245c15c819f032e249c2d382010a5e1b7c36e85e30da2371c2298a7b1782020c54685bb13821bd2100c227117d02be03580af153a015c4bf892901262b242b582b90b4e067c0cb8649126a2adc46b89c115fe0cdc5848201044e14b42708b050b0a157c1c28e5f08b22bc449c80828c932bfc54d8a5f07120ae4494809315920cdc1008e5f08b224640cb819f1252169c324852d118229f427089c101062a5c49cc5bb0de902be03580af002224e457f8ab0927302bc5f9833714d102be02b809315ae25e405783ef067e261c2ea808312f502be228842d015e24e417487130f1a0cfc4c18c79130d2b5e56b8aff1693296469c8a7695af20341fe8ad715ff0ae40cf89c10c02309408e8ecc95af1f0c5f983370f651bd62b585850abe0e5437a480d885a26940878ac30d3a1a241c4880c959b0e4c2af49c988a20e2421a83fb127a1a7438a8ac31c6e26f608782c1008d24f6344874c92731a6c5d4480d85721d3617783a28ca31a6421244558aa20ea4177c0ad1c51015e121805684531a743448a30840b15f46e441ab88a61e3205cc44f1c3102561568c711cea245c4888337010624543ba80b50409015e04a80110126015c2d582ad18e239d448b845100d6244419b8d1d17e6221c34e8921123a1a240d58c7907da0ba45184057812a0044049880d127a015c25a874d0cce2b242b3892f076a10741db87130dbe164c25180b91522194448b89dd14ba1d0c277837908ae1154295852f0452089c17740b98ace24bc1dc859f057202e449c4057927a203404a806b0ace24bc0498ac9076a10741db87130572015c5f58451066e3ada49ec0110baa389c2d382b9002238f4225880d012a024c56685a71c7a10ac2b383b9076a18042cf841d021e159c49c856700ad24e65f58ac3066e2962406c0950022024c49e880d0cce24bc2b38ae90772167c05c89388e9b00442c2849701260ae45fd8601023a1d324a4c2df09a5203649e809315d2159c15c806b125e18041db83b9021e1c4c2cf880d15fd01ae28d806b05fe2704145493d81260ae42d38e3d08962ba42b38ebb077218042cf810f12732ba453a880d95862a3a336c43b15ad025604a89a48c93089c4604095821e159c04982b91ce202544948ac9076e0ee41da87130b3e107454c866d0c911d367598bef0dea0bd41cb46f5892e2fbc5f2831b02fa134a336ce711512159c1dc859f0712373c52f464995f207b455b463f881a07ea1b3c5d501050256008863f012a2a643248e710ace00442d382b90896146c36a8eaf076e1c4c03589df0afe27042e6828b05820be41b389c88c93146c03585a70572112c36a8a991ce23abc544858913820a2c1748c670e6518fe4de80948bc71b7c36e86d11b8e172c2e885411291080636f86dd0da2371c3248941040113be2bf85ca892b0edc249c7130b9502560498a6e8023004404a897c88f73aa45a4874686eb1be425984bc812b) (ReplayFast.packedGroup 6 0xb3e100805f127611446448573085a0ae44bc89870c6625dc225849302cb25e41c481ef0d3626341d041478402017c49d8147085a0ae432c857312f60e2c16782c1036e0a7410c810f02ca035c13342cf885a0ae44b582ce828f123c100805f1276158c15c89430cb2259c216897b0716051c72082c1053a043c12c8164825f165c09741478e261c5437485e7028d191632e897c8403080432e805e85332f7c3784201927625f202fc69f00be2b9c216805712c624ec15c85631ce2163c30086451cb20ee42cf820104320a62322c9c7061a1914166898e9ce3015c49d8e239c26262202fcae7085a1a7c224805712c624ec2b182b9131239641bf83b50d32114410081e900be043c6e683850a8e388a02fc563076e1c4c15c829d058222242e789470a8a017a49dcdc90d3e39c449d4eaf8a061c2a4d7c503135d1a36202868c9c17039c54382cf0582382a751c187032a007a738c2b913922a3c1fd85730a061c2c73884db09d23a8a752c61b1c513a8e15c89c9117e3a3e714861b151a3a0e2c681c3093a0c642694e7185722724293c52713b938e6300813d1c5124ee49d8a749c67163c5ff493b8d3e115449d84010f6924ee49d85730e16136c2748ac38ade0ddc15c85a714e622ec2c681c31c5209b430d8baf01cd26361748517131a0d7c2268335084526f61608bfe935b088c10f84d08d3f004402b8aa500ae1a7c54e45eb847a15fc2f5469f80ae2abc02b89bd12c61a7c1868563086a0ed434c89ad021e2b0c5494e1986360ca24d6c057137a1a7c4b1848f0ac610d418683b5083a0ae44d68e048d3f015c34f8a9c9acf145c1b44c758726127463a4d3985d62c7c36c4c6f89ce1bf234fc9bd00ae1a7c5574baf8726274a34fc43500ae258c5498c6f008e317c08781e915862ebc34f4c6f80ae2a4c2288435058226940878ac30b3e1c642e849638a22140c4b14c6b93c2319e13d87bc98c7015c5524c1584f61eea608cd6711f12f1627286fc8e571cac4be4ae780ae2a4a55bc9e512eb09ec3e0474d84ee1f1237ec5110ac625d43a686fd0dbd293613d87b4937b015c53c49af89d21c2a341c35f066a1a0a4d6c1e909ed255e1568a4d0e5a254e2b189ae92771444281893a924f0ffc1f887da8e17166437986fd8d722f0a323c0571539149e13d87b8883f145c20f44558f6a09ec4ec44298bce0f220b2cc6b0849015e02b801102ca2a52203c48b095505960b280571531059631f8164867f09dc46042cf8afa0e2c22c8a450b9d059602b82cf067e0d040b2437785723a0a1a0c58912a505962478563151229f44bf89df0afa0e2c22c8164867f0b3c281856300ae2a2453e897f14de15f422c8e7105db10bc24a42cf85721bb417682b900ae0b3c53742ed85721bb42258057151229f453787bb085e0e242be84590b961c4c0f7869b176e1094056810f13590b3e53e82cf07e61eea167ca890c66297a0b2c23d02c905a638585ce82cb2e9427740b989ce172c7428bc2812b112c751405780220b3c02b809515162a845308d3906ce2a8a04ac011059e015c56e82b908be02545508a6115160cdc3328645068a31ba04ac057002239b44c0801100ae2a2c04a8a7f15461ef41c5833f0baa323405c409580ae0b3c0088aa114c234e4545405780220b3c0b2805702d202542b18add05720bb41bb864508a90bb6167801102ca015c0b4809505da0ab41b3892085db0d9c4c3409595ba0252165c42d076a1a641db87131c82191c32b40958ac60ae422882cb0682248448f88f90baa0cdc3228887123a0bb404a434188a210b42b182b9068219141db8a830e26318a1a0c2ad130a25ec24783371b7a1a7c2cf84f30e3213ec4a08e408597114421685631222296c214897682d305940b48367152105a602b816500220b3c56e85631c7225f452e8a91151e245c1568ea7076e0ecc38984210f1a1b64546834114d9015e0b282cf057205a402b82cb080e11561b38aac880f161c1bb84070c660fb41fe8e330f85101e1b38a7686ef0d9c533405782d205942288057155a2a0c3e085d507160cfc70c8c8d13c90cfe2be84510d26167434d87190cae26f42e7405782d20b3c228816500222b7415c848f067e0cdc443837700ae101c2c48e29007602f406380e714e609b40e18024880f279c4f189d906831754176405788a200441678add057209442bf83410892031c4d6810f0c721a7c2cf84f30e3213ec02b85ce86ef249c319434192d60d0219fc2b90f66296c1fb8e29018e2adc52c4169859e38e40b282b914ba2a4454786ff13ba05a41658a6d05d613e43dc83fd05d6115435f41699d4e1ee453d83f71b9229b41c382eb182238620b2c011059e05940b4420188a210b40db8e050582043c74585431b9905a656e82b91c720ddc203816908a2161c293856305720cfc4c28201055a0edc3568c6708e9101e2b18add14ba2a3c4be8917055a0ecc21084f90db2020c1748a6d0b7a101a1bbce390ac63a9c1bb81690ac60cfc4c28a8308530ab42be838b0852191c745437786ee245a19fc957055a0cfa0b2c011059e18fc0b24169922234e448f41659c722b74753816515ce149c54187c1040205a41fb8475021e1aac37e804695cf0ae45f9833714b625ac0b44957885a158c1db83b50e261a6420e8451091e174457385ca8e9b123c29681f7178a))) (q (q (ReplayFast.packedGroup 6 0xba427c86b71b8e10745e08aaa935f111415c807502951bde0b2872d0022111437b89bd002211140b2896b0e5a26bc0a08a8f158638fa4d7c3770572381410c80e7135d2b0e1d68368951f11142dd8488937b0044222816512d60ddc39680e70dee0ae409e8e05043226be13685571c7d25ae31786e51c45175e00885d71c691b9600881650bae111439689a5091204f43728c4e92af39d44c248b98aae153a3f6c57b16651cb60b28705881e004232ecb4f166e2bac218865c8d8304f4350465f827a122231cc48f09e918be6e481648a9f29a454984311c15149e13d87d2882711643f64165882618bc0b28a750c72149c56e8985123e299454782ad05d610ec39945278c5e104c0b28a750c7200442ec82b9083e153c2b18985123e1b0454782ad0a2210bc2934639802217642b7841f06ee29942b982eb151e28c42a886fb16ba1c145538975118e27947418ea28a4f0edc4de868282cb18bc209872d0a4e0594319ce0911f10596209862f0e5a18e429382b90022197c319816512ee0a043d94165885e140c00885d90ac6111415c841f0a9e2ffc1608683076e0ab40b246838ae625aa32fc50312fa0ab44a48a5d0876254a31cc5271822149c281801105721cac21786390c66255c4bb4639871210bc28185d9088a124c15686828a4f00442ec856f083e169c15c850306ee149c32f842f071218cc2b989af127a22e436987151782298c31c8ea28cbf123c52e857305d626bc5a188bf09b63a3a293c5d90ade107c15c865f0a4d299e18d8409065d1cb631784130e5a1d063a08978929317643a9c5171bf51cb600885d90ade107c52c8573135e29b419b8acb15861152360c72d1309197e31989d704f61eca317c413057218ec317865f0ac6261c53b86c1155a2484156842f071215cc24787528cbf104c31782b909ca18ec2b186c1129210bc5ef865e929318ec631465f930a39d462a462f8c76104c15c862f0cbe252415c86c1161a2ab43198a66961b13945ef8a6505d62c3232fc62f0ac60ae45e285ad14b229b453b865f14e92f165e28a748c5f0ae4631862f129310bc360ca8f15220b3e272895d17e20b0437982cf036d18be2b782b90b4e18bc5568a910ae60e244d7893d11921b4c38a8bc10f862aa413d8e2913ce186c31cc58d038612744a4462f80220ae42728bdf151e2fc41c486f30c721a6c360845905d22a0c204862f0c0132262048e1898eb279c13d87c295af0e2456b4c6398c629d25bbcb7717e1318e53b8bdf89ca1c2e2b9870a978b244c5e28a768fdb0e2c70b441388262c943f68aae9407102435047ed8826280c5928bdf05721fb261fc5210b911fb63f68a9297bf104c5928a789407104c5928a03155d18be1c4842f088a043c212862f089a0cd4045813f06c1280e5ef80111406004422282b908121a8409f860097bf2f7c53c4c1585d20ca25efc92317be163c0088a93156210bc3768c6f119610245e84bdf86ee00445498ab1085e1bb4637858b11960394204831b182622925e8c31b1d0600cc0de8eb0964b081c008498f84160042209c413131d194632883b495cf15f410085ca931f263c5574ad1885e1972341c5170ac62e541d982e908421a0a4c7c963057229e4549842f150e15f44c74a458afa15fc5004a038a2e271e3168df6936f16144a144138022175c22284650825263e22c898f0b96043c38982cf1c09263e2be8459071629142e5498d8b12250a4b5c7130b99250e2eb8bd0927724ec2178431158124ee580843b159d22261ab8aaa8fdb18cc53446fd87120e2c57b46ed955e2aac02bc4d90df9004602b80110dda2a5232ec4590cb91f763f683f916491e2e3c58dce8ddb1bb402b801115411bd61fa87dc8ddb015c008893b0dda015c00886f50ed31c9c4c046f59b922224376805700220ae43b486f5180e163c2b0891b13022a2c156857308a226f4745488980ae0044444893b885a2a2a444c011180e1bb42b0805700220ae44448dc912751f7620087dc92771bb402b8011180e158415c8769111326047368a7f15163a9c32e4769857229c43a8c9c915151bd63a889808ddb004402b8c628c8f10bc501405f89ea1e2c21340578c8e015c02f89708c8f017c323469f8b16157c33ec49d187d178628b85e08cbb0e2c1dc88890b3e0b046eb8424837b127c0de84d280af015c02f897e8597395400f40579b92017c54c805f00ae25fa119c42f1789015e119850300ae017c1bb82b90b4e197437a82cb0cfa2f0c35b8dc7083a2f0423d869e8cfb19742b784db0d3e0ffc33e87ee8d3f15bc582867d98ea3a8a32ec92715e20fe43e642cb91ae0ffc3b4423380ae140c2b9805f057238a438589af09b62a5c4608c150c363a0c4ef414788b218e202bc05f00ae051c4db420184660f220a3c2b90dda1a7a097c563025d017e0a3820100be015c165865d08a210b415c891f1cea144433e465d8572158c73a89b108a210b474483b915060b042cf8dd70cad0b2e0a3820100be015c1658503085a114415c865d0cfb3a2470982c11c650b2e15c85030ac60b2c32ec2ad1c110b2e14082cb0f6d18e637986f10d36371c33e8424859f07a43688e76828f017c0a3840112761e0a0a3c93b130a051c167820100be24ec15c84510926163c300810f0c7226f471b46398e261a6c31c8337059a25da249cad10f05) (ReplayFast.packedGroup 6 0x6b4134428d970606be259871682f72e0c74283568247171c242407d892215cc2b082790bda0dd42e68c2b02c201f429686df0dc21b442f4840b09ee12ec25e83c1035e048c0f582c5051a198a091c16102f61ba420d82d3076e0a2409142d387820dcc234845d0d4a0a3673d831280fb15cc24885ed0b9a30ac0b0837504f2158411381cd097a1b0c2f486d10dc2102c27b8ea906e611ac0bd837b077e0b4c20d845d0d461a9c03e8945058a0cf4144834f076d05ee146817b024718140914375892215cc5bb8599039a0dd26eac09706de395a6e7c48f0842129a638c56318e1189e12d862686270dc41688312811f023c0274d1f8bf63b7232bc1110cad347611f82a7052933de1818c24994b096412b8d1e98df15541364c63906a37545fe4ba7974e166261ec5030d7220d2608c30317dd069e0d381a5173f0aec71447238af61c8a31cc5030c711a562818e768bc3111c2f0425584aa2e7a32dc65b0d292fe62ea854c97eb140c5fa4bdf856a38a25c0c0a101cd0d8e00e8b8086c30d8c2e1836097a300c471848758ac621d25e6c4750e12173a5e2c563076d2f0e2bb83f90b312246145818917c91896219838901660e8c31286bc848f0dfc34483a3172a091c17488911bb12bae5e18b6f0a162baa5e1c5010a0a2bb2387c70f17e12dfe2288e2c96bb038c6094b4f81c609b25a1c1e304d92cfe11b85230a69262e4c58e4c85f7126417d828a95b32b6452e843b14d92cde756897e8927388c70984928e6710bc39947ed8ae61fb2263c4c70abd2cce2c684d281a300f406847d39c9e1f4c59f4b23868a001a586c01f023a0a7257cc39305cd2b362c78acc8d8f2064363460b88a6182a118c23115e722a4577c27b0ec508c61418230845308a468e41ff83d607fa56cc42f08622962532c5130a0e2992568c44d0ba12b2e2c58cf695872b0c585843715812b0e21a843b15b12a3e4898435123129260bf81f2948b30f408180f3193127a605380e4834300640d049c785ae007a4dec349000d26ce073826c8dbb15ac5fc856b0e9a1b724cec56713391fb62be87ec935f116454348b9857a22e24d2c397014a38a24c7c2bd182638a405e80e4903337a43c182831145182630482668dfb1bf440c8b00917322e46f2496b883a13da3f3c7e71151253e13689478152157a45cc0bd1c510f5e05e801e879b0f5c1e6855e8fcf0b0c45947e18a860e823ecca2f058627a23e9c45316451bb657786ec86b304bc1ac474d8b1e33da396c4491b7e007c05f829a8d531114354470b8ba22e0c5a5845116b11bde0378bcc8ddb2bc422c8af88dcb1f643f384590fb51b1e4c488cb04fa1f1231bc9e90e9a232a317ca1f058627622f5ca9308a22a722ebcb7f03be076c0ea8ca48b3f02942af454f8ae6291222acea7144908ce4be845912f504fe4d98a48825f17ac1f885eb07fe1eda045c06907da004422282b9027e01a41f680110c5e01a41198637002201a4045812f0b1e08cc1f686c7155d08ce045812f0c7601a422a86f70466163c15c8a7709ca15cc5e186b717fe371c16085cc88ab022c097858f0c7601a41f6856300220ae42a784550bae167c186894f085e0ecc2798e7703d20b1c0db459f8b1e167a2ebc6c7127d11562eb8069011604bc2c783ed0022167c22a8ab08baf01a4045812f0b1e0fb400886c714f104be31d80690ac60ae42a7812f12ae175c37286ec825f01a431d854f0e16391c39683f10fa610bc097897a8fa70fc453d472d94da123c53b8a6b0ae6139422c84a71d0a172a385c0690bae0d62372c6e507e20ffc3f0470587f21f52376cb1b169e2b4459b45d780d20fb42eb808a8a9f0fb40088445057238a4300813d028212242dd89c688ab163c549842f18de1bb45e888ca811701a41f68011088a0ae4045813f8bb2145c2448601027e153a045c08b08aa37241bb445588aa022c03486f792260ffc3ba445580d2022c22a86378c6e29d222ac45504670ffc3e182330f711b9657983f90fa517ae53583f90f69022e31d80690116263c1f680110c5e2abc247830d0ac629e44c48a93071210bc1bf85eb13d1167e1f686c68b070e2421786508117372403483ed00220ae42c1862d164a022c53c844d0c02043c549842f071210942cf871909de27a2316c2b91c71160e008858308ca022a2c1c011088a0ae4300813f08ca12042dd854f8c5a0d92209c93f128e0fcc3c0435994f22a1c1f987c4859f160c1c58337086211642098e790845059607283e680d305940348705059e004422282b90a9d0b3e2b680110bb2169c22282b90b9211941ac40698dca01a431d870b059e1ca403446e580d20b3c360c4e50e69197622c8dde8c5f111417e8e3f04c20e3c32e85bb06920d7a167c62f130a18ec034862f05720b3c4c3465d888a12240a2834906c10dde722849280d3059400880690e5a111415c83770a9f2f1c360860086ef05942b6801100d2176420f837705721cb4317854f0dca388c7358c4f134a043c45c454f80221764222848880d318bc0b2856d0022169c4b583770a9e2f1c1c6858f018a01a22a7c62f0dca0c3431d856305721bdc32e81650dee1b94317830d0c761cb42b18011088a153c13082e909f210841d98a93086229a22a7c2b90dca18ec37b896b02ca0ddc3968011088a031473589af021e22e42a7825d0b1a)) (q (ReplayFast.packedGroup 6 0x87c665815d013201746618b7300cd01760228cbf00b2335c0008ccf00ba0ef41e18b8919a9017604b8c83042633247448045197e087c665815d0432331c02d805919ae02641c18005800a03ea02cc059198a087c2638ccb0002333c04c8045197e03840af83c500ba3a6202cccdb00b2085c664405d8036017475e405980b23aca033c0f7070501667448045197e057c033400588fa05ca000c005008a32fc02c84c919a6006c18f8395008a32fc5cd8b990002335c1e783dd012e320c07d807b0102057466582151992157c10d848b198e320c66a8091172e33641998c1b0a52077417485fd0bfe192c1e883e9045e0e041be851303ee11c41bf85e50b2e12ac278407b80360c7c0008cd7079e011404b8c8301f60ef465f8099144608b2000c091008a32fc0af836f1d66006c18f83bd008a32fc04c807b01ba00041c1407b808a3ab202cc25b1989001602280a71c0617ec04b8c83000a33141098cc9008603ec19080591999010e7448c1b19b1001604b8c83014e380c2fd861d0be6023c0028cc900f6010a027ccc9042e336a002c1d7000a013a047c1cf011e001600281b2814f011465f801b17362e64053815f02ae335c66080970156320c06d8045197e02641de83cf01f6037a06dc31f0c56336a053c045197e026406d80971d61010e0228cbf0086026400d8213042a08446628ccb198e057402d80a7098e39f2000ce030002347a070c0451c0d029e72d8ea101c218540bc405989063362022c0990036029c660805902b2336c10b8223043a08846648ccb198e33147448291008a12fc3108ccf1d76335c1a48cd102360dcc311462199b6085c6648221198a07341118ccb043a331c3108cdb0442331402280a71982085c6648e8902b2016400d8ea11d8e39f225fccdb0442331410e8cc7042e332474482231996029c66080a917362e6425a862b199e33640e884be82b3029c66081591d93332c1118cda897f056400d84bf1d8f0dc475ec34919a13aee1ef831e9d6f0dbc6694eb58986132c2af44c78122334a260c4c1098d07c610c81f0811f073c047409181223aca0ebc1d719b13ace04b8c829d6303e46414ead81f232fa703c259197d06d61108cda812f3a3c6698cdb043a331c66d80490396331466c8223042e332c66480970a52095c0da8e0706753a3e01881e300a93a2604b8cd28993132466d4e7987be335a73bc5d90a76170c35049ed8c1e27b2338c4b919b1177e048804e834f05f40d344c5812e14a41c044bf80b6177a1ecc36d19a508b65728cd08013334c25a80090ce20db41b78ccf19b60f6466b40098002002411643d9897e13145cd8b9907b2157a5baccbf01f62dd273ac053066539c67148e6f80760332736c7b312ee0a04534470b8b9a15cc3854c1d9cda307447c4d17952a0fec5384c1d9cda0aa44b643d393c20b0c51343cb87a60f2c2af47cb91fe0b0c483472f8eea1ecc3c187bb0eae1ed43e5872e91f723ec65080f91a2d23ee0868c1c902f18bc1fd881393be1dde1618a24881729e442780b713110efe1df840a87cb163c1f2476f8ede1ddc40b80b510251dde05880b311f51dbe3bb8755016e1dba736c2ad054e241a652c44b06bd316e62d87a698332f8c5b14bd5994a2f5260bcc170ec519a61c486690845305e4608167100d274e60b89d318312aee21e843f157539ae17f8e3c848f0e1c1234e59870e0fc41d148ed871202cc1d1412b825623b272bc40f0d4139561818bca8d63110420786b09c9f01541994de385d22f2a623c3370a0a311c21147cf8ac61f3a4b5c51f1bc519060ff81eb12d61902726c1c303cd391e2df822a9a3b195468e4e458b7e171451d4e3d8a360a2a36ac5190da938967128bf49c7321b421a88829bb710e421a8864908b376c4224e37856210e41db4e3589ca1f0a719c509176312345d84e318a0638f23e8cb0508021f423f7c3fb07fe1fba2e0c3fb07fe1fca2dcc5b90b8237ea137c58d04dd017e28283370862017a711c5cd1d0a30ba70cc2211cdd19be2b6826d129e19bc07341ff855207fa70bc03500ed384e223830904b9382e3a6801e937f247455381eb145125ce207830e91fb23f44b981eb137d38265c1891c9bef170c2e2814a840315f410085ce9bd30e1c2be8e4108a60fbc1004ddf88920d3a016c02d00e926f64de82d7000d375e5e38441080600f412e43c798420e1c1e34d018aca159c3c24cff8892093a64cc56f1c5216dc2af4c7d9ab204046864b6d8b1606f42f6801e96c328a416189e28e8711446e386990e8523c6223826091df139471e48ed99aa33fc0968d0091d723ac5b688ef11ee136447948eb96c223c447684df11d523c626d84e511e12d8627184e909d62d825b6cb6d16d213845b14b6d89ba139c5b64c1b83ba3b9218ac0f70212042c64c42d185a20dc418a4ba5881e313a4e9c10102c6305c60d4955814e039a4a2c2dd063d24d622986a78f6e059c42046a5814203a2351c9d704ea25da331c58b0636135a302c43917a517b624e831d09a517a61c383f118fa0e8a234c4e50a1211762b1863d0a82385220dc0c71399104e5d285ce877f0efc3bd83fb0eed102e49f895507fa1e021dfc40107fe24d21bdce4708250d6e2b789d2822b117408a835b0d450dd6391825702f50d3e6df825c80470dbc0b08022867b171c14d42d38582) (ReplayFast.packedGroup 6 0xaec0fa85bf01060e646f7840b0d1e2efa362c1670d8917ae38185ea8d8b0ff431246b58ac638c22f5c2bb009626220afc5c70b8a057a278c04b05761c0c278898881ff03fc34d82950a963732278c8fb00960afc38184f1057607d46f78a93153a044435a840b14f217ac6d6869d0c9a11c235ac04b0e0607d46f784f11526044447d8a9d057e34ec2e286c50d6a2aba362c567054a1d0c1da46bd859a29a235ac5030a0a2a9453484971d3d13c62df82bb057e012c4278c8d104e20741398756856f1a245df427f904a1bca058c9e10a1e275a025c0b111f60afc02586b50b260aec2e382a504fe124c1668bcb0d1a0c1414088450b2615843e887270f72032c73681110142143c3598815076909fe35e86b505021ed435a82bf0b260aec15b81f507f613c2058c6b504fe02c40c988be8163171c35a8e550d7a012c05882810f6a1a3c3c446bd8d6a23ec4b8404b856e012c35ac785057623ec05882b7106225b44bf897d0802059c35e85a30d6a1b12418c2bb0f051e261fd8bbe8f0b0aec15f881c816323ec15f82bb1062267c3c280b110391e16083878907f61e12058c0b102020aec41887828163267c15d883111da02c2418c2bf19c620c44cfc5c7015a1a32418c2bf07bb0f743da453b8b7e171429d40b1856e0afc15d883112da02c43d3499b88661ee24b4c0831525243e487883092a706140c8801e924f163c73286b2921f0b0c41348fb857e10242e385bf11e305bc24448ed92fa1e0c312897891230e34380482583de2efa40ac2c11a3913c63e88815152629e42058def0f8a1a3c27848158fa20a043dc87b50f4e10bc1c480b707461a3e34785af08e11fe66e38b828fef15942b389788fdf2d7c1fe8b1c8fa320743ab8281109d1f363a585090ded1d2e464898704fa1f0a3a2cce115311cc6551850315591c9639287f90a062002036c06d01951c9628485010fed18ae3158a988e0716fc04146f793021ef413e88c28cd31da455245ff8a1e17fa278c42f11d907462bd84f080bb074402e45ed885e19a20ffc50703fd022e251808a80d3128c034437186e2309a106c36d041906ce2c581b2828b162c2f64035828a00d2366c38d1bad1a062a985590a4a134c5728223000d19e615c8b0c8ce3140c63940b98a0602e2328c50f12a5193e2b08c548c9710ec69c461180261842221c55704d901fe221807e8c8317646f3462b8f82059c4254627866a3292303c1ad0c0d126e2298bcc861703cc68c42fb8a360c2417d8c250aba126c67f830b121d188e2b58bce8c4315d426d85110c79186619986190661187624b8c0d0442133230bc56517390a6614c85988c2b10cc08886508bff10ec398415d8aca0572109c56d042517f62808b768bf7093406745f58d7207bc25385a9176d17ce253864f08e1177e2c583e68b07098c37144fd8a0626c2278c491097913261588063087e374c10144c78b8e38a2262c2ff184912fe223825c89070f9c050816488e308fc153824a87d310e474643e588d61e321efc28309d209e43ce43dd816202d441f43d99ca6128470d801501950f461f28bed01c62dea1e7c815055220c21e1c5650d990e8665b835119690e0e5eb8d2c8703005400c80cc86fb030c05e867c86e70d241b0436f83d6036a1b5c2eb17f50d6e05284fc85970d6c1654315855619e435e40738146048201ac03500e50a4e2288744852311dc66e8422845f00740f9422d87f618f210ec5170bb23742109c5d90e0507de2818c7083bb22440cc866083af0bac61c41cf8d66066c071801e83730c6c29b41b58a8610f45ce41b3893a0c742664179863630320afcef706d1057621e80b3173905660ac80b3016a20920acc86b0162266a0a9cc3b02a60ffc2008af082af1fbc3e8415398762cac61d83fd15ed051e59084531675046e08d87f50fae0fbc3f2411b8236249c3e6411b87f61d2a07dcba11345038618a88fa81bf0ba471240dd8562144c031843f0e49036e280896881770bf447840a78aaa155c33a40998716051a04bc1eb04820b0c154829281230fc4047c38705d610ec1d0408180a214ea033ce39087a10e4585405b936a267c58540598b7a16ec1af404f8aca160a022c51f0ded010e3e985ca8083155413440278a1a1244320400f948a03f40868c4c80131e4c16187a6800b2b941b040018012025c6418001197e057c0a98cd71986001404b8c83036a33140048001197e0574665821b198e009c2fa86170c4d0006007800101cd009e04b8c830086013a007cec90012003c667815d02c2019a004c009198e087466d40098012013c04b8c831d12010402d8e7d012e320c02781b5198a073c6698e9d004e33340078ccf06420162013c0270bbd002602781b5198a3a2404b8c83039e024400480451d910026047800f199e0f3c6698097190602040078ccf009e06d4662836b19a200244a24091801e333c00080e707be023e75b8cd6801f334c02781b5198a025c64181cf1d120db4338800e80f705f44f640679cf232fa02ec36d097213143408e7b1d4202ea02cc1cf1d12000474e8ea11dca023c07d825101c900260e78e890011011665f815d16e900060008ccf07b200046678045198a336c10b8cc900b2025c64186710371016666d8045198a025c10b8c83039e3322022c05919ae0864663805b042633247448045197e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc2008c71120d272609184db0f7e31341408983056a272454646eb8dd612aa626c4db02462a5c6398c4c9907144471b4c7389b6241c09185610f7e10046398a8108a60a044c1818f0836247442483cf0a220fa2639c7bf080231c620282cd071a298c1408983031e106c48e81751092018c0b38b3b99ca2cec03b4c4d89b6048c0ab84db120e048c2b087bf145229cc21a8c4d10920a044c1818f139a2474056851105522e741c48a8c989b136c09186c51519241e0918c4d153e138c46143cf879e0aac158890698ab007400b81a4989b136c27488c4987725541334c39887e2ae259ccded16712276281889c986b1b9414086348a77085429d8e2890f72b94196480f901e13a443d4c138b8632ba59dc30516760cca5fdc56d1b7e273a017c305066600bc1304b3b805e097a590ce8f06590e5e18c83971d69235e46a83f511ad048e0e3811f0a46047c2c68123164214d413680e7046a398a078cdb5197634cc68780f10dc92c860e38b2096670ce41964b21823e0c6c29184d0948314440ae4363802e0d8a428c26d109b039c0508e2880670cc401980548537157424e829b0e0b032460941f184d22cec0f846c1885e10d4520464387ae273230dc23910a505c62ec84650c85048e59f811f823e048c27284db1551047e09184e50b261c14611812309b61394554884d0246139454286c10386163408f817104da039c05080a9174905c60b8861b024613944c3818f0c76370453b838716411b0671a8122824b028c09241718d82048a08fc12309b61394554812310a2048c272817117f604a439a89871666047a5fdc61b109b2144091461b8246186c272884c8c37186c09184e50d9505c60b88b2907f21fca0b8c40107ea1f8a091caa317f605c409184eb0812230c5aec31b0b1e3a0c5eb81bd16ba007c029803f065d30ce22c8ec2984f144c2644c138182007a091caa302462fea0aec38702b9048e27588c3182605c43b481c30b1a09b40b780e7014238a423285bf0245304e6098aa309d6230c3b4861b8b1a0af44e6899f0386186c136814501cd05c655184eb118605c43b484df139a186c7418a9e9847070c5eb81b9044601020b8caa302e2308c27588c298471da45fd8b33832a063c15a856f0b4e16340e1826d0c223a8c33e82df166505c655184eb1186211c60985970ed2047e74181c30b1a063c134826d023e05c410a82231c9a14dc72583251d46306e050812a98272a8c5fdc4df153d2fb64a789b297af070c3a74bcf80f60cb25e6cddb087a21ea5decea3176b0e4c34f4ba7832a2e863008bdf1737028c0664b7f9b7e0bda07fc2ab05862dfc228811101fe1c4a448c40311212e661588874972f0aa443a467183d619c25bec45118452dce088843316e52dee0f5869496ef176c26a4b73876a19545de40fb80c603ea1d0c11107160e823c5cb730c010e863c58bb487071adc20e869486ab38a40ca81870b8e36fc14d434d870603e41d08c33069a0d54643414d824e05320a4c95502912dd60dd801e96e7398c0904b7182a201a259dc95504d52b365668ba692df0e1c1f8893c8bff17fc4b74b2187fe057258fc5091b9d25a619b8968961b028c7144af1854a2e52566c0ad17bd12fe09e816e85ef0bdc25f43d781860f5a4a3c94701cd0e861d08c84955b326c0848d1a952303e407b8ca2948b0e1c30b4a23870e0f22101c22500c6080a500c0c719fd26d621e89b493e7096412b8d208c871104321468f8d1e35a24dac3f1184126c624684d90949269e2208e56934710e431e49a18a360c242238c348ddf0c0c2088e1f0b7616f437746758aaa155c2088674933f006c752496997ea1b6e36d86388cb314a46c346358cb218d44d344739ab611cc6d8444f95222a6c2278a8491f7139c46548ed8b1e0f9c609855b02a5217e22c8a9290af158c2b28b1290a714642fc48518b2613943824831881e110413048259b7e093a0a9cacd1c15046e0a9811a903b276c5438279117920561c58a6c8f3310cc536478f93c22a9413c88c28f13201c4138279109d0e0e5eb838319be0d5469847858a3e37c23a3c85110a61c1c42b474387e20fec46e470595462ac427488c88e073a6c00343ad875a37e2365c7c30502261a35ec0f901e63242243ccf90206325a10dc219043609a2106c3f10e0900ae1068487005518d622c89a08c0715b4301446d8e8e18d406d446b88da3554235846e8d1f096c694446d88da11ba098cb7d087a10ec42f409d92b625940bd895e811305643ae80b70f1d019603280890f4a0fc43cc408987e60ffc50040658f2e27cc1fc89fc805300a404481f9013a04c403243718abe38a405289ec86270dc45b883128be70e3c1c88ea283af10ec1758b1f03ad0d961b28ef306bd17ae2f58ae10a26256a2f5c5110a1e24ca278c96312b6141c5b3440b8d5611d2036c39100d9012e02588fb0b7e102c0418a9c8817102c2df804b12d1102e0258703081629e42e38e5500961c0c552840b14f213c428786bc89e31c0c025868f1562102c53c85c709e22aac34680ad0bd6137436545eb89e2012c555848d03ea37bc2f985ea8d973914465468f8096102c3818a7909e22aac2e382bf11f621142f58567054a1a3c55284d91bc638ca347c5c70096102c3818e5514f1102e2df840b07da1b2c1fe804b0f89102e2f5804b057e) (ReplayFast.packedGroup 6 0x13b610b81e685f30be471e44df8b3e0332267c2a711651316054826a88471d8c27187be86e3038c0ee40f1860626e429c40a7872203c2048c4371d0e0812002c091014e065c1b8800509be108c4c140058122029c0cb8005130e0dc614083710846137c3df44b58876298a258cec10b1a070c11182688847029c0488ec104460a5c05343c79002141c3bf4371800a1cd2168c2d1161210dc55f42d1886a19b2137c5c1161210043ea4199892e2f5a078c1990312007a053c09101e209bc16886b10606103c05383331d1e2e0413642d188823954048426f800a09bc267861c84df206404882d10b6617144a584c504de12c4590831913490b4616884eb117600140488819098a0b442758605092e0a2c17a8667033a22e442a8347125e1c0c174818d092e16342b5894b06e20e1457842d18122001440c84c5092e0a2c17a866705d2067425a84a305a215840ed828311721dfc3e38c270eb90b462b988e511b213b430288e1071210bc51886c908b21a1433d83c70d320b44211476585fe01fc572832884df125c2c6856b04dd181630288d507f21d92302c3f107fe18123b3c8cd087e202a397c43b101103c600280f1099e1cba3a1ce290b8e2092397c00501e2187630e88c88e4f1554339cb811771187626f88c4899f13ac2718aa881e302440788c110b66125c262858d0ad61874137c26f099d18760788091092e30442d981c517f6067c40c46058fc613ac3b340f18122181418380550b26024400284c5082a187424b858d0ad605ac0788bec84df1634111894704dd03c6048856b0c0a0c1c24b82f5000a131430e8593082a05ac4e7858d038a088400f859f0152117c078461d9b8613ac3a188d68c0b02442628593082a012419944c58b1a0c6c30e441f857a1aa2002c0910a2a00140aac5d91bf500ce2048154800b024428a8033031207740098005060636fc20f80bf19fd107e048800519ee155428a80330606065c0ee8013031236fc755801b098a1814071824f0b7a107c4d58268898b02440028cf70aaa0c0c28a803303ba004c0c48dbf1d56006c03b826d083f3a3c18f832c80ef10144e04005812200cc0c98033012214540c481dd003601dc321841f0122145401981dd0036164c002845f068e105408d8013186a39b46d48dab06a201d46794077806602440c98597012200cc0cb8593083e024428a803303ba00142c98415002601dc0ba84c507aa1f42262c65b019e164c20a817510c61f44736812b021e1314174867312f21c9c28988f88e4f15841bf8689078626d405987868ce70a0439744c58a2a0a2c19985551685107e0488515006601060f181dc806702440198cf71032067c020437399e634fc0968d5684230ad45868600807308444194033903202440cf859300720dcc20a8515031a02ac00d831f00650f564aa8c1a86e7024428a8819033e063405581e38b1e048a020c041083d02ae5f28661051500e6048851517de0bd440c88b90b1a164c04880050a2a2fbc40c82f51bca06740f18eab00720dcc20a811b02ea125c2c6856b02d6252c2cf80a90156314c095875686e70c6c191c46107d500362d8800d0d9d0bee2c68523038e133a0f1c3231d1e3032002c51505fe199c2628555093200140c9819903ba0dcc0388ca505f60ccc19481e3169e251217dc2ff000a06640c984c509320dcc03882fb082a0f544934005898a126417f8515000a067c0ce8373067201c46368ae519490016262855505fe2ee433983d506660ca419c800487ab0f5420a467393420bec30243d5898a12642aa85590aba15ac07183d517a231b2302c0a10076032a2dcc283100d010628a8661014238a42df85b9135601022dcc2210ce5107e2aa8bb88247038c5dc411f9c36167a048c09102461c9c08f41238122048c08f841b09b608de3df82811305047e0488605023e04160b789a68123047c30289070246186c0488105046e107c2c98561153e29c448d835914c229fc21d8513070e1da44e682bd015a25bc5508b9d0da61c545e08980883f047c4a48604820b024408f8605120e186c4a4856114e2211c48d87bd14c20ffc21e80b30562144c5ce838915150246082811f0246241c302823709b629cc5318a8105d60244345842109f22a9a082c11f0c0a145c2ec854d0246241c60384db0c361efc14089830ade135420f81e5042226fc08242378bb216e46fd82370b6606fc29a86c50446182242dc43b10b5301e26d812314e6212409184db023e1814483861b123a0ac4288843d12921efc53183ff01660bac1e145058a0a0cdc6474b3b9d1e0cba546c91b13030aa451347df923a0aa45144751928a383a05bc2af016e185a3a6c40107ea1f7a362ce1b0e9918163028a950d8a181448387bd0ea229fc54687278e4e106c4c04a8d88a610044238e3b0d5630cc54547518ea2112434680c70ed11d461668a61080a0e343de840102ea211c14081671302063c48d806316751b163028a950d8a1814538872713020ad43a846c58c0a345c3028a950c0a241c2b087bd144e29c414084351302063c48d82a90d8a27340568a8b07122e744e4cc0715411b165138a710f7a211c3628a8a8c0b136c0918605152d1cb6179872c8c0b136c48381230ac21efc20089c914e62a3454084530502260c0c7841b123a2124288816705621812546c12309b6)) (q (ReplayFast.packedGroup 6 0x1de40f58d748c8f162c18d81bd03e60b2400686470d8235d440b83d30586211451544ad837218ec25686d70f1e279242ec2d90659216e4ec842f13b91b06547885b167a07ac360485b90b607ac51a842d146d191e4fa84350c8d216e5748b0688f711ec3da48458af23aba33dc1b90cf6205615a8ba6901710242ef467b8372041433d47a1902a29aa33dc67b037218ec00685930dae27943c78e4900ca18f23c7c00d0ac232241748e3113c11b5e2b083b50caa09ec351467b837218ec12a84ad8ac20edc379800d11361e3c5f841b9883606e412f85f30a71097e0c38211860a0bcc3828dbf174906e631d856f001a1584108858d038606e4134826d080a213474d894701ce171c2ae80c1049e0ba417e832703ce0894256852d0dae2e8a108c00d042218ec09f8e49108a18f2108c3ed042206e62c681c304d209b474d866f093e06e442685c7053506e611181b8842318ec0c383ed04220ba433d825f032a36fa33dc67b0e090986215825d0fe20982108c3ed1016084409f86f48423158442d821111de281c20087a090b7158413d881f11de1f02405ce3f01761fc61c787048cb319646d747dd854e28a23e3c01118391d863f8898689d7004439a44e580222a32006c7c7000a0034275885b09ca202c3b044e5832e001400684e510b6278237ac6f50fb91a36224868c90b7003442d84e518cd11ee1fd847a90b71f1c0cb800d09d62bba42cca19002224140f589d48fc70bc4336448381d21a941c88c4e801b003400289e704f600343e1413f871a101409f858b0636171c2418e288f2f0b64187420d841a2bd41ff87e28f1f1e3c1fd84010f2d215642a8435087a21f242acb050872219a211c4231576216a424c84910d210ec42e4849887a10fc55e482d905a21ac21c8b08905b10d421e88809057260c157884890530b3422382fd0bc20da44a28b32901f1c1471443df86362db2006c00d0f8e203c1ef481d8cca2ce21efc19d07bd203e006818f0f8d202619b8916900f065c1bb40d381a62ae42188afa8e57383454a44c989921caa3cdc57510a91e3e3cd83ff13ed051e0a38451164d1e265f28c248d1b031c34644db82ae136c68b47678a2e0bc443d8ca48ebb136c5b04751842e33b239fca7307fe1efa395cc3910c9108e55d8866801b108c00681970f8d0036006872a8e5f1d74423472b800a1cac26d8c6a8e57001441989e28db3145c166844705fa1d442f04597928a3a4a211c00d000a165c271880b08451ac635888068d532124158891c8b2f231413c89e281570f4c2e6400d8156003420d87c68b2b0aa4512413f8b160c6c202838d09061a32006c0ab000a16542b585150cce31e417a8343027e17e4028800d0b2e1aa209fc5950cce04fa351c8d90f2504fe564813e8cf70c64194466d830e190a324c9df086e10d44f5413f827e17642ca861d8a2a37ea2cbc2bd06ed165659f83de8a471e9c154877487bf00141ef8af289d3006c1c98164827f165c09f852309d231e417481970b26001439f8ebf166e1a8c395866d04520cdc4ab44e98156004400284e91136152a274c0ab0ac2148c56e8011076610841da8dc70b2a00142e683d301560044002862f1136275c36c89e4827f02ac008813f057a13a463c82f5117113a645984e88a4702ac3338011000a226c291854b93960aa447f4523802200144f089cb13ca23fc0fbc1eb03ed13a62748279114e22ec46388c117b6225a274c0050ac2233444a882d1156235c5c682a906fe152c2cb893c81572cfc0554211905210e421f89ee820b041413d8757087a1ed2082c827087a2762055c0ab085608447558523020a1b5c274861d087210dc404461d8dae13a4407843f119d148e28b882a842302ac00285230cce0842291c0ab000a164c3c4878f087a13a445d44c9887a10ec42c42118ece09e439740ab8f8e148c0cb80050b261e2405586b105621922055c52318f20c1c3e38515031a02ac10885610a463aac3338c7905d2165c3e38197000a164c30e881d11c21c4c3c48e490b9a19ec0ed84c891c307bc1db8c21124913262b087e70f9609e453284c913ad1e2e13d88268bbf0c6c30089e91b8a177a291c78b0f8e148c1e788e08a470ad45ef86010146148c0e088611d452386002856109fa0ed432a841d11c213f44e589e113ca23fc24781eb09ed239613d800891c309ec46cc7c10eea025c3d348d791ae2404281890291af141c2888a0e913709ec3da87bb0f821dd45ed87a689fb13f44e4478b8f8e226c15a878a91370f3c2b980050b2615843c784e911360edc389867a9137144444d48b3800a22cc3f348d59c52398c73748b389d20f4a453c279116520b600288a709d22742414c829086e20b2415c2fd0bc20da4725887a8ecf1d9c4f5843f10551d9e21e843b10511cbe3b3843d0e5d05e62c58178913b376c5e68b029137227444d4895800a24042748894915700144fc84e9115523360028a0f09d222c242ac5770af227fa419c27b0f7d206628f8602901709ec45447c7800a0dda3c3c91b154207ac513475d8562246a39ac921055228b205bc43d016d18760c68c79092e15ac2c5861d059226f42af839513d918762d38c79007e125c2b5858b0c391b264d68c5e8d630ac444b467b8fce1732336c7330e5518763078cfa8c0b17642a645c1885e2a2a09fc005027d) (ReplayFast.packedGroup 6 0x9ec13a85ef004600343ba850706ee11b415e800b0e7e065c3de8c2f0d6e371c32a841d17821a8a13ac27506ee065c236427584f617bc00687bd09fa17f4310889105d22fd435b827904ea371c32a841d0ec61e0c351800b056a2f043df46218bfa17bc13d877506ee11b420d869f0eae1efc4cd805702e231d22fec5ef04f61dd4011800d0f760fd43db82cd0f6610dc5f587830836213457f45ef86ee063c23640238bde1e4c2f78023050622a22f7c02308d915e615a8bdf0c02067c5cd43dd99c60f722a5c0c5017e1982293c51d138e0112236c27915dd008e2bc89e5100e008a057c4411ca9008e2bc87c700460ddc00588ff13c2209c42589e30c4210cc4ee402386ee065c2bc80af00460ddc005852711fe279c4f1846d1395008e0578579039600340fa8bf10df21bc42f78dc70e6e1ce401189e6815f152c2228377057a02bc00685d90bfa188c2048c7a8bfb15e405783770a96176431889d90016278c2ba89e1001a17fc3a989d68a970ddc0cb85790f8e00442a585fd06ee002c47f89df13b2278c4f084350c4117f61bb868d015d008e28085fd12ba30ac011852a8af315e44ba4115977e04520accabd086e2c1a08fc11f0199022604481590fa9211e4898a7714e60dbc50f4579900e15e23cdca1f03d6244a236c1eb08d915e663385790f8e1e6c006884690af05bc50148478a060e6413d8105109a193a2bccc670f8e15e4034827b0eea1e9c0048670901724441548a1c8f8f063c1bb479b949a0ddc0c78579015e003427e827b18ce1e6c3e3884d1016037c448480b93461eea3cdc0df1015107e2b7841e815f02bc3cd800d0b321bcc4238377032e279435c8c2f13c1211e057879b001a1664379837704f61f043d6819718cd202e2f98a008f8f1e2c3ab474590e22a5233dc7c70cb5194615e899e80fb140403e453d8a1226c21d6c2d907590be624c82f88a47158442b436b8ac60dfa165c50f06d50a462168290836b14f40da4293885a0a4a116c4350459056e2b782ca822b056c08a44e38862311a03ec4e300f906f621d8650823b0ab447f40af80160dda054c62b0a0621c43a24029904e059c4ef400b8052164c34f818f023a02bc1f6800b079e02a41df878f05520fec51240a9818e30da005c3ed00520a9433d800b0b2602a2005c67b0b160e3430089e9001502be08e818f005216b4152800d037a004440b841b015d06f60c7869f00520f3c33d885a823b063c34f8029023a202c31881bd0f1e0ffc291480b831e1a7c01482a5079e19ec405411d831e1a7c01485ad054a003408e83cf102e18c4057c78f032e2a346178eaf0d7e150c057478f92260aa450f411d8d3e00a4152856f0b4e19ec3c781950c0204745de467b8b4e19ea3c7c0290d3e0a94405469f80520a94006818f0f1e1a7a41dc84707f221323c7c78f031e004401482a51076216e425827b109b1d5c15887749097209c15888fe908f245415888409037272c15588268fd32a6453a834b15051e3e01482a5001a063c3c7869f879e205c40d869f0fd1206e2c681c31c5209b405e80e68fd31fa40cb8a8c902f247c1548a2a8f1f1e3c09783ed17be061c0ca8dbf0e0a0bcc380478f80520a9441d818f0b5a00343c7881b032e205c0458e4914e229fc1c38acc9037106c40bc197031e00a400686c90e5e0a9441d87e88f1f00a4152883b031e003440b878f00d2206c72485990de61a6c0cb82a514c229c4300810f19ce2a2a40dc19715411e3e01482a51076003440d878f1c9217fc422c913056220fa41dc58d105f070c42848179b92063c01488171037065c39748178052063c364800d0fd3392475747ad8d7230ba3c7c83d05622442364c91f0562212a34fc5930d3e106c1ac469f8d3e0aac62c83f90ead1a7e3d383f91441191e51582ab1095177e173855709a512963dd84350f6900f6307803d061d00a60c781970051127e1e985110f950846108853880532cfc014429b8ade0e345e386cd01821a7a054c01107da177c08d40298d9216340e1826904da00a431d856f001a3a6c24f864701ce2fb400c80a909160a6c10685731c562a8a14dc42b05360fb42b985990de61ae42528aa2893f1b242c681c304d23a6c014863b0ade003424f878f041a2fb424585610c7a0ecc2bb8421094e2cb23c7c6470d91127e364858d038609a41368e9b005218ec006866f093e191c42680e70b8e004c050829b104a0fb4174863d1c0215dc59640979076223c417809710351b260148c748cf716340e1826d0ade038c5d78ea28a6f2c1c21c8868894b122c24e849f094a1c146a441b9885a10e44394065908e10cc5454029801a164c0dc80650c8e16340e1826904da090c4aa884d01ce16fc2e382bd0026028410d821502de01c41118e4d0a6e0c940558d791a82343467a8c7d00523612323c58d095b070c1368e8301c63a8a055c3ed0912046a032c67b0372164c05581bd095a0194293c06913c112b6097806918cd06f615e831b032a1804364811d04322db2055c1b9001a164c0de80ab00ca12b43e5895c895b00344f28e490b2601942cc86f30da2272c5bd89e0815725d4724800d025e16643788dc7108a02aa0dec1b9095a216c0dc84ad0c8e1024164800d037a23946ce41bd8636162c0de81f3001a1e3c29383ff085e1fa23c7c2c9149a0ffc21780090f5a))) (q (q (ReplayFast.packedGroup 6 0x144412a860d07da18fc31780af0c2d0b860cb863f031e0b821d5c89d105a136442a434982ea1eaa170c5250d4a0f3c164817504aa117c45983ab05c20d24542814707ee1fca1a4c3cf0f960f4c5b08511091a136445341b5805218fc0ca80390b0a0a7c71380d51c522e6c300818f079e0b240cb863b0b620fb40ca81750ade02b442186a509be122c12a82e10212392c0f2887111c223341a38563076e0dfc38985e509562e142e685d10e8e06d432a42e184aa0f3c31d890f0f960f4c5cc86ad05c21f1c161845485c3243c12a8b990d5a1c4c27787c68053065401c8ba100510ac6158884e8053065c01c818f11160b840c783cf0592065c01c852302ea21fc3d78e8f0ea61f241a48029077e136c033887917222e0c5b388750e250d2616481750072063c0cb82e110fe06543d787531c960c9c4668e29019a210c051800d06920d84467878a8f5f1d4c08442e1832e063c01c888b031e0f3c164819702ea00e41708753072a038408d8e8f005220e44ec882711fe276c52083d285c3063c1e781970072148c1f684150636162c3d78e8f09a61d4c2ae800d1d72019c3ec844d05c217444b18e8691af1e2c455c1671539222e006806711ad00a641c80291a9921fe3ec862f07fe0f3c48787cb07a61f643ae862f0a2210f405986208f5f05d401c82c90ea6121408447ab8ac61d1460147a98f5e1eac38387a88f8f276c0ae896113ed1e8e542862582ba29da170c7450c49084618d832c8073061c0ca8039024336fc1084039832a061c09080390c1a0b840f28e290e0a36fc1798c1304b91d761e9875d0fb10eae16487c90f960f4c5b08511065f123445342e19c5215bc3828dbf05e6222c170832e807304843d183ab03ca14d401c8223036d0eae3d183ab17bd1e8e714818f080a1044090819707620ebc1d58e4b1ace1a94164817508be003446c87d90fa622aa1d5c40507620eac20881870e0a15bc3e341219c5203040908195030e36fc0c7819710fe38a40c38901018203a471f82c902ea1c14179825d08be16f46f5800d11b21f643e987a31a9e366c1fb86a6920321fc71488ef81823a8c1798317065121fe71480c102421014208818f05920f3c22f800d0eb61f643e98d3b18a221fa3e3c2e106591e8e22f8b2b0fa61f1c693479f887e38023cec7a30f3e05ec3ce48e596362e3451e4485801a1f62086c10d1a4a03e4658410d81fa043464b446588ca1212470c2c902ea1d1443483d30fca354246cc00d1326235e3d887a50482003400487810f621fec40185631719233e5348b85170e33aa466cd2301ee352a459c7c9028e22ae69380f71a9d0426455810901ee325a455cd1501f2327a453c5631c29228e3fd8c670f39226e3dc84510f75048609086008f171e2c4274895859205d40048d510f861d140bd87be911f117c3728d9a8fcb35142948d4a8f9334a407b8d508743200c3af87e50fd61ec43fd87c907421e02227c8230c2d010e3f68042828f051c227407980f2001a43fc54f1d15209620a887f10491dee3b9852300b61c2c38986b903de0edc3bd82a914ad01e62928078911710141798317065d1fce50487f31652036469a48818d720d5a3bdc77b11020d5c3fd48818ef60d5c5a28b550cfe2c4a43fc32703cd17b64fe8a050bda282a43ec3190c1e2cec269487b83822db2265c1e709960cba43cc7ff162e0ff45ac47ef8fde2012439c2eb163921c62de85bb1c960c9c1b4477b96962efc58b477985e20cb2332c6650a1a142c284892a8ccb19944ac851315bd199628785111261051e3bc814709b219923bcc14709b22ce23b9c50d0a222da2170c319128a0b842c887030abd1dc64a282d706511d564b28b6f14ae2d7c50d8bdb163903fe3b887550ee61dec07f877887cf0b7c1f3486b8316190a434c95916a628445888b6517b6293a428c5b50b66001c4de88508bdb11442f644c38ade137c3a984c290cf1b8c714462591162d145288625162521965658bb5003d216e2328c94859f284c59782cf1689076616b880e82db155c1734087810e05b20e9c1d9039a074c65641d9994e07646af48399072096c12b8d24907320e46b2480195222ab23bec8010a1a1df2428c3690689210e00d8017019920f62c68850900f201c65e81d51955201e0ef81d31ad91b6e36d8c2e8feb2bdc06c89fc8fab28e40f589368f8f1fd406c8a0a8f4307ac49f4799887a10bc43c47539c5200ec6f943958636162c1f38e29072a39ba261c4c304d91b5e2298ae68d471a841f7817b16611a860bd8b148d3f2d6c59a870716311a3626c848d03ad1a1e0b786a08cab2acc22c8ab48c83296c1fc87b28af315e452e84331079188e3cc883e8b8317045384621836a18f22feca5f05d629ba23dc47b08020ffc53744cf899e228a08ec11d12cd14de29b8435087a21fa0acc159087610d456a45ef906a2a9a1b5c68706d50dde21e83768b2b2efc5454579887e10c4421446d8f1e0fec0114377885e210a13ac1eb144102be56b87a08047165448c400d956e09d43c9827500460ffc4ec802308020fe413a800d13b602bc4ef400d804610041fc8275001a276c4ef89e111220b3417489d712d2277213cc44d0c8109d613c827b04ea17bc3ba87b50eae2134283843d08da0ddc2bc86d688db09e413d875704ea1ed421e85ef109a003457f87bc84f3) (ReplayFast.packedGroup 6 0x3dc1e28d5d171236e2015cd91045e35dc6c6841b056e0ef40158af91c52263c05683ed013900ae1ae805b0e1636646788713005607f443a409596361e8451e402d804600e4014849d05e20c640b6874901c9008e164802305aa065c0168317007202540eb814c85a30bac4058baa84831e3c31183b309e6211a0ebc46303ad05361648da2812b00a420d80390c5e0b0c0b2818f16c2106c1e9814d09b20b4404a414d8c5e0f4c0a6809482cb0fcc004414d886a17f46d2409585de0532016c3190047063c0148039005a090416c863f003600745f28b9305d2106c16481f3004638a4056816509be367c19881e5012a21a46d18d990a5235fa04ac2dd08422b246d183b3012a1cd216ec4ab09f2123434f86a316ad059631782c300120fcc0b24023803600740168be50a4207cc014803904820b6431f8b9305d2106c1648023000e15bc1f682dd09be38a430780ad0ae2166c27285c908560f0c37642dd85de059216cc01b003a2f9420d800d05921f646d1818f15862e4c3aa82b709b21f7c1704241803600740168be517260b6c014841b001a00e43a489fb099a1f645618523031e38a408d8571015a13945d5402d8052106c0118039032e05b4120802d05b207ea016c0290046063c01c816d065a006c20d8197048218fc016416d893a05b426642d98aae15541734241801a1f642918ac3059236340c78c190eaa05ec120402380720b9401187490c7e1dc40c782d700720b940118749065a065c00d863f0052106c016c3ed0059008e014841b066a00e40cb80e5031e008a072c2d708360b9426889fb099a105474781e10995008e00687d90a462b0c575875504820b84011881717e62a4a016c45f15920b2401680e5015a05346d181d7828e36820a6c66507a618bc5b082c3091a29140a684d90e69053652281d710150396263814c812b13643ef4039805219b40148039012a088416c80e50c1a0c9427640e58592039216cc03906321492072c0070ade0c5c18c859105bd025616e866c807300a401c809501ca145c3f18ca4856f2944509895b16260e545aa412787660f0c5ca84210739045e2d489630ca90396014866d005200e404a80e50a4a389c2dd82f1194903961648095001a14943ec80e500521f8c01c40e58052106c0b9866d0036127457c80e5082a046c692888f01ee353204ac0390052045c09380950aa60352093c0290cda003416b841b00b6063c19a81970a460ca432a83ed05de016c549896300360b242f6822108c203945ea8ca90f9e123c27a878f056e1b4a08bc0290cda006c2928221022e049c2c28468824f176c34084d4822f049c1ae81731bed00e61648029068a00e40cb81170c1a03541f685570aaa161c2c2818f1c52061c05680c709ca07cc56e866d05ce0ba40b284df15ba15c45648baa82cb0f4c3178b6105860e1c24686eb0749045e01c819705920d1400380290836045c01f830f010a0b64292856f0b0a310a08bce29032a02f40b286170aae2c8408b41658cfa149201cc18f005200e420d83450a8a014c01684b9030e065c0f28523010a0c3c16c800d08f207cc3ec8ac30a86046c1df81650ae21dec5d545438592150c6be8cef03f235c225cc545005200e41a2841b1d1e12e408d898f15f219b225cc197083619b416485df001a1f646c78d8b1b3a359425c8c188bbf12742ef461785ce19b22a2c0390661150e16487cb1b26365c6778351122100e60c783ed0052106c0cb85231c52003423c80ad0fb22b0c2728bab0a86151430b80388c93192426d44e589ca1dde3c788170c96202a26fc56309bd192656e800907a618bc161878b0c9210d43bb478b976e1a2c2798639102e29123bdc78f00460aa41fe87a6813b1dec04e42c393b60b0c510474785e20ca2376c6ed1d151a8661885988cab00343ec82408c471a8458c44fd8f322c04219886c86ef0ddc31142e1801a158c3ec83b51b8e2e0c17044df8aca30a43ea8b0e88d3127457288a485c30034555424194a2284c5b3824105c10e565ed8b6685c329445c6895a8073239449f402980722e9c014820b031e065c17083cf0072148c00687b10f021fec3d2875f0a222dcc3f542e1832e00e401482e105920e542e8800d0fb211a408681e502de39da234c00d079e13f41f6884f14f205745434395807200a417082c908121d4c00688570fb2170c08681e50bf10b860148039032e0b841ca810588d204143eb843d0ebd11a61e787c506b21f0c23488a2872b00242048753072a137c40287ff02f61fea26fc79d18ea228c0bd883285c300e4170800d0f1610f453c42e18072065c17084df0a460f3c006875b09dd18462a785cc8ba3184407444ef8a9e2eaa02ecd9d1afa35946cb805d1b1d137e1e7890f0f960f4c3ec851106b2137c21e862e89bf11a43d142e18072065c164802908121d4c1ca82e108ab14946cf80fd1a550b8629183cf0f960f4c3ec8b610eba144441a8421020a0eca0dac8030f6224343c04029807206545d080291c5103fe1db8713001203fc1708790805306d4004818f005218fc0c38039015a1ea40f980ff80120b240ba845f0dca03fc6a78d7303d618aa170c6e51c5906d60ca8039174206d401480391c52063c1e782c90c7e065c0ba80ad0d4a0b8406a857108aa04241a481e517f2218c26dcadd175511561e787cb07a6)) (q (ReplayFast.packedGroup 6 0x104431d80f5049a292407e402b802e0ad416482bb057a0a9404b80ff001a14943ad87d918ae00aa07fc097002e0af40ba8039056a0b2415d82a505fa0c0c33280ff001a149446c88d71aa503fe3ae87d90012207c1e9836b04f62fc420089de812f065c04b8017057a003403382b505761d6c01c82e901fe16dc152856f0a460adc1dc837f076e15442f2871309de162c18d810309d23a8c2038aca8207003403383ed14f21f842e640ff856a121204bc039002e0ad416482bb057a0a9417e8303027e199400687d913260d242774039802e0ad416482bb057a171c2df85c5054a065c01c820b0106389c6f583ed082218ec1268a4901ea0d2407e8e4b03ca0da4470886304820ecc1dd812705d6056421085dd06ae312c5628625012d03f616483490c7605d407589d3112a0eac07f40f5921e18bc161815d001100e600b85c5032e0ad416482bb057a171c152803901ea0034292863b0fb2315c07e8e4b1be2040c09882e10ca9040e00687d90592103c5e5848308aa0e8207ec0f50a4a005c15a82c9001a03e63ec82bb196609345248d09020606d207ac039002e17140cb82b505760af42e385b7054a15bc006863b0fb203d40168523030e065407e8e4b1be204c41db87130c22102418d80f910c903f600b81970b8e0ad415d80f5005a003401c82bd14ce03963ec80eb01c903a62048bc881cb0b2406381048073005c0cb82b505920aec15e85c7054a039400685250c761f6462b802b179600b415a800d0fb20b2415d82bd018203a40ba8d2b1aa603dc2a78116805700343ec806700720edc5c7802a81f32b441f040e5802e0af42e380f5056a0aec01685c5032e003403387550a461f6431d82a509de222c0ba831b0766108415b82c90b6e15bc0c3819510ca0844072848b1c96229c25583690fca29a445582eb10d903d61268016813f03241a7407585c6007a016c5f3049d00a60b78464803b12841e540178052005c222801d005a18b4501885a805b005c2b7801d001a1764164802d043a154c06a87d901ea07942a6402d9c5200740ca818f00ea00b400b820b0b22065c014841b0ade00343ec82c9015a027c0f285f90b6619b45a4860f06520fb42a785230fb224ec01c882315260e8c3428dc7135e174a04fc0f516920cb43078973066101d659f801c805b005c00e8949002e007401484450bb21024240844d10ce065c31882070a4600343ec8195031e0b2403a893b1c522144056802d00722a4c1c4866d0fb215bc18b839307ce0ca42b882e9074e1a146e385d280732c6c3c78b17172224fa016c40919121e5c5e4401d802e00a42b78039003a169c5ef866d0416027c2c882e30c1e18040a08361005200745ef818f0072065c00b820b001a1f14292809f1b921b8c734802d15b60d6403482cf16cd027e00e81970052372400b820b00722f7c3718e690cda169c2b7839308120c5c1f383e30ae21134300810f001a14943e2802d0b961c4c34d809d12762b6c5498427084a0cdc1c48b1a813b0c5c2048746805b00b46ae401d805219b400e809d031e07cc006801704161f6416480390a4a342400d80f9036a03a40798d2a813b00a400b841b003a00e407c818f001a082c3ec82c90a4a1a9469580ad08ce04a40f981b508aa027407e87f501ee0c946a9854f0b9a36646c8813d08fa1c4c1b68d3d1b4207bc04f83c5022903e6006801704161f6416480390a4a0074204818f03e606d44338454818f1af4243409d9a5603e4659405d958e29145604039805200e433681c110c2088c6884039805219b418c8017136e00a40068e29018e00e404e80e503821f64164835908ce017204ec18f0052039401c8017136e065c2e8800d0fb2292424e82c90ade0274747832709a6177c2b883350fb2173455287130da218e45574165855228ba08bc8030f621fec3388780813b111407a81e7013a06d4084847f0ef230fa072c1e1042e134204ec85d098100e60148e29032a02f4336831d10f5005e0148017031e0042016c0f71a6d008e2ca8a708043008448c4017805219b40c78023032e00a401c841b002e006c00e82c903e600b404e85310c1a035431f807507da15c40748e29015a13946bb8cf11a56039408b82d71b2a0d446cc415995c624b45198ad317b627c2072c2c909be36346bb8cf11a56039408b843b06a6192208bc91103f235fc0f281e1196635ac07c825b0f29039626d879b02b1027601482c9007200740f9802d013a003420d84df022e039416a82f11cfe2b0c1648da31aee33c46c88095005612dc5d581fd1245039601480390046003420d82c9005a00740f9809d01ca1d9c0f2853481cb0b2426f8117056e2b0c6c68d7717c602542bd82d0813b106c0d9811b082a367a016c0290072008c006841b0fb218bc0cb85310c1a18fc24f83ed058638a405684e507da2b24522402b94a6257c5b58b5917b6285a011c02305e200e40118029031e00b404e82f9059210646d181d705f2003416483170c7e00ac5bb409d8052106c3178039004600343ec802d031e0be431f82c3070e05945b0858107a6158c246863b045e027418880e5029b123425d8711094d027620d862f001a1f6417c863f05860e1c5b0858107a6158c246822f00360274072c4d909d618ec0a3845f1af6216436082531bb1027631f82c31b6e369c00480e91a6e) (ReplayFast.packedGroup 6 0x163c0428053037e0172042c053001604c4006802b0b1e063c1e7856f1c5217142df85b7030e065c0ca85eb154a1b1406f89ed02a60c5c245816d114e2ea4093405d801a09b4126875280a700ac1c6840511de027a015c00d0ade00ac02981970b12017464685b10b7e047c0098e7080bb00341a08053801a063c1e78053032e148c005813108f200ac0ca80ad010a093470b884307421d4c1a387ed00ba3a3c13382c117550176199834d07da0172042c0850199014e005818f08f200ac70b80ad0192014a015c00d1c5216fc646818f032e2b7471483cf0016023c0ab8523026200ac3e98129076e06cc60c416d95ba0f3c05441579c52023c005818f032e2b740ca8187079e1d0c174802b0253264c054caa50ac602a2047c00b031e065c04740fd8a460ecc2108aa501fa30641ab8128828316fc6464053830e0484029412990e62bb2093cc1915b6136443940fd87720ecc2a884210956151c24683a7162d03ee49d8b1315c22cbc3fd8b6716c62d1419b8bb709221a2c34284f30d3213ec4d48ce6815337fc25584f9091a2daa02bc0571561014e0ba89930206014a047c57900e5020e26c8aaa806b00d4244407395622a9407e8aaa80a7014c4914057954a0d645558a690d1a29e2029c84f14d203fc07d40238a261434576400b831e002a00ace4306d1002e0cb800b0046003400a82b50b1e0b1c5ff4023802a0ad45ef8023083601ca011c00d002a0ad45ef8601015a015c002859300a618b400881430bb202ac0114053902a005602b808f024e0034054858f00ae023c2b78015139a02f4751801d8a2e0bc418b8ca5175216c460040158152015c047800d000a163c28b856f002a04a42b78140802b0054180805301060cb404d801c82530d940388eef06d1037e2b78e290b6e1b1475140a980ae023c09380a881a703245bf8704815304bc02b808f1292023c02b8517001a00142c98415010615cc06f817501a602a46ac40df939a02f475182f10652251465240d3879e01c4327842b0a6e227406f8d66811f0034047841b01a60e3402b8add079e055c09483ed013e03042c7821b000a05c40b6842b17960bcc751416d8ac20ecc210816c82e305d43a287871a8505b60028aff106a1ff42008b5682af110442b4129883600140ba84051ab21d1431585730c9e38942158de281a7015c0478171001a023c06983ed08360f3c56e80050dea04a42468187032a229c1308dbf0072027a069c00d011e106c1e7800515ba15e4327408f8ade003404780d3139a02b40ab83ed00ae05b433685d90b1e0c5c6fd83290b66183a0b6c00503ad055e56e800502ae07043bb8a8c82af001456e816c81a70034047858f032a2b7400280570ade0f3c0698857028316d42e3811f1c51034e069886302ad034e0e0884909920504211408f801a0014097857315ba034c0478a8c81a715cc56e863d01a6023e2cc86f303de1ae4757883516622b8c0478b148057176401541d795ba2b240eb846d02ad075e56e84e50383070431e401d862e00720abc157065e345a0e0c5410aea229c54f41358702047c4218013094204d2093c41b0db101e661d829c80cb078429940578016003402b812700ca0fb41c6809f049a061c060858f0ade1c140e081d900f227b20e0c38d0b1e0fb42b7825d0b6a075a093c195030e019402b83ed1b7e027c01c8057032a061c6df806507da003404f870505ee199420d883b000a1c0413086f5114e1234094409f867a38a204ec0c1019215bc00f860f013d015e005806507da00342b7812f0b1e015c2d386c51d46183c0eb4057801a01940978127139a030c0c380570382027468b41c1801a01940978127139a061c06180570382027413741c1801a0194093812f139a061c06180570b1e05ec0ab809d813a19b20bdc17b05a61c8a02bc005038216b439a8a8d0fbe205c40586db00ae20220e0c3ed000a18ec0f380d306b6070422683d083cf2b640f34127801a0014032863b024e0f3c1bb81e7914e123439f41d785be0ca20e0c6650ac20edc39f81b38e261e3207ac3db0901019600580f50836019409fc2b500e62f7a032c00d01ea106c002863b027e01942b981b2836b103c47841659682129a07ac00b001a03d44e680ad02ca0014011c06917e21bcc0f780228367166475786f30d7217ba0b2c63b001a00140b285c10ae6166475786f30d7220d45a3842f162905b60b68c6301a505b625a8afc82cb001409fc13f0de62ff42cc8a9f0fbe1504453413f8d7204fc39a8a8d06ae1f7a07ac00b0c760034002837701ea15d4354864e81eb166407a863c8127024c4854159891a12f20a0c5751d5d04fe2b083b6827b211c53a41298e9a2a5a093ca7107fe1ef208bc78d187a1c4a08acbbf07520bac5674105871a0bdc3828c2c82070ac4491407380e6180207fc7c51156213a07ecaaf00ae248a07cc51d05d214f207ac6f30bee1cbc44086a881cb27a4300409780de0bc43c24083860239d201cc2f30e0900ce3b989650a12256a00bc1651245003600680170b7e00ae2e28dfa801b00e400b82b505920af42e385bf0056082c04b8033001a149407c4033802e16fc2e382bd007200ac04b820b05760ad4041800d049a065c01980e4812f0c9c478408384be00e2015c039002e0aec15e82b50b7e0a9401581970106389c6f583ed064e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b43a0812f01f21f4421e814080db00d42c986c70c361b2c2848237091a001408c806d02c9046601a840f0b2604e4363406d806a164c363861b0d96142424680050fa201b4736843f106a1ae40a7820f114d00d60028035020b08c40ab40bf9d06163406881c3057e11240c8801f1ac202fc0a440359c5e07ca003c5d90a320aec0c58b9f080622442208213020a00d40ec8119000d012e204831b031615bc0cd8b9f06b60484476804b01c6190c04b815b068a1c0a133c0970c8509861ac825a84bf15cc2f1847b04b73abc2ff8a74839f163c15d818b173e210c3a98e65039d00e6202803b101e00e418b832a84a702f429341f99b760a0c0fc87ba84832efc72c8a7a845f23b42c18b228097012c0c5819b173e0d6c18d80051ce2210c3a983eb039e2f2422682c1045d075e0798a228377128c2848730832b163c00586cb02f608da07cc5930ae61d043658237025e17fc2cc8e6d0de61ae407c414f8d861c4c0eb414b87ba0abc31041398322061406240d1803206ec4d940c58e5a377a05dc5391062155c2ad855d07220e3c0628b750cdd01b6207800b05fa38fc05d806d0f0901be03782bf0896053c068814a822329b42168a6e81a3028c06840a98aa6324a043c3bb0bba168c1db871302220654054829508b604e40b08086839b073439142318ae63aba117c3ed0e1d08961128c26844f20d43fc86b68423230c14187bc82bf11640af420f92f60abc420420794b617a452c41fd84fe2fc20fcc3f50f6d07ce4b8897e83cf1e0c200897e83cb16e43ab41e185d60e9a09dc7130dbe0f9475441078216041c09d41d78f1a0f04390417782ee229c1748549180a20c20e4c3ff0c9d03ee24680fa83830e3c17b41b58cea1bba0d9c31b072d01de1c6807682bb0fcc0ae419781be184a0cac2ab0c29063e2be849a830f1134235417188760b2a0b6c227184d057e1c584e282af1ca44c24143888a197c70241418b321bcc37886d11b8e193c15285ab106e04cc5e0882a826b15742a58cfe825326440d58994824f0c1c17a867880fb0a0c3e087bf00fa1f0a08fc3f712c104561e385010ef9019603288ca81fb15dc14c40fb887e229a06fc00b0ade187a055caff155d023e28a85f881170ce4028820e80eb08c431b406580ca2ac2039c383185d01c66fe86288047008c5b34065844e248a02ec8fb1561016600581c880af0aec0c5880e807b063401e400d801a227c28988d0807b19843c4402396d6137447a401d804624cc2858964801b1434285889880170074005858b095a0032005c01d0016389c2c285bf105e0032014c0a11365002e014801d0016003422f87d30b1a070c6b082691366085400c8013014220f42e38223104a0d5408d8db480530074006858d038626cc41e86510b7e171c014402b909e0aac517401d803a00ac2c381fb003a1034015c01d0ade00ac0068589139a02f44d98e8f191a16c45a48bce8057003401e802b003a16240cb856f191a16c409a402b803a1624015856f018203244d981bb191a07ec2d883b100b100f600e800d028238a200ec01d032e063c015800b007a04fc00e403d81162a92016c89308722d7a00ec02b0ade00b401e800d0b1e061c02b801d0c85015e0058057031e019201ec057005600b4005800d031e27340cb80ad09e201c401e811b002e017453c403d8a2e273405e841f007a154c4d940719562248c5528aab145e2abc1ab81eb070501960cb8a79152610bc039405d80b6113a02bc41b005b00ac2b7800d005a015c0388197030e065403a800d1c5206542c7802b0a2e15bc08f875300ba16c4359822300c901d62db80fa80e3015c016818f079e002c0158071015a065c29184f11292019c08d837f076a1a2434c807501be113c05540718056063c714819500e2057a02bc18f01fa00b201ec1e10c0900b60c7800b007a023c016403d832e015a016c02d032e002c0c78056805b00b412681870056065c0648447001614940c781150b7606d401e4115801604842ed845f0fa631fc301405789fa01ca016c02d0016063c0cb8033079e015a016c02b05fa00b207dc6c501f503f636c802a81f7171c2e28153003e295416d835e81bf21b4437834b110502ae57b8b010cae2c2a03aca3d147e0d2c525405980ea0162016c447005902a62198314811f0b340154085914e123455540578a462a9427e8ab11bfe222201ecd3b00e500ae2b7802b010a169c5ef8dc90cda063c0cb80bd00ae00342c4803d05be2c942c48b211365015e015808517be065c0c7866d1b92169c2b7800d00ae163c01e82df002210241944057801602140c781970bd600ac5ef80ad1b92169c15e856f0c5a1804008814301f6015c5b885d90155021600680850b1207ec2b7802b001a065c4e6841b017a0214206858913663a3c64685b1007a2d241964085801a063c01589cd015a065c56e841b0016005c2918085011e2b0c1dc855101be19b418b8c150151037e1f68a79022a2a92047c01715ba1114204808f01521764174848106520ccc7478c48810b002c006802b032e106c4e680df010a2e0430c8e8f03ca099c111853481bf00ac005818f032e106c4e680ad07da005c56e893b019b113c53c40a9802e2b7449d80a8811f24ec07e402b827e00aa042c0ad00ad014e4e987c4805700340158053081a3872029c00d0056) (ReplayFast.packedGroup 6 0x140c24a80c588a22a4a050c5030ac60ecc5588083163d013e1c484510af6158c5be804f051e2f6204cc0a10032002c0098aab0132158c1668e6d155e02962828a92814300640058a870026028404c8a9d0fda114c052850f1cda178417e8335128a2a4c194838b1b7a0fb4148869d0bce0f2407b87c4814b006454e8a8708a6158c24a40a18032002c0098a9d0ac62ac42848083014239741668e6d06f22eca050c01900262ac42848a9d0ac6397454389091555026600c8e5c8107020c5584013984616340e1801304d20b0400c805b155e140c2b180a0802700640098aaf0a0616340e18563076a371c13482c1013102861da8dc701332a1c7208a9c80273a0c2c680d10856004c6df801f010e093c17e8e608027070c2c680131365021e0508b5080a310bc549404b870e1a5c52240359d0a14f2017c82112f1006602580050032002c04c81e5005e0a0c44b86b10a2200d445d843d039100d602580190016026401782830d62079401a800500a2224417488bf014a231a028c04b0032002c0178283112e144404c86b103ca15cc00288bd07f218f421988be805f0064005809903ca00d42338573009600142b184a30eea1c7c38e884d0a2200bc02888d50f6a0ad421e87a70c9e3804453839f0736152404387b880a32244174899b1c0100be02587750a22002c0f285730b2600bc1ac8050805f1dd40058511109a00142518441018a0fb4731802f004a26cc2ab85391c7e0ba43cf8640818b1dd42888573000a266c31e40a588661ad204cc0190016012c00284a30836273473180ad0076009404c858f04d20b040528283117622fc1ff81fc814b1a0c3d687c08133012c002859306b226cc5f8858d0de61ae404c8283117622f4462848d0be902663ba876318ba1efa01ac0190016012c002803503ca02643798bf1014a0a0c20088c0814b1eec42687c108722bfa04cc56301320a0c44b8c83118102662b1877519061eea01ac0350b1e0064005804b000a128c20d89cd015a00ec0128269058211ec5f8870f0de6226c0f7828300d322ec5df88be806b0064005804b000a158c0fc8bf10de61bec2d0803503ca01a42888e37101901a648a8919023e1dd201ac019000a002c0fc8bf10de607bc2b9841b139a02b475787e88033012c00284a3006a01a432d8099014a00643a086330a22193c1ff81110f0500663668bc7019600640d440a58b261f4421f843d1cda0b343a040998b2601a43e8804b0cb600d400286330a220264052874106b2052c3c1815d12f5029602586330a22196c0028563014a0dfc32685e502ee045a052c04b0c66144432d8005027225ec2bb863c8133164c03487d108661912014c0291ac101a602580050ac618cc28880990e82029403483ff0f060ab41bf88a71c0219342a4839f049501a6052804b0c661444002864f00d2307204cc099006a00142c9889105d219141668e6d12d2055a04cc04b0c6600142c980a501321d041ac81390f0625ec5e183870de607bc5db80f3046603f204cc0a5009618cc28880350b261b1c002856301320fb405d82e9060a0314068858d046e2ec415681178f060fe44bd4099809618cc00281390f0625ec5e186f3172e25b415c80990c8902960528741085e1912052c0350b261b1c05d82fd1cda10c43224035806a012c31981f30b261f4421c8005014a079c088cbeb02ad029602586330a22164c3e884390cb6001422e4035800a00d423d81f3022e191201ac04b0c6600d4088814103ce0ab405241418c8a07cc002811682731444156845c822f11444a64111806a07cc2c98437059a39b2052c00518c20ba435a8156813b21dc088406d91760fc445e4051809600141bb805080d720fc4898a5900d6309a028ceaf0d921172025c09d00da045c02580510316099c0e7405180da012c08b809d0576062c5cf803b0ade001412980a50272214c10e80510135029673880a50ea600ec2b780050b1a3584747809b139e130c245832d06620ba41f68b41095104e6036800b03ca15cc08b8005025e3abc03e85f114ea237c5ee876a809701b400585e3013a04e4025823510a5012e036858f0ae6045c04e800b000a012c12d807d0e7e05ec464413980da002c2f18573022e00142c98260822f027403680f983162e7c01d812081a7163443e409d80da002c069851f0bc6170c2d982bb03162e7c01d856f022e106c4078dbf03ca03e41f681f90b1e0272069c06d03162e7c069841b017a04e408b408b8136086c04541398076149a08bc06d0016001412f40d380da15cc002811701a6073c0ba859302361054757862b1ab1034e0ba85930576062c5cf800b0ade001440780d307da3abc3158c0f06c6206441485da822f01b400580050bc6097c036800b03ca0aec0c58b9f007615bc4078dbf01f200e40fc40f9887e143c2b9800517e23abc22e86f30c8e1ae44e285ee80db164c363806d01f2045c08cc40916b9045e07c85930d8e186c0ca806c81f301b42c986c701f2070c7418bd718de0416071895281f307cc002823701f21d041fd8bfd0df212cc2ba806d0b1e00144ae82d302b103e611b859300da10141c686c7000a06140c883d1089a045c0ab406d80da04bc002810480db01b401a85930d8e3a0c2c680d10386103c0c889531b7e35840508c4e80db15cc01a85930d8e001430d86cb0a12)) (q (ReplayFast.packedGroup 6 0xc08c8073002600642518c5500ae021420d89cd07ae06040be82fb0b1e09a4008805b002e013c10a8e670bad021602e80730032040c0098923023204fc28885631a760eec2d280851195015e00c801300e60464251805701061634055c8cb01171374555408583b628bc0ff8aae809f23a445088db11e6239c45b8511009d0176039811900260064251805d0b1e021420d89cd0186009413482c100b600442788017178a229c38980ba810b01cc00c81030155017603981190032050c02bc0730032040c2b189230a221f14015ca9d150e03fc69d83f71375000e08c80730ade004c00c84a30bb600ac02b841b139a00ec558805d10d6021447584e7028a2ebc47488e708c23a3c2288002810b15bc2c7886b057a106c0428baf0b66022a042c525190225ac3078da502f62f8a02ec4a3004a06940c0805d0e9e23aa02ec58f04da09a411d806500ba019e111866280bb163c62283cd1b0a1fbc0bd887880af01cc009801900ba00ac2c780730232004c00c8057173e0aec0c5803900cd015e009801900e608ec0328148805b00a4747856f0e0a117c3e9800306c500ae015807300260502015c11900e600640a180850b1a046401682bb173e01cc2b78019005200ac2d3836300ae019e08287c480570aec747858d173e15bc015809b06c6015c033810515fe200a055cd3b015502160398013003200ca029c5251b1100ce55888cb016a2aaa016c02d0b1a004c2518e6300e600640ba89b31d1e009401d803304c6014a019c58d017d00b62518013003201cc0198103010a04cc09c802c80531634014414982ea03fc6a341438836012e08d84150095050600c805c827304e421c80b5111904e605a8b58826723a421c8810823301cc00986c681fb10d41c3857d08a603f2022c51d008a0ba419a822880e716244a1807281cf039c3398b9e810f25e413e87b480e701cc04e808680e7021c08c8073173e00ec0c58dbf08362fdc40f41198232004c01741198b1207ec04384350026104445d897904fa129205ac5090169021e2c4808700e62e7c31f8672821f1c1c45e410582ea1d4c1368e8f1001021e1a085890026128c06a802f0f9a021c4bc856303f618fc1f6897b070e15f42298783017203f607e810101ee2f841a540fd870e11dc45a86af01e610a205cc9bb0202291205ac4e71bc21b840e6852c810f021c13e80130b1203543a5802f0c7e1edc2be845301721f02043c013005e162406a84a30f9a22ec31f88bd0ec602d46898707099e0b040f84073868201cc009808681cf398c062c9b3043e02fe073826a810f16240fd8589094610340418e4711a9020e4e680c3017a00944d940738026128c0d1405f9a5e23e2017c8c112fe09f43dd401380160064009802f0dfe0c3430d80190016004c01786ff0cd60c340438a2f155e08e454e80731556031402f40738dfe020a02fc48f0f1a1c4c368869503d20a845f3810f1cda017c549402f8026002c00c802f010e28bc5578073058e0a5a041c1c3001635841868e83020a002c14b82c10386358406b8a9d061a19ac54380bf1bd229e2039c087145e2aac0418072810f0a9c4c4402f8416002c0178987002600bc54d8249068218fc53b871b150901ce2d582a5044e2504039402f802603f4017808702320a5c160828703ea002c0e5801904a21e0c142897f0ca60acc0b383410c7e25e4386897a8233002c4c2802f0b1218fc0f882c10282260a043c013054a021c0e18c8d1ac216f408c8c690c7e014208cc2970582070c6b080d7191a16f414f83ed054a002c1a0863f00a23a9c0578201041d021e2c48087058204640bd8a96823309242c483410c7e05ec53987071501021e2c4863f03e100be0058c5b0ec204cc1528139058200bc4c28141023232342de83410c7e021c02884630c6a05cc068414189b22e0c58f8716805f002c1538249144a0d0431f802f0e0e288209cc00b0ec207d40e582970a4a04e44c2811909b2368c039828912d904e615387dd0e7a1cec08b8a248233002c4c141178b56136441a86b70d72371c36f878d0a5614b422b8dd481fb004c005867a810f002c0438a4281a30344080830a81a333f407b8d02817715042478ca90b9d012e22f87d31b65004e009863f0026082c00986ff0016128c1a08e1d07da027405d8725009502ee2b181bb01a22a2453e80bb14dd03461dc8551076e1c4c7538bd3040a040453d867f14d5028653e8a6f1a2625fa04cca75016a1fa2028cb810291012e2b187b50f821edc3c1848f0afa012a009c0d10032002c04c8a790026158c0288aaf0a0602845558a93085e102407e41119c42078207ec57b0a0a125413c8e6c8143004c08c80d080a300645578c2300a20282068c019150e026453c8aaf1526140c2b180ba81972a4c05dc57d08b20bb204cc01300160064251856d0132163c2018bc711222abc06585d901a202ec51785a71ce6183c250818307b20ae40a140bb80160064247838d0882186c49180bb03ed03463668bc70386021c1ef40cb8026026444882e900322ac40658aab010615ec29e86b71b8e105c5c181590582181a065cc230133026400c8a87155e140c2be856310be125204cc099002502ee2d481eb09ee1b4c4c4823f138502660058019152610cc21887d11cda0bf405d40138032004c04c805b15562a742b1857b155e) (ReplayFast.packedGroup 6 0x19c2c7819903ba038c359826d058206b411b8157051a0742020c01b0ad6163433381c3092e0d0c381894e804b019c02d8025006610ac21a8e550e810096019857300ce016c00284b1004a19ec116804114ee017c53940419caa170c02040678066019c0028e9712f5019e019828100ce1eda02fc56100bd019e1fa800508a6253202fc64f076e04ea02dc03300a3000c3b440338066004454e404b86de0b12019c0510b1e00cc008804b0a2a06640ee80e30d660b0402d80771339016e186892315562abc02f8b9080a300444c480330022012c18685150ace2a1c491857d08a6014463c8aab155e141c443849501220cd402d85e11cd90146543856705fe0c0c736811b14f2016c2898246806700cc008898880670144008803f033200ca02fc42b1caa016a019c01100a200fc3ad8567061a2ac44918aab155e00cc5178e5d076e0ecc5c8871309e60b045e086b30b8a0dc2019c491055a14342b3836f03d61b4c5d6864d00650176181813680a300444c4856700960044186856b150e2ac4491850d00a22aac029c58d0386125c760868117d9014604889091cda10e402d82ff026e1f42027c3890e66377417486268097004401fc003154900ce21b842d00b6266456786bb061204d40568e7308e2291a016c1c1014e384a00cc453002b11d4384878c802316242b4800300661bdc31f822b0b7616c4008849700322fba008c00300661bdc31f8589045616c433d85bf0b7a07ec1f686ef0dfe1d2c016850d005e00542b48011018900de04388ba806718fc37f80150b12323401981bf04d900ce2df85bd00a1004604e8010804b22147484011804a058c6e5855f0916004401280330c6a00dc2b2853f1a02264407b8ae6806f261424a8bad0af623f2019c567076613cc1dc8551006604f404c80b9175a09d448a40338f7e24243db4025804a18d45e984770aca1aac5398dc7025100962b38024802b18fc00a8a9b0cb60d0412a803301421eea019c50d0a022542016c05f112d00660d0807b17d9005631f80190cb605d40168015019e00cc01b88850c5500de22f8ea71a0500ce3b7850d0111005664685bd0b7624bc1848015134100b670e83ed0b120d0412a802d0d4e24d43fb857d07723a2c2ce82c104d6035c05783c8805b033c0ba80250aca14fc2b38d011776264407986d6804b3a9c5e940198cb6000c31d8a95003218fc001829f07da2a540dc874502ea117c40e8c0b17a5006631d865b0c7e000c3a281750682000c3ac889d019e001c70e83ed1a0a051c5e940138a4a341a003c5650ace265a001c1190026128c003858d005a000c4e6837d003221ac18e81c704d2088c26b4019939a0df4061858d004a019c1344003805a001c001811900322e7c15d819b03160d6c07c875301d1006601680070006046403980130032128c01988d5054a17142df85b70b8e17ec0258037007e014a025c58d0ade069c0cb805d1ac100ce2c6829b0d9a013a016c0070b1a000c08c807300260064251802d0836273405e80c30106062c056801f0dfa2abc04b8a79127600ca016c007023200b45cf81c7005100b603980190232001c2c680030ade004c2518103005a23542e285b7155e29e473189b300f6009401b8df10095014e53c8aaf06d2012e0de8a688067044453440238eda008c408402d800e046400984a3005a38a401480c9004900b60018013000e163408c856f094616dc1268e63136601ec418400780060464039856f00260064016858f000e106c15e89cd017a030c05680530096022c01981510092026a025c8f302f623dc2ec85190095014e2c7811900e615bc00980190946014c01282691196022c5578a7900e2088c10a8e5080e3128c0cb821d070a05c4534400780260464001802d0b1e15bc2518007039e23542df85b70b8e3154038805d0886087c359405d8aba15bc1e680f480a723ac01c400780260464001802d00e6006402980070065014e001802d0d9a0e3400981190b1e128c06f804f804a3a6c134402d800601cc08c856f00260064251802d08360af44e680e7015a154c019821d155e29a453c83590c9500b600180730026006401680ab00e6006408c80ad0ade004c02782bb0ce6154c0198519043a084c37e8aaf14d205c453c404f80e6006408c856f0026128c08184f10072013c01d8e631cce00944d98553043a014c02bc5d7042e201a029c81111e603ec469404f849a046201cc0650476014a016c003023201cc0098019094638a45cf85c50b7e248c7318511005a2abc61786b90dbe00e4025ce191356182201ccab100ca14b2016c4a302aa23aa011c8e302ba236a001c119009e2e7c0018023005a0df417d402d8072046401681cf009d008e08c804f0316066c5cf802d015a01cc0098019094600e40e7804b0116008c3b688e911b60ff4325825311a5012e1de8aaf185e1afc2a886b7083a140c3e28a79153a2aac1fe867f0af62fa43258313029900e608c804f0576062c5cf802d002600e2016c0570232013c15d818b03362e7c039856f002600640148e8f005a105408d88cb02d6012c0ef81db195a0824645805d07ae0df4069405d82ea1d4c5cd8ca101c23274096875e805b106c016405780ae012e039801900960464039801908362abc61786bf0b421f1454e8a87023e213a02bc019002601cc055404f80ba))) (q (q (ReplayFast.packedGroup 6 0x160078001001600fc0ce823b001a16340148e8f002216c404d811304560012008c58d092e15bc0e2894b0b3e1fc41d681b3065900160028064801f000471485b7007e003424b858d0ade071c5f6400d800200344e6803b017a003c01e8010801f003c000800d139a02f4062858908360d644e680bd018a00142b8841b0b321bcc0f780ad001601f4034400f800200344e680bd0076004401e8001001a273405e80c50b12106c1ac8001001600344e680bd018a162400888b9033a0be45348065047602b420d80390a4a005c524800f1ade10ec04a40178016273405e80c50b120af4016802503aa358a007c9231562143400b80cc801b0004005803f033a010400680ad033e003c00e8561000a15cc00d803d01821c9c2f181e5184a0ba401081f906f60894047402196f21a84011401b807e0004006819d001e007400d800b16f215cc0028561015a00840368207041a01ac1f8891502da2102010cb790046166437981ef0481006e0208001003a15cc002803f033a003c60f800d049a067c0c6800b0242178c0f281f90bb610fc00d84ff00fa008200dc005001607e45f886f11b8e0794339856101520ebc00d802d1bea01e40f482c101ba382200ec00f000200fc0cf800d015a01040ce8103003a00f4060892306b204c437e8a7914d215941d187c50a261a2c015808d109e080c047401d800200fc0ce8041001e067c0c6801d00160674013401d8016019411d801d020604844c9803308be1f4c620402591e623d4248805280472de442289250c9d0086358863c8037117c0ba81e5087e0f3c092864f06e6144c010400f807e003417f851b0e4e0a2a006c00f000238a42e3803f033e0634020801b00461a1c71485c517be06740058025001a0bfc021400d86b2178c1e7804b001a142c28982830efd0096012802680873a046f840239b7e027a00dc00f000238a42df85c5007e01040288dfb07da006c2aa8e290b8a06745ef800b00460a2a013c92300ca29a453c8565184e213a011c23b07da0f3c17f8327001a175c132816f125e274c02587ff0f62200c4918065004e2ac2006c3cf001a012c011401b9c5217140ce8bdf079e002c0628043003612bc0128c1f068e016c3a8808e80b708ec292892f009601945348d831b020d4c6744051801e000401f819f031a0482025c00503ca193c21f85e2801f000471485bf0b8a00fc0cf818d17be01040ce800b0096105408d805b0aaa014414582ff17ca003c0408618801f307c2b8811b082a08ec02f800f00aa074a007c23b1d1e0884030800f0cb21f0a02fc11b082a05d402f83d5000a213a030c3cf1d1e003c08a82550c7a1f1202fc23b023610540ba895504ca095402f81d3067204ac0f2884e80bf0f3c46588c9112e1434327405b833e002c02184af1c9d01460ba8c17119600146ac4043818a38a42db856f0085012e0cf818d06061d0a020c0410b1219ca021cbed043e0052020c5890002391c714403f800200460058003002200de1088aa48023002c2c480e680030044000805e805f078c5f2402d8432087c0db4011800200bc3638589002218fc0da8067006e0e1c1f7845315ce035c5dc401f8932163c091801e8023000400186f6800300040c980510002064c0018aa50c7e00040c980510022064c000401180221bfc01f40118002064c008820b000619a200ac4c50abd00460008193000619a4021800100060d0470e8a9515461cac1f6802d0022058c1bc8a6100de1472008c0030b262a5453f804108a6063c00a82c10021010e000819300061da454a8a7f0e8a06e4016804187da0fdc70e87fa805b000c53f857d152a114c0b4847705821aac6e381ab00230a5c54f4001808200440018769008601042c986c700061da40008199046e18cc002856100221b2c0168e6d081203c43a081570a4a10ec3228db70a0a0ffc1568782805b01042c98005005a2fc43788dc70df212cc37986d10c661b1c0e58251048a1e340b0804b02ad000602080030ed2004400080438a2a0552000c0410c66164c0008e6d0a26001400880030ed201c45f886f11b8e1b1c07880430e8208dc21d878d0c9e0ab411940018082000c3b48011000217640308667128a01fa000c04100061da428d801100e2000422285930d8e1b2c02182ff046e024c0ab40018022010400187690c66164c02d8e6d0a26196c00287d1087e193c03185610776168c0838c1f0d8e1e0c07880cf07ba0002038c5930d8e03c4097405b8082000c3b480110a36016c0aa86ca80b700b402080030ed200442c987d10cb618cc2b986c7000a143431e843d01e21d02016c04100061da42c986c700220fb4016805b025d0106020805f0021019e45e897b04fa1eda02fc98d0d8d014e47188d311ce057c47a404180a601040cc80410022014c4c6830d01e2267453c8aaf1556016c736843b0149016e20487648083014c02f851500b601040ee405b80a6017c28a80110bb2016c4c6899d061a07745438a7900360e1c18f80611cda2abc32e8a9280c3145417f8ba880bf00444c68a8712462ac4286805b14f2267418680ca80b7014c078801080a70044001820b154900963338024808715ac029402580fe146c17f85971be1004601280110d8d00ce1da8dc700850096019802503e5012e0e880db0096018419d40258066001402d80250a2a) (ReplayFast.packedGroup 6 0x924014863f007600d2009c00f004600a4001801b002614243c18567003a00543df829f07da182c0234013886e027402187b28013000c028800b0f06159c00880010026008c014857f00121efc0258053009210dc04e84390f6601743ab40538a021f02025c0030022002c3c182ad03261dd2024c00f1212011e31f80348013003c0c987750a1a000c3c182ad092e389c2dd828b0ace00245d583030139002600780030f06064c24b8e270b760a2c0c485670582002431f81b5024e00d404e845300bd01061b3800e80770d2c1c3868500731a446e38453007100de2bd857d1501009663b800e802f001400d803717a9002e00280038002003c31f803b001e000c1648bdf015a008c012801700161044025810f005500ee00182c917be009400580630ec6014c02480e08007000c012801700161d8c3528066800700940058763004a002c001800b0092005c0118025021a04245c48d2700ca00f201bc45900c1005e000800b0082003c1608c5f056a086400b80e5081a00f400d802308be01a200bc00f17be00ec1608c5f02fe011c051801717ca19843738dea802f003c1608c5f0432011c74a81fb01da15c402a8017004a0ad400588b1006e230a02ac00f0582011c74a80ed053e317c005860d0432008c02b8839004a015446184d900162a0454b83f70ec501ae6f5800e80d32f54012806480a712fc029406781d6012406340658016116422888dc80c71b8c5ef406188a21f6a02fc84d0929016e14f800e807300e4720405988b22a0202bc057115e28542738a0c80af015c27084dd1421015e46484d91159004e009802880ab002c4644053856a1802028c0050f85005626c8014809b08ac00740358f6e009401a8004809700944604043801e104472f8bf6808300943f3403d807a00143dc403d8016009445f4037985e179401b403984b224a201bc6d30e2a32e434a40318baa1872015c02b000a1ed2015c00b117600960078001005600dc02c8219043e317c012801b04ee088402080090afe00c414f84971a16389c19086e680631ef42738e230f8100ae02b803103960152012c025001d009e1c384530825009600d8277004a1ef463b87bf09ba06c401b85d5004e08ac2c387b708a600ac3e040258a2a008c00d82770002003c3dd85d5045638642c387b70102114c01280eb042a118c5ea4037806e00143c14037839600e2008c011000b003c01b860d082200a400d8273001e00dc06a858712f600144bc40378052006c139800f0c7e25ec22980d9006e00f45738005070a2fdc4bc403d803609cc007803d0c7e25ea01ec029003609cc4c3897706f2119c4c58453007a0e2c4be40418f8609dc4f3403f8baa146451d403d87ee07b201cc00104e100de1f6801b04e6003c74a802907ee25ec13b8035801622f2019c411001d00b61bc802880571e340d781d08053008c0008e11004e008c4bf402780461eec005801b00460cfa00dc0230002006c4ef40218822027200dc027000200ac00980290ac6006c01688ff07ee15f4229851100662764010841b104e212c1f44021800223fc28883f70ac6259c08e887517a60eec34980f7020216bc5a683c8803700b40078569002600ac013802300020ef41fb8453003618342ea822b0a5e154c01082a501fa1b544ec8449075e117c0ba881b01ca0342010c57d07ee158c1db80b112d6209c0b3829313b9006e0fa802b0036003c14f802707ee158c015800113ce1424019841113b1006e2b1800100361cdc39c89e713c6142408b8908803700044f380b513c5004e01580270002004c00d82f900ba22e44ec896707fa00bc4ed84530afa319401b81ef01ee2e2a00dc0210026000400d85650ace276420d8966804300044eb401b801e00ac0138001003603dc0858035004200044b3800f08a615f401b81b513b100de49c8c64806b0004013801b0216004c015819d083623fc4ec8513005e276c019c0fd017100be31f800e8037006c016c00f0002008631f89da8037003c015802700020fdc229857d08ee1ab435781ef0bce06d44ec81d7176d004e00781b5002600ac013800113ae276441385650166059c00d819d12ce064c138401b904e212c00d88fe802700b417c800f005600044ec85650026259c0ce884b11fe39ac24585550456279401085d51d8a2eb40f589ca8027003c0008027104e059c01689d90166008c0ba8243019e39ac2aa849701aa004a016c1b5001d00ae216800113b900a600089e0804f00043c940238416003a008c0010045003e008800e804b38642eb402384e21e0a010cbdf056a37940518600803f061c239846e803b158c28483b48037144c604401180160042003c563000d005e4f9868e802b15fc6e384171706095c0ac4011800201d2007c0010925003601a878c800b0fbc2298435070e081457387130e3207bc2d080ef176d000e45480d911790006000856f000a163c006800f0ab6156464c803b000606342d98667063605e45f7822f17ca1024191400d80020014001800d0016003c2ac803b031a0154008802f18490046292804c801f00040018005001a00ec0c6801f0db900362b78e29031a067c2db801f02a5000e00280010016000c31f8036800b0034002803f18f2003c2d889bd042a1b3a007c00d0b1a00fc24b80010ade001463c818d129627b41d6853b0029)) (q (ReplayFast.packedGroup 4 0x1342dd802507da1e0c01a802b0f861ef422983870a1202dc3ab8011055a1dd4022803c8023013c01e400d80460004019809d005e00a401283ed00060084002802b006a1ef43d982eb0cee3082005c00300210006011800d07320274000805b00260e1c01483ef0015004e0178034801b000c00280130aae01ac2de8023005e00b402d801d0056097417486e500190006017802d003a000c0098571000200640028029003600843c180350f7a08f40218567091a009c015401980b6000c00bc0050f7d0006016805b003a000c01c82e9007a000402c800c8003008c22f8001003200b401d801710260f4c26c801e802f008c01e845f058201ac2df8001000606dc0728219002d00ee00e800300a1003600280510f7a00343df40398006007403585bb0b7a016c194894506be0082018c0050f79006600c817280430014010402d802600742aa8003000a39ac004802180a200b43d9400f8062003a00ec60d001d0066151800e802b1614007401383f6003a005c001001600644f1400b8072114c2054009801e002c00180110f06159c0048031007e183402087bd004600a43ba83ed006a0ab428880210c150026007800b000600243de805100360dd43df829f002610440154013801e000c005878300121ef400d805100260dd43df829f07da) (q (ReplayFast.packedGroup 2 0x1c009819300120004019809d000619ec0078005002e01440148d0100a62422004c00f0006199c0108008800f00bc001800500460044006801b00061e0c01b8007047a00543df848d006a1eec01583870dd214ba00ac003006100460198000801b000c002800d000600040198007004602740178029002a) (ReplayFast.packedGroup 0 0x230016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29560 : (runProg 6 (evenMask 217) (s29560,get4 s29560 0) p29560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h55 h63 h64 h69 h76 h82 h87 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4898 u76 76) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1101 u18 18),Z5479,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2261,Z6308,Z2261,Z2261⟩,Z3373⟩,⟨⟨(R u7 Z315 7),Z5039,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1410 28),(R (R Z5620 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2501 u104 104),(R (R Z6712 u55 55) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3691⟩,⟨⟨(R u28 Z558 28),Z5216,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1751 100),(R Z5766 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 Z2774 62),Z7078,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3873⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5346 u32 32) u96 96),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z2055 u36 36),Z5972,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3032 57),(R Z7711 u55 55),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z35,Z4946,Z35,Z35⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5512 u32 32) u96 96),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2313,Z6440,Z2313,Z2313⟩,Z3445⟩,⟨⟨(R u65 Z415 65),Z5071,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u89 89),(R (R (R Z5639 u32 32) u96 96) u117 117),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2556 u117 117),Z6789,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3739⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5244 u32 32) u96 96),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1846 100),(R Z5791 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2821 u117 117),(R Z7225 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u82 Z911 82),Z5383,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z2157,Z6041,Z2157,Z2157⟩,⟨(R Z3120 u92 92),(R Z7795 u55 55),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4982 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5559 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),Z6521,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3527⟩,⟨⟨Z476,(R (R Z5120 u32 32) u96 96),Z476,Z476⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,Z3784⟩,⟨⟨Z683,(R Z5277 u109 109),Z683,Z683⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5824 u109 109) u117 117),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2939 57),(R Z7393 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u87 Z950 87),Z5409,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2194,Z6124,Z2194,Z2194⟩,(R u126 Z3204 126),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117)⟩⟩,⟨⟨⟨Z259,(R Z5013 u109 109),Z259,Z259⟩,⟨Z1359,(R (R Z5602 u32 32) u96 96),Z1359,Z1359⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z6628 u55 55),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3608⟩,⟨⟨Z519,Z5162,Z519,Z519⟩,⟨(R u65 Z1701 65),Z5741,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2673,(R Z6912 u104 104),Z2673,Z2673⟩,Z3828⟩,⟨⟨(R u7 Z725 7),(R Z5307 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1972 u104 104),Z5854,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7586 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4753 u76 76)⟩,⟨⟨(R u82 Z997 82),(R (R Z5437 u32 32) u96 96),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2236,(R Z6232 u55 55),Z2236,Z2236⟩,Z3319,(R (R Z4872 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4910,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z1114 82),Z5491,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u100 Z2273 100),(R Z6332 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3384⟩,⟨⟨(R u7 Z337 7),Z5044,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1449,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1449,Z1449⟩,⟨(R Z2506 u104 104),(R Z6726 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3710⟩,⟨⟨(R u28 Z563 28),Z5224,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1755,Z5771,Z1755,Z1755⟩,⟨(R u62 Z2783 62),(R Z7144 u55 55),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3877⟩,⟨⟨(R u82 Z894 82),(R (R Z5350 u32 32) u96 96),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u57 Z2089 57),Z5996,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R (R Z7732 u55 55) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4955,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1198,(R (R Z5516 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2320 u61 61),Z6457,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3458⟩,⟨⟨(R u65 Z428 65),(R (R Z5089 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),(R (R Z5644 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2584 u18 18),(R Z6816 u116 116),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3756⟩,⟨⟨Z652,Z5261,Z652,Z652⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5799,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2897,(R Z7263 u116 116),Z2897,Z2897⟩,(R Z4223 u109 109)⟩,⟨⟨(R u82 Z915 82),(R Z5391 u109 109),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z2162,Z6060,Z2162,Z2162⟩,⟨(R u62 Z3191 62),Z7837,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4816 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4986 u32 32) u96 96),Z158,Z158⟩,⟨(R u28 Z1300 28),(R Z5568 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2393 126),Z6576,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩,⟨⟨Z486,(R (R Z5124 u32 32) u96 96),Z486,Z486⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5725 u109 109),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2658,Z6890,Z2658,Z2658⟩,Z3793⟩,⟨⟨Z701,(R Z5287 u109 109),Z701,Z701⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5829 u109 109),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z7453,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R Z967 u67 67),Z5415,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z2212,Z6160,Z2212,Z2212⟩,(R u126 Z3210 126),(R Z4857 u76 76)⟩⟩,⟨⟨⟨Z270,(R Z5017 u117 117),Z270,Z270⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z5606 u32 32) u96 96),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2455,(R Z6652 u55 55),Z2455,Z2455⟩,Z3613⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5176,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1712,(R Z5747 u117 117),Z1712,Z1712⟩,⟨Z2681,(R Z6991 u55 55),Z2681,Z2681⟩,Z3835⟩,⟨⟨Z776,Z5318,Z776,Z776⟩,⟨(R Z1976 u104 104),Z5860,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7603 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4761 u76 76)⟩,⟨⟨Z1023,(R (R Z5441 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2240,Z6252,Z2240,Z2240⟩,Z3324,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4919,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5496,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u100 Z2282 100),(R Z6348 u55 55),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3413⟩,⟨⟨(R u7 Z341 7),(R Z5052 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z6739,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨Z609,(R (R Z5236 u32 32) u96 96),Z609,Z609⟩,⟨Z1765,Z5776,Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z7170 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩,⟨⟨(R u82 Z902 82),Z5373,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u127 127),(R Z7781 u55 55),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4966 u32 32) u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5534 u109 109),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u62 Z2356 62),(R Z6476 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3498⟩,⟨⟨Z452,(R Z5098 u117 117),Z452,Z452⟩,⟨(R u62 Z1520 62),(R (R Z5650 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u82 Z2605 82),Z6852,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3762⟩,⟨⟨Z657,Z5265,Z657,Z657⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5807 u117 117),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7278 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z926,Z5397,Z926,Z926⟩,⟨Z2177,(R Z6084 u104 104),Z2177,Z2177⟩,⟨(R u126 Z3195 126),(R (R Z7846 u104 104) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5002,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1341,Z5575,Z1341,Z1341⟩,⟨(R u63 Z2404 63),Z6589,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3570⟩,⟨⟨(R Z490 u76 76),Z5145,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1672 1),Z5732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u116 116),Z6895,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3803⟩,⟨⟨(R u7 Z707 7),(R Z5294 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,(R Z5839 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R Z7459 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4543⟩,⟨⟨Z977,Z5425,Z977,Z977⟩,⟨Z2222,Z6184,Z2222,Z2222⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5029 u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1396 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2465,Z6664,Z2465,Z2465⟩,Z3642⟩,⟨⟨Z548,Z5184,Z548,Z548⟩,⟨(R u100 Z1739 100),Z5754,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2692 u36 36),(R Z7008 u55 55),(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3858⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5334,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u7 Z1990 7),Z5926,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z7656,Z3018,Z3018⟩,(R Z4769 u76 76)⟩,⟨⟨(R Z1049 u23 23),Z5459,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2245,Z6272,Z2245,Z2245⟩,Z3337,(R (R Z4885 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4933 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5503 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2304,Z6424,Z2304,Z2304⟩,Z3425⟩,⟨⟨Z387,Z5062,Z387,Z387⟩,⟨Z1487,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6760,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨Z624,(R (R Z5240 u32 32) u96 96),Z624,Z624⟩,⟨(R u100 Z1794 100),(R Z5783 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2813 126),Z7199,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3885⟩,⟨⟨(R u82 Z906 82),(R Z5378 u117 117),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R Z3092 u64 64),(R (R Z7790 u55 55) u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4975 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1221,Z5545,Z1221,Z1221⟩,⟨(R u62 Z2364 62),Z6500,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3505⟩,⟨⟨Z460,(R (R Z5116 u32 32) u96 96),Z460,Z460⟩,⟨(R u126 Z1536 126),Z5711,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2623,(R Z6869 u104 104),Z2623,Z2623⟩,Z3776⟩,⟨⟨Z677,Z5272,Z677,Z677⟩,⟨Z1885,(R Z5817 u109 109),Z1885,Z1885⟩,⟨(R (R Z2929 u104 104) u116 116),Z7303,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R Z943 u23 23),(R Z5404 u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2187,Z6108,Z2187,Z2187⟩,⟨(R u126 Z3200 126),(R (R Z7852 u55 55) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5006,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1347 28),(R (R Z5598 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2413 63),(R Z6600 u55 55),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3594⟩,⟨⟨Z503,Z5154,Z503,Z503⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,(R Z6899 u116 116),Z2667,Z2667⟩,Z3809⟩,⟨⟨(R u7 Z719 7),Z5300,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1949,Z5845,Z1949,Z1949⟩,⟨(R u121 Z2958 121),(R Z7484 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u28 Z987 28),(R (R Z5433 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2226,Z6212,Z2226,Z2226⟩,(R u126 Z3304 126),(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5034 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1403 28),(R (R Z5615 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2478 u64 64),(R (R Z6688 u55 55) u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3663⟩,⟨⟨(R u28 Z554 28),(R (R Z5195 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1744,(R Z5761 u109 109),Z1744,Z1744⟩,⟨(R (R Z2743 u55 55) u61 61),Z7044,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R (R Z5342 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2044,Z5956,Z2044,Z2044⟩,⟨(R u57 Z3022 57),(R Z7683 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4776 u76 76) u109 109)⟩,⟨⟨Z1079,Z5467,Z1079,Z1079⟩,⟨Z2252,(R Z6288 u116 116),Z2252,Z2252⟩,Z3353,(R Z4891 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4899 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1102 u18 18),(R Z5481 u109 109),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2269,Z6313,Z2269,Z2269⟩,Z3375⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5040,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u28 Z1414 28),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2502 u104 104),Z6713,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3696⟩,⟨⟨(R u28 Z560 28),(R Z5218 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1752 100),Z5768,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u62 Z2777 62),Z7079,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩,⟨⟨(R u65 Z856 65),(R (R Z5347 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2056 u36 36),Z5980,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3034 57),(R Z7722 u55 55),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4786 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4948 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2316 u61 61),(R Z6444 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3446⟩,⟨⟨(R u65 Z418 65),(R (R Z5075 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u89 89),(R (R Z5640 u32 32) u96 96),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2560,(R Z6791 u116 116),Z2560,Z2560⟩,Z3752⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5245 u32 32) u96 96),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1848 100),(R Z5794 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u87 Z2858 87),(R Z7260 u104 104),(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4211⟩,⟨⟨(R u82 Z912 82),(R Z5386 u117 117),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z2159,Z6044,Z2159,Z2159⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7796 u55 55) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,(R Z4810 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1288,(R Z5561 u109 109),Z1288,Z1288⟩,⟨(R u126 Z2388 126),Z6524,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3531⟩,⟨⟨Z483,(R (R Z5121 u32 32) u96 96),Z483,Z483⟩,⟨(R u63 Z1566 63),Z5718,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2655,Z6886,Z2655,Z2655⟩,Z3786⟩,⟨⟨Z685,Z5278,Z685,Z685⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5825 u109 109),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2940 57),(R Z7432 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4437 u32 32) u96 96) u109 109)⟩,⟨⟨Z952,Z5410,Z952,Z952⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,(R u126 Z3207 126),(R (R (R Z4835 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z267,Z5014,Z267,Z267⟩,⟨Z1384,(R (R Z5603 u32 32) u96 96),Z1384,Z1384⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6632,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3609⟩,⟨⟨Z535,Z5163,Z535,Z535⟩,⟨(R u65 Z1703 65),(R Z5743 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2675,Z6928,Z2675,Z2675⟩,Z3829⟩,⟨⟨Z758,(R Z5308 u117 117),Z758,Z758⟩,⟨(R Z1973 u104 104),Z5855,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7587 u55 55),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4755 u32 32) u76 76) u96 96)⟩,⟨⟨(R u82 Z999 82),(R (R Z5438 u32 32) u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2237,Z6236,Z2237,Z2237⟩,Z3320,(R Z4873 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4911,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1119 82),Z5492,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2274,Z6337,Z2274,Z2274⟩,Z3385⟩,⟨⟨(R u7 Z338 7),Z5045,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1455,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1455,Z1455⟩,⟨Z2507,Z6727,Z2507,Z2507⟩,Z3712⟩,⟨⟨(R u28 Z565 28),Z5226,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R u62 Z2786 62),(R (R Z7166 u55 55) u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3878⟩,⟨⟨(R u82 Z895 82),(R Z5365 u109 109),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z7772,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4956,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R (R Z5517 u32 32) u96 96) u117 117),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2348,Z6460,Z2348,Z2348⟩,Z3469⟩,⟨⟨(R u65 Z431 65),Z5092,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R (R Z5645 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2585 u18 18),(R Z6817 u55 55),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3758⟩,⟨⟨Z653,Z5262,Z653,Z653⟩,⟨(R (R u100 Z1866 100) u104 104),Z5800,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z7264 u55 55),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u82 Z916 82),(R (R Z5393 u109 109) u117 117),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z2166,Z6068,Z2166,Z2166⟩,⟨(R u62 Z3192 62),(R Z7843 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4817 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4987 u32 32) u96 96) u117 117),Z162,Z162⟩,⟨(R Z1313 u18 18),Z5570,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u126 Z2394 126),Z6580,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3550⟩,⟨⟨(R Z487 u76 76),(R (R Z5125 u32 32) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1659,(R Z5726 u109 109),Z1659,Z1659⟩,⟨Z2659,Z6892,Z2659,Z2659⟩,Z3795⟩,⟨⟨Z702,(R (R Z5288 u109 109) u117 117),Z702,Z702⟩,⟨Z1924,(R Z5830 u109 109),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7456 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4455 u32 32) u96 96) u117 117)⟩,⟨⟨Z970,(R (R Z5418 u32 32) u96 96),Z970,Z970⟩,⟨Z2217,(R Z6168 u55 55),Z2217,Z2217⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z4859 u76 76)⟩⟩,⟨⟨⟨Z291,Z5018,Z291,Z291⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z5608 u32 32) u96 96),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2459,(R Z6656 u104 104),Z2459,Z2459⟩,Z3620⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5178,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1729,(R Z5748 u117 117),Z1729,Z1729⟩,⟨Z2684,Z7001,Z2684,Z2684⟩,Z3837⟩,⟨⟨(R Z779 u32 32),Z5324,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1981 7),(R Z5864 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7604 u55 55),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4764 u76 76) u117 117)⟩,⟨⟨Z1032,Z5454,Z1032,Z1032⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,Z3326,(R (R Z4881 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4921,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5497,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u100 Z2285 100),Z6404,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3415⟩,⟨⟨(R u7 Z342 7),Z5054,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1469 u61 61),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 Z2524 57),Z6744,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3718⟩,⟨⟨Z620,(R (R Z5237 u32 32) u96 96),Z620,Z620⟩,⟨(R Z1787 u36 36),Z5777,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2792 62),(R Z7171 u55 55),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3882⟩,⟨⟨(R u82 Z903 82),(R Z5374 u109 109),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u121 Z2123 121),(R Z6024 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z7783,Z3071,Z3071⟩,(R (R (R Z4800 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4968,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1209 87),Z5537,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u62 Z2358 62),Z6480,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3500⟩,⟨⟨Z453,(R (R Z5102 u32 32) u96 96),Z453,Z453⟩,⟨(R Z1521 u32 32),Z5708,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2607 u116 116),(R Z6855 u55 55),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3763⟩,⟨⟨Z658,Z5266,Z658,Z658⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5809,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2926 u116 116),(R Z7289 u55 55),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R Z938 u23 23),(R Z5399 u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2183,Z6092,Z2183,Z2183⟩,⟨(R u126 Z3197 126),(R Z7849 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4827 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5003,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u28 Z1342 28),Z5579,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u63 Z2407 63),Z6592,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3582⟩,⟨⟨Z491,Z5146,Z491,Z491⟩,⟨(R u1 Z1677 1),Z5733,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2663 u116 116),(R Z6896 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3805⟩,⟨⟨(R u7 Z710 7),Z5295,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,Z5840,Z1931,Z1931⟩,⟨(R u121 Z2954 121),(R Z7460 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4711 u117 117)⟩,⟨⟨(R u28 Z978 28),(R Z5427 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2223,Z6188,Z2223,Z2223⟩,(R u63 (R (R Z3237 u55 55) u61 61) 63),(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5030 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1397 28),(R (R Z5612 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2472,(R Z6668 u116 116),Z2472,Z2472⟩,Z3644⟩,⟨⟨(R u28 Z549 28),Z5185,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1740 100),(R Z5757 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2738,Z7031,Z2738,Z2738⟩,Z3859⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),Z5335,(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u7 Z1992 7),Z5930,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7657,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4770 u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5464,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2246,(R Z6276 u104 104),Z2246,Z2246⟩,Z3341,(R Z4886 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4934,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5506,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2306,Z6428,Z2306,Z2306⟩,Z3427⟩,⟨⟨(R u1 Z389 1),Z5067,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1495 u89 89),(R (R Z5635 u32 32) u96 96),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u121 Z2542 121),(R Z6762 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨Z625,(R (R Z5241 u32 32) u96 96),Z625,Z625⟩,⟨(R u100 Z1799 100),(R Z5784 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2815 126),(R Z7200 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u82 Z907 82),Z5379,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z2138,Z6032,Z2138,Z2138⟩,⟨Z3103,Z7791,Z3103,Z3103⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4976,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5547 u117 117),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u62 Z2365 62),Z6508,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3517⟩,⟨⟨Z461,(R (R Z5117 u32 32) u96 96),Z461,Z461⟩,⟨(R u126 Z1544 126),Z5712,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2634 u55 55),(R Z6880 u55 55),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3778⟩,⟨⟨Z678,(R Z5273 u117 117),Z678,Z678⟩,⟨Z1888,(R Z5818 u109 109),Z1888,Z1888⟩,⟨(R (R Z2930 u104 104) u116 116),Z7362,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R (R Z4369 u32 32) u96 96)⟩,⟨⟨Z945,Z5405,Z945,Z945⟩,⟨Z2188,Z6109,Z2188,Z2188⟩,(R u126 Z3201 126),(R (R (R Z4831 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5007,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1349 28),(R (R Z5599 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2415 63),Z6604,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3595⟩,⟨⟨Z514,Z5155,Z514,Z514⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,(R Z6900 u55 55),Z2668,Z2668⟩,Z3823⟩,⟨⟨(R u7 Z720 7),Z5301,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1957,(R Z5847 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z7486 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u28 Z988 28),(R (R Z5434 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2228,(R Z6216 u104 104),Z2228,Z2228⟩,(R (R Z3315 u96 96) u127 127),(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5036,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1404 28),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2480 u64 64),(R Z6696 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3666⟩,⟨⟨Z555,Z5198,Z555,Z555⟩,⟨Z1746,(R Z5762 u109 109),Z1746,Z1746⟩,⟨(R Z2744 u61 61),Z7049,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3863⟩,⟨⟨(R u1 Z828 1),(R (R Z5343 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2052 u36 36),Z5960,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7686 u55 55),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4777 u76 76)⟩,⟨⟨Z1080,(R Z5469 u117 117),Z1080,Z1080⟩,⟨Z2254,(R Z6292 u55 55),Z2254,Z2254⟩,Z3355,(R Z4892 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4901 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1108 82),(R Z5486 u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u100 Z2270 100),Z6316,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3378⟩,⟨⟨(R u7 Z335 7),Z5042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5622 u32 32) u96 96),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R Z2504 u104 104),Z6723,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3707⟩,⟨⟨Z561,Z5219,Z561,Z561⟩,⟨(R u100 Z1753 100),Z5769,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u62 Z2780 62),(R Z7080 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩,⟨⟨(R u82 Z891 82),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z2083,Z5984,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7728 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4949,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,(R (R Z5514 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2318 u61 61),(R Z6448 u55 55),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3454⟩,⟨⟨(R u65 Z422 65),Z5085,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1500,(R (R Z5641 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2581,Z6807,Z2581,Z2581⟩,Z3753⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5258,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1853 100),Z5796,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7261,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4215⟩,⟨⟨(R u82 Z913 82),Z5387,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z2160,Z6052,Z2160,Z2160⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7817 u55 55) u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4984 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z1289 28),(R Z5563 u109 109),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u126 Z2390 126),(R Z6528 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3534⟩,⟨⟨Z484,(R (R Z5122 u32 32) u96 96),Z484,Z484⟩,⟨(R (R Z1574 u23 23) u32 32),Z5722,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2656,Z6888,Z2656,Z2656⟩,Z3787⟩,⟨⟨Z689,(R Z5281 u117 117),Z689,Z689⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z5826 u109 109),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2941 57),Z7435,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4439 u32 32) u96 96) u109 109)⟩,⟨⟨Z958,(R Z5412 u117 117),Z958,Z958⟩,⟨Z2207,Z6136,Z2207,Z2207⟩,(R u126 Z3208 126),(R (R (R Z4836 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z268,Z5015,Z268,Z268⟩,⟨Z1387,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1387,Z1387⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z6636 u104 104),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3610⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5169 u109 109),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1704 65),Z5744,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,Z6942,Z2677,Z2677⟩,Z3830⟩,⟨⟨Z765,Z5310,Z765,Z765⟩,⟨(R Z1974 u104 104),(R Z5857 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7601,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4758 u76 76)⟩,⟨⟨(R u82 Z1008 82),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,Z3322,(R Z4874 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4913 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1121 82),Z5494,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u100 Z2276 100),Z6340,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3386⟩,⟨⟨(R u7 Z339 7),Z5049,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1458,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1458,Z1458⟩,⟨(R u57 Z2509 57),Z6731,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨(R u28 Z566 28),(R Z5227 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨(R u62 Z2787 62),(R Z7168 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3879⟩,⟨⟨(R u82 Z899 82),Z5366,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u121 Z2112 121),(R Z6012 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z7775 u55 55),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4795 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4959,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1204 u23 23) u32 32),(R (R Z5518 u32 32) u96 96),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨(R u62 Z2351 62),Z6468,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3471⟩,⟨⟨Z440,Z5096,Z440,Z440⟩,⟨(R u62 Z1518 62),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2586 u18 18),Z6835,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3759⟩,⟨⟨Z654,Z5263,Z654,Z654⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5804,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R Z2900 u55 55) u64 64),Z7266,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,Z4243⟩,⟨⟨Z917,(R Z5394 u109 109),Z917,Z917⟩,⟨Z2171,Z6076,Z2171,Z2171⟩,⟨(R u62 Z3193 62),(R (R Z7844 u104 104) u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R (R Z4818 u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4988 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z1331 82),(R Z5573 u117 117),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2401,(R Z6584 u104 104),Z2401,Z2401⟩,Z3566⟩,⟨⟨(R Z488 u76 76),Z5138,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5728 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z6893,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3799⟩,⟨⟨Z703,(R Z5289 u109 109),Z703,Z703⟩,⟨Z1925,(R (R Z5832 u109 109) u117 117),Z1925,Z1925⟩,⟨(R (R u57 Z2948 57) u61 61),Z7457,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4521 u109 109)⟩,⟨⟨(R u28 Z975 28),Z5420,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2219,Z6172,Z2219,Z2219⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z4861 u76 76)⟩⟩,⟨⟨⟨Z292,Z5019,Z292,Z292⟩,⟨(R (R Z1391 u89 89) u92 92),(R (R (R Z5609 u32 32) u96 96) u109 109),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2461,Z6660,Z2461,Z2461⟩,Z3632⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5180,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1734 u36 36),Z5750,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2689 u36 36),Z7003,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3839⟩,⟨⟨(R Z783 u32 32),(R (R Z5327 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1984 7),Z5866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7632 u55 55) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4766 u76 76)⟩,⟨⟨(R Z1044 u23 23),(R Z5456 u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2242,Z6264,Z2242,Z2242⟩,Z3333,(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4924 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5500,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2291 u76 76),Z6408,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3422⟩,⟨⟨(R u7 Z343 7),Z5058,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1470 u61 61),(R (R Z5632 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 Z2525 57),Z6749,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3719⟩,⟨⟨Z621,(R (R Z5238 u32 32) u96 96),Z621,Z621⟩,⟨(R Z1788 u36 36),(R Z5779 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2809 126),Z7193,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3883⟩,⟨⟨(R u82 Z904 82),Z5375,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u121 Z2125 121),(R Z6028 u55 55),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u28 Z3080 28),(R Z7786 u55 55),(R u28 Z3080 28),(R u28 Z3080 28)⟩,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4971 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1212 87),(R Z5543 u109 109),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u62 Z2360 62),Z6484,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3501⟩,⟨⟨Z456,(R Z5107 u109 109),Z456,Z456⟩,⟨(R u126 Z1533 126),(R Z5709 u109 109),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2613,Z6857,Z2613,Z2613⟩,Z3764⟩,⟨⟨Z663,Z5270,Z663,Z663⟩,⟨Z1871,(R Z5811 u117 117),Z1871,Z1871⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7291 u55 55),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4313⟩,⟨⟨(R Z940 u23 23),Z5400,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2185,(R Z6100 u55 55),Z2185,Z2185⟩,⟨(R u126 Z3198 126),(R Z7850 u55 55),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4828 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z5004 u109 109),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u28 Z1344 28),(R Z5581 u117 117),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u63 Z2409 63),(R Z6596 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3589⟩,⟨⟨(R Z492 u76 76),Z5148,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5734 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),Z6897,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3806⟩,⟨⟨(R u7 Z713 7),Z5296,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u28 Z979 28),Z5428,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2224,Z6192,Z2224,Z2224⟩,(R u126 Z3301 126),(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5032 u109 109) u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1398 28),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2475 u64 64),(R Z6672 u55 55),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3645⟩,⟨⟨Z551,(R Z5188 u117 117),Z551,Z551⟩,⟨(R u100 Z1741 100),Z5758,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z7032 u116 116),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,Z3860⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5336 u117 117),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u7 Z1995 7),Z5942,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7658 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4771 u32 32) u76 76) u96 96)⟩,⟨⟨Z1076,(R Z5465 u109 109),Z1076,Z1076⟩,⟨Z2248,Z6280,Z2248,Z2248⟩,Z3351,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4939 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5510 u32 32) u96 96),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2308,(R Z6432 u104 104),Z2308,Z2308⟩,Z3428⟩,⟨⟨(R u1 Z392 1),(R Z5069 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1496 u89 89),(R (R Z5636 u32 32) u96 96),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u121 Z2547 121),Z6775,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨Z631,(R (R Z5242 u32 32) u96 96),Z631,Z631⟩,⟨Z1805,Z5786,Z1805,Z1805⟩,⟨(R u126 Z2816 126),Z7223,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z3997 u32 32) u76 76) u96 96)⟩,⟨⟨(R u82 Z908 82),Z5380,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z2145,Z6036,Z2145,Z2145⟩,⟨(R Z3118 u116 116),(R Z7792 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4980 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),Z5549,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2367 62),Z6512,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨Z472,(R (R Z5118 u32 32) u96 96),Z472,Z472⟩,⟨(R u126 Z1545 126),(R Z5713 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2635 u55 55),(R (R Z6883 u55 55) u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3780⟩,⟨⟨Z679,Z5274,Z679,Z679⟩,⟨Z1893,(R (R Z5819 u109 109) u117 117),Z1893,Z1893⟩,⟨(R u57 Z2933 57),(R Z7369 u55 55),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z947,Z5406,Z947,Z947⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,(R u126 Z3202 126),(R (R (R Z4832 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1352,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1352,Z1352⟩,⟨Z2423,(R Z6612 u104 104),Z2423,Z2423⟩,Z3596⟩,⟨⟨Z515,Z5158,Z515,Z515⟩,⟨(R u65 Z1698 65),(R Z5739 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z6909,Z2670,Z2670⟩,Z3826⟩,⟨⟨(R u7 Z722 7),(R Z5303 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1960,(R Z5848 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2961 121),(R (R Z7488 u55 55) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4748 u76 76)⟩,⟨⟨Z989,(R (R (R Z5435 u32 32) u96 96) u109 109),Z989,Z989⟩,⟨Z2232,Z6220,Z2232,Z2232⟩,Z3317,(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5037,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1408 28),(R (R Z5618 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2487,(R Z6700 u55 55),Z2487,Z2487⟩,Z3677⟩,⟨⟨(R u28 Z556 28),Z5203,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1749 100),(R Z5763 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2745 u55 55) u61 61),Z7050,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,Z3866⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z2053 u36 36),Z5964,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7701,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z1084,Z5471,Z1084,Z1084⟩,⟨Z2255,Z6300,Z2255,Z2255⟩,Z3357,(R (R Z4894 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4908 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1109 82),(R Z5490 u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2271,Z6328,Z2271,Z2271⟩,Z3382⟩,⟨⟨(R u7 Z336 7),(R Z5043 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,(R (R Z5623 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2505 u104 104),Z6725,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3708⟩,⟨⟨(R u28 Z562 28),(R (R Z5222 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1754 100),(R Z5770 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 Z2781 62),(R Z7081 u55 55),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩,⟨⟨(R u82 Z892 82),(R (R Z5349 u32 32) u96 96),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u57 Z2086 57),Z5988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z7729 u55 55),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4790 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4953 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,(R (R Z5515 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2319 u61 61),Z6452,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3456⟩,⟨⟨(R u65 Z424 65),Z5088,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1507 62),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2582 u18 18),Z6814,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3755⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5260 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1859 100),Z5797,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2878,Z7262,Z2878,Z2878⟩,Z4219⟩,⟨⟨(R u82 Z914 82),(R Z5390 u109 109),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z2161,Z6056,Z2161,Z2161⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7832 u55 55) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4813 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4985 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1291 28),(R Z5564 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2391 126),(R Z6532 u55 55),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩,⟨⟨Z485,(R (R (R Z5123 u32 32) u96 96) u117 117),Z485,Z485⟩,⟨(R u87 Z1590 87),Z5723,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2657,Z6889,Z2657,Z2657⟩,Z3789⟩,⟨⟨Z692,Z5283,Z692,Z692⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R Z7442 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R u87 Z961 87),(R Z5413 u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2210,Z6148,Z2210,Z2210⟩,(R u126 Z3209 126),(R Z4856 u76 76)⟩⟩,⟨⟨⟨Z269,Z5016,Z269,Z269⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5605 u32 32) u96 96),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2454,Z6644,Z2454,Z2454⟩,Z3611⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5170 u109 109),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨Z2679,Z6976,Z2679,Z2679⟩,Z3833⟩,⟨⟨Z771,(R (R Z5314 u32 32) u96 96),Z771,Z771⟩,⟨Z1975,(R Z5858 u117 117),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7602,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4759 u76 76)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R (R Z5440 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2239,Z6248,Z2239,Z2239⟩,Z3323,(R (R Z4876 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4914,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1126,(R Z5495 u117 117),Z1126,Z1126⟩,⟨(R u100 Z2279 100),(R Z6344 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3388⟩,⟨⟨(R u7 Z340 7),(R Z5051 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1459,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1459,Z1459⟩,⟨(R u57 Z2512 57),Z6733,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩,⟨⟨Z599,(R Z5231 u117 117),Z599,Z599⟩,⟨Z1763,(R Z5775 u117 117),Z1763,Z1763⟩,⟨(R u62 Z2789 62),(R Z7169 u55 55),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3880⟩,⟨⟨(R u82 Z901 82),Z5371,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u121 Z2117 121),Z6016,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z7778,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4963,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1205 u23 23),(R (R Z5519 u32 32) u96 96),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u62 Z2354 62),Z6472,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩,⟨⟨Z450,Z5097,Z450,Z450⟩,⟨(R u62 Z1519 62),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u82 Z2596 82),(R Z6837 u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3760⟩,⟨⟨Z655,(R Z5264 u117 117),Z655,Z655⟩,⟨(R (R u100 Z1868 100) u116 116),Z5805,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2902 u55 55) u64 64),(R Z7267 u104 104),(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩,Z4247⟩,⟨⟨Z921,(R Z5395 u109 109),Z921,Z921⟩,⟨Z2175,Z6080,Z2175,Z2175⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7845 u55 55) u104 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4819 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4989 u32 32) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1337 u89 89) u92 92),Z5574,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2402,Z6588,Z2402,Z2402⟩,Z3568⟩,⟨⟨(R Z489 u76 76),Z5141,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5730 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),Z6894,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3801⟩,⟨⟨Z704,(R Z5290 u109 109),Z704,Z704⟩,⟨Z1926,(R (R Z5833 u109 109) u117 117),Z1926,Z1926⟩,⟨(R u121 Z2949 121),Z7458,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4539 u117 117)⟩,⟨⟨Z976,(R Z5423 u109 109),Z976,Z976⟩,⟨Z2220,Z6176,Z2220,Z2220⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4862 u76 76)⟩⟩,⟨⟨⟨Z293,Z5027,Z293,Z293⟩,⟨(R Z1393 u89 89),(R (R Z5610 u32 32) u96 96),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2463,Z6661,Z2463,Z2463⟩,Z3633⟩,⟨⟨Z547,Z5181,Z547,Z547⟩,⟨(R Z1735 u36 36),(R Z5753 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2690 u36 36),Z7005,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3854⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),Z5330,(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u7 Z1986 7),(R Z5869 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7642 u55 55),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4768 u76 76)⟩,⟨⟨(R Z1046 u23 23),Z5457,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2243,Z6268,Z2243,Z2243⟩,Z3335,(R Z4884 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4927,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5501,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2299,Z6416,Z2299,Z2299⟩,Z3424⟩,⟨⟨(R u7 Z344 7),(R (R Z5060 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1472 u61 61),(R (R Z5633 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2535 121),Z6755,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3722⟩,⟨⟨Z623,(R (R (R Z5239 u32 32) u96 96) u109 109),Z623,Z623⟩,⟨(R u100 Z1793 100),Z5781,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2812 126),Z7198,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3884⟩,⟨⟨(R u82 Z905 82),Z5376,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z2131 u109 109),Z6029,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u28 Z3091 28),(R Z7787 u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4973,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u87 Z1215 87),Z5544,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u62 Z2362 62),(R Z6492 u55 55),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3503⟩,⟨⟨Z459,Z5113,Z459,Z459⟩,⟨(R u126 Z1535 126),Z5710,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2621,(R Z6858 u104 104),Z2621,Z2621⟩,Z3775⟩,⟨⟨Z675,Z5271,Z675,Z675⟩,⟨Z1879,(R Z5812 u117 117),Z1879,Z1879⟩,⟨(R Z2928 u104 104),(R (R Z7292 u55 55) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R Z942 u23 23),Z5401,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2186,Z6104,Z2186,Z2186⟩,⟨(R u126 Z3199 126),(R (R Z7851 u55 55) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4829 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5005,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1346 28),Z5584,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2411 63),(R Z6597 u55 55),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3591⟩,⟨⟨Z493,Z5150,Z493,Z493⟩,⟨(R u65 Z1692 65),Z5735,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,Z3808⟩,⟨⟨(R u7 Z716 7),(R Z5299 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1948,(R Z5843 u117 117),Z1948,Z1948⟩,⟨(R u121 Z2956 121),Z7483,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4738 u32 32) u76 76) u96 96)⟩,⟨⟨Z980,(R (R Z5432 u32 32) u96 96),Z980,Z980⟩,⟨Z2225,Z6200,Z2225,Z2225⟩,(R u126 Z3302 126),(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5033 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1402 28),(R (R Z5614 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2477 u64 64),(R Z6680 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3649⟩,⟨⟨(R u28 Z552 28),Z5190,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1743,Z5759,Z1743,Z1743⟩,⟨(R (R Z2741 u55 55) u61 61),Z7038,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,Z3861⟩,⟨⟨Z811,(R (R Z5341 u32 32) u96 96),Z811,Z811⟩,⟨Z2038,(R Z5950 u55 55),Z2038,Z2038⟩,⟨(R u57 Z3021 57),(R Z7659 u55 55),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4774 u76 76)⟩,⟨⟨Z1078,Z5466,Z1078,Z1078⟩,⟨Z2249,Z6284,Z2249,Z2249⟩,Z3352,(R (R Z4890 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4942,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5511 u32 32) u96 96),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2310,Z6436,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u1 Z398 1),Z5070,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1497,(R (R Z5638 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u121 Z2548 121),Z6784,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5243 u32 32) u96 96) u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5790 u109 109),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2818 126),Z7224,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z3999 u32 32) u76 76) u96 96)⟩,⟨⟨(R u82 Z910 82),(R Z5382 u109 109),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7793 u55 55),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4981 u32 32) u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u57 Z1242 57),Z5557,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2368 62),(R Z6516 u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3522⟩,⟨⟨Z473,(R (R (R Z5119 u32 32) u96 96) u109 109),Z473,Z473⟩,⟨(R u126 Z1546 126),Z5714,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2651,Z6884,Z2651,Z2651⟩,Z3782⟩,⟨⟨Z680,Z5275,Z680,Z680⟩,⟨Z1895,(R Z5821 u109 109),Z1895,Z1895⟩,⟨(R u57 Z2936 57),Z7392,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u87 Z948 87),(R Z5408 u117 117),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2190,Z6120,Z2190,Z2190⟩,(R u126 Z3203 126),(R (R (R Z4833 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z247,Z5010,Z247,Z247⟩,⟨Z1358,(R (R Z5601 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6620,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3599⟩,⟨⟨Z517,(R Z5161 u117 117),Z517,Z517⟩,⟨(R u65 Z1700 65),Z5740,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z6911,Z2671,Z2671⟩,Z3827⟩,⟨⟨(R u7 Z723 7),Z5305,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1971 u104 104),Z5850,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 (R Z2964 u89 89) 121),Z7584,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u28 Z990 28),(R (R Z5436 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2233,Z6224,Z2233,Z2233⟩,Z3318,(R Z4871 u76 76)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z5038 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u28 Z1409 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2499,(R Z6708 u55 55),Z2499,Z2499⟩,Z3689⟩,⟨⟨Z557,(R (R Z5209 u32 32) u96 96),Z557,Z557⟩,⟨(R u100 Z1750 100),(R (R Z5764 u109 109) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2772,Z7064,Z2772,Z2772⟩,Z3868⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5345 u32 32) u96 96),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2054,Z5968,Z2054,Z2054⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7704 u55 55),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4781 u76 76)⟩,⟨⟨(R Z1098 u18 18),Z5476,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2258,Z6304,Z2258,Z2258⟩,Z3359,(R Z4896 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29560 ok29560)
