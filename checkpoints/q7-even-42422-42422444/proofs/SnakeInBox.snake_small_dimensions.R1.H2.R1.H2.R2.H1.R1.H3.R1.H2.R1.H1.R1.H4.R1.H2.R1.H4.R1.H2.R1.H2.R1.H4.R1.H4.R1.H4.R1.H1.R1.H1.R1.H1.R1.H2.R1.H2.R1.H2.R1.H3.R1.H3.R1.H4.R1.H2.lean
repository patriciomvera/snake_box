import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s29359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009263874179083) (lf 57349) (lf 57349)) (node (lf 128655344107691) (lf 9150503889449974857772) (lf 128655344107691) (lf 128655344107691)) (node (lf 5704933443) (lf 7674476113383164837896) (lf 5704933443) (lf 5704933443)) (lf 3211529)) (node (node (lf 95118293049477) (lf 1008908577555300376) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388647) (lf 8265006138411358617658) (lf 12282388647) (lf 12282388647)) (node (lf 15101305051) (lf 7231790286609372577804) (lf 15101305051) (lf 15101305051)) (lf 3473717)) (node (node (lf 1261025489527685140) (lf 7822257242551085383708) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235375299) (lf 8486457146985404858440) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 7453223277486374420500) (lf 131407143526567) (lf 131407143526567)) (lf 3359083)) (node (node (lf 123158188531868) (lf 954868679756480552) (lf 123158188531868) (lf 123158188531868)) (node (lf 936859236700815496) (lf 1103472078054785036) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974947) (lf 936849888300892192) (lf 974947) (lf 974947)) (lf 125351036780555))) (node (node (node (lf 1335443) (lf 1117019159478976519) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 9150638997438796218412) (lf 103915728511141) (lf 103915728511141)) (node (lf 186922681647124) (lf 6272586614173472079880) (lf 186922681647124) (lf 186922681647124)) (lf 3326223)) (node (node (lf 1712265) (lf 1117002666804314136) (lf 1712265) (lf 1712265)) (node (lf 11585104749883086422042) (lf 9150539925943575281722) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312102422429726) (lf 7674539165976971395084) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3522881)) (node (node (lf 981886983818403986) (lf 8486403079600620503068) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289283) (lf 9150639012831959007304) (lf 117111747289283) (lf 117111747289283)) (node (lf 6912811049) (lf 828750302432985110) (lf 6912811049) (lf 6912811049)) (lf 3408249)) (node (node (lf 55528357437477) (lf 1026932871938015272) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 765696607303057434) (lf 44535388921925) (lf 44535388921925)) (node (lf 134155586912434) (lf 7453367401470543560740) (lf 134155586912434) (lf 134155586912434)) (lf 900819985864507399))) (node (node (node (lf 11074117765) (lf 94560953106456) (lf 11074117765) (lf 11074117765)) (node (lf 26941189365801) (lf 8486403093894271664182) (lf 26941189365801) (lf 26941189365801)) (node (lf 14161600663) (lf 7305649318299359805448) (lf 14161600663) (lf 14161600663)) (lf 3391773)) (node (node (lf 14161207443) (lf 1026943867054456856) (lf 14161207443) (lf 14161207443)) (node (lf 1581243) (lf 8486403099391829803072) (lf 1581243) (lf 1581243)) (node (lf 1859683) (lf 7453277316283856453644) (lf 1859683) (lf 1859683)) (lf 3490125)) (node (node (lf 103914386186389) (lf 9150593952646429409308) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670172895966150788) (lf 8412724220483030745172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992207350703931434) (lf 7674728322658879438870) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 2684551179)) (node (node (lf 88859811084653856798556166) (lf 1035953265466703912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1103503965503078436) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105565) (lf 7453376409769309945894) (lf 2105565) (lf 2105565)) (lf 1035930175722176523))) (node (node (node (lf 9740205152083657170950) (lf 954857684640038936) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12282388627) (lf 8412697182392592056374) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002698) (lf 7674728314962298044424) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195179)) (node (node (lf 954848892909928580) (lf 1035913683047612444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248559265) (lf 8412724209487914467392) (lf 17248559265) (lf 17248559265)) (node (lf 1876069) (lf 7305604288900155785236) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 6375596055) (lf 981884780365135912) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 9150639022727563657306) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 7453277323980437848090) (lf 15906726061) (lf 15906726061)) (lf 837755296490422283)) (node (node (lf 2751766537) (lf 8265006130714777223212) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 134703731900490) (lf 7449862223) (lf 7449862223)) (node (lf 2105537) (lf 7674755358550294872112) (lf 2105537) (lf 2105537)) (lf 1117002666804314119)))) (node (node (node (node (lf 548869) (lf 1053962166686400523) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 8634031084182186917932) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 6493920521460625080328) (lf 1745107) (lf 1745107)) (lf 3326217)) (node (node (lf 918828892453707908) (lf 900825483422728216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 136902151184567) (lf 7822320309438543102010) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 8191020978444014092300) (lf 15101305045) (lf 15101305045)) (lf 3408183)) (node (node (lf 50031738724379) (lf 7379562406379015110684) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412128323) (lf 8412697192288196706376) (lf 46734412128323) (lf 46734412128323)) (node (lf 130857387704486) (lf 6494019607249497178132) (lf 130857387704486) (lf 130857387704486)) (lf 3539307)) (node (node (lf 11208532131) (lf 1035933474257109032) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 7453376406470775062560) (lf 1007699) (lf 1007699)) (lf 837764092583575563))) (node (node (node (lf 1089541) (lf 774704900767711256) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 9150422830154240180278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117112149942421) (lf 6051252706886319079432) (lf 117112149942421) (lf 117112149942421)) (lf 3162391)) (node (node (lf 936845490254872712) (lf 1117004865827602456) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12550824091) (lf 8634058113476532584506) (lf 12550824091) (lf 12550824091)) (node (lf 1827035) (lf 828750301761896460) (lf 1827035) (lf 1827035)) (lf 3211591)) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 8265123241897275113548) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121000009) (lf 7674566193072293806102) (lf 8121000009) (lf 8121000009)) (lf 3539321)) (node (node (lf 6778298373) (lf 1026937269984591912) (lf 6778298373) (lf 6778298373)) (node (lf 1495239061920104516) (lf 134702523744288) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147495) (lf 8781559996377811468324) (lf 8121147495) (lf 8121147495)) (lf 954863182198259723))) (node (node (node (lf 13221798021) (lf 109955994943512) (lf 13221798021) (lf 13221798021)) (node (lf 3288703017) (lf 8043699250522946633782) (lf 3288703017) (lf 3288703017)) (node (lf 1745097) (lf 7453232278088559411208) (lf 1745097) (lf 1745097)) (lf 3522845)) (node (node (lf 1220629) (lf 1117018059967332376) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 936849886958714892) (lf 6913024067) (lf 6913024067)) (lf 3244369)) (node (node (lf 121506572181645) (lf 9150638988642703196188) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027628456416746422278) (lf 8486529211176512684116) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307900137643) (lf 6051252716781923729434) (lf 130307900137643) (lf 130307900137643)) (lf 105557411430411)) (node (node (lf 15436406946) (lf 1117019159478976552) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132620) (lf 1103478677137915946) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007229) (lf 891813892698193962) (lf 2007229) (lf 2007229)) (lf 918839882200645643))) (node (node (node (lf 352267) (lf 1053936877918584856) (lf 352267) (lf 352267)) (node (lf 20669939748) (lf 8412724203990356328502) (lf 20669939748) (lf 20669939748)) (node (lf 122610379350219) (lf 7674755336560062316552) (lf 122610379350219) (lf 122610379350219)) (lf 3375405)) (node (node (lf 116558702747780) (lf 8264916049926136627228) (lf 116558702747780) (lf 116558702747780)) (node (lf 1597507) (lf 9150611986836148224064) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 6125039689778361270292) (lf 130307497435301) (lf 130307497435301)) (lf 3211615)) (node (node (lf 53328528777241) (lf 1053942375476805672) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416069) (lf 9150639026026098540640) (lf 5436416069) (lf 5436416069)) (node (lf 1067481769849749676) (lf 7674755346455666966554) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 981870486713761803)) (node (node (lf 58827831877675) (lf 9150449846254446313516) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 1103496271203270726) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162371) (lf 936856486981271620) (lf 3162371) (lf 3162371)) (lf 1026932871938015243)))) (node (node (node (node (lf 548875) (lf 1035951066443415563) (lf 548875) (lf 548875)) (node (lf 1351106279510458404) (lf 8634058105779951190060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1794259) (lf 7674512142180183867400) (lf 1794259) (lf 1794259)) (lf 3260685)) (node (node (lf 647215) (lf 1116998268757737496) (lf 647215) (lf 647215)) (node (lf 16644513974) (lf 8486403096093294919738) (lf 16644513974) (lf 16644513974)) (node (lf 14832803997) (lf 7453160222693544607756) (lf 14832803997) (lf 14832803997)) (lf 3473723)) (node (node (lf 85232590957989897410068490) (lf 8412580074508629049372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 42336097181701) (lf 8412724213885960978504) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 909828289731313684) (lf 843877) (lf 843877)) (lf 3457393)) (node (node (lf 11476983971) (lf 981894675969933352) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 1103496267310956556) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 8781559994178788212768) (lf 679987) (lf 679987)) (lf 981879282806915083))) (node (node (node (lf 4630585349) (lf 900805692213133336) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 8412580088802280210486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 7231844327605877866504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408153)) (node (node (lf 1812127763) (lf 1035944469373550616) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 9150611983537613340730) (lf 12953559227) (lf 12953559227)) (node (lf 193520556818464) (lf 7674566187574735667212) (lf 193520556818464) (lf 193520556818464)) (lf 3342663)) (node (node (lf 1279039888305635348) (lf 8486457122796149047324) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377247941) (lf 9150593979034708475980) (lf 125908377247941) (lf 125908377247941)) (node (lf 991273) (lf 828753600967917590) (lf 991273) (lf 991273)) (lf 3391869)) (node (node (lf 94569074278532) (lf 1008926169741606952) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920055308) (lf 1103475378200330276) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 25233924214) (lf 7453277330577507614758) (lf 25233924214) (lf 25233924214)) (lf 1035927976698888203))) (node (node (node (lf 319495) (lf 123151745089560) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 9150503894947532996662) (lf 12953460909) (lf 12953460909)) (node (lf 2040009) (lf 7453277314084833198088) (lf 2040009) (lf 2040009)) (lf 3326241)) (node (node (lf 46731190542357) (lf 819740897712603164) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926222913568) (lf 8265096213702441074752) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 8191264172823892541452) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 8117414157133615939724) (lf 954857684640038952) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490512067) (lf 9150639019429028773972) (lf 13490512067) (lf 13490512067)) (node (lf 129207851638955) (lf 7453205266386399789082) (lf 129207851638955) (lf 129207851638955)) (lf 119852807421963)) (node (node (lf 26940786663461) (lf 8633895976193365557292) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1103490772168654896) (lf 5436465223) (lf 5436465223)) (node (lf 1153055660864929980) (lf 7453376411968333201450) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 1026926274868150283))) (node (node (node (lf 9887652997285959254020) (lf 918834384642424856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1499191) (lf 8634103147273783115830) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 5534689831825006821388) (lf 122610245066907) (lf 122610245066907)) (lf 3506477)) (node (node (lf 10256632915856673923078) (lf 7084369465202851627036) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5570617411) (lf 8265060189303468556360) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 7231844334202947633172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342687)) (node (node (lf 10625756950164884652056) (lf 954865381221548072) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 114912455614661) (lf 16443179131) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943847) (lf 6494001599448057430048) (lf 16040943847) (lf 16040943847)) (lf 1116978477548142603)) (node (node (lf 90068884532267570048622602) (lf 8265042159511796252716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502292552) (lf 5460866824533992112136) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 3260675) (lf 1071965575314260038) (lf 3260675) (lf 3260675)) (lf 981901273039798283)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953265466703883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (lf 3211535)) (node (node (lf 1450125) (lf 1008916274136809496) (lf 1450125) (lf 1450125)) (node (lf 32439015923739) (lf 8043735281518988918842) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 6272586616372495335436) (lf 53332690034767) (lf 53332690034767)) (lf 3408193)) (node (node (lf 120409073868947) (lf 7822320292945868685340) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 8486529204579442917448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843849) (lf 7674728321559367811092) (lf 843849) (lf 843849)) (lf 3391859)) (node (node (lf 15235113123) (lf 1053952271081603112) (lf 15235113123) (lf 15235113123)) (node (lf 128657491853515) (lf 792714906532446228) (lf 128657491853515) (lf 128657491853515)) (node (lf 2007219) (lf 7453250307880231714852) (lf 2007219) (lf 2007219)) (lf 1053936877918584843))) (node (node (node (lf 10000343173) (lf 1026906483658555416) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 7822320307239519846454) (lf 3154468903) (lf 3154468903)) (node (lf 1827015) (lf 6125057697579801018376) (lf 1827015) (lf 1827015)) (lf 3195163)) (node (node (lf 12013707411) (lf 1026940568519524376) (lf 12013707411) (lf 12013707411)) (node (lf 12953559197) (lf 7822320312737077985344) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 828753600296828940) (lf 15101305041) (lf 15101305041)) (lf 3375437)) (node (node (lf 88521223397525) (lf 8412697168098940895260) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172896167502018) (lf 8265123246295321624660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 882806692101259286) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 125355869642884) (lf 1117012562409111592) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 101166076616740) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007707) (lf 936849888703545382) (lf 1007707) (lf 1007707)) (lf 918836583665713163))) (node (node (node (lf 9740061028098481635332) (lf 136347495235608) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 483379) (lf 8486457137089800208438) (lf 483379) (lf 483379)) (node (lf 136354475966664) (lf 936849886690279432) (lf 136354475966664) (lf 136354475966664)) (lf 3260711)) (node (node (lf 83418980732527781374738436) (lf 954848888546983964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526449) (lf 8265123235300205346880) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 7453160227091591118868) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 2214846487) (lf 1035922479140667432) (lf 2214846487) (lf 2214846487)) (node (lf 126457260597442) (lf 8486529214475047567450) (lf 126457260597442) (lf 126457260597442)) (node (lf 1062978719843958954) (lf 7453232287984164061210) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 136347495104523)) (node (node (lf 3288670247) (lf 7379562415175108132908) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 1103512762401538096) (lf 6375989323) (lf 6375989323)) (node (lf 1958111) (lf 909828291610361904) (lf 1958111) (lf 1958111)) (lf 954873077803057163))) (node (node (node (lf 11610988677) (lf 1116992771199516696) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957911) (lf 9150639002936354357302) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867162) (lf 6124985642184786214924) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244337)) (node (node (lf 18143619768341) (lf 8412535038512355262492) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 6912794663) (lf 8781370836397368541204) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 12953329821) (lf 1035930175722176552) (lf 12953329821) (lf 12953329821)) (node (lf 13490512009) (lf 1103496267042521096) (lf 13490512009) (lf 13490512009)) (node (lf 7449747505) (lf 7453277327278972731424) (lf 7449747505) (lf 7449747505)) (lf 105557411561483)) (node (node (lf 129205167038635) (lf 9150485875051465343020) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206729) (lf 6493884492663606050824) (lf 15101206729) (lf 15101206729)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251)) (lf 1026937269984591883))))) (node (node (node (node (node (lf 90117) (lf 1008926169741606923) (lf 90117) (lf 90117)) (node (lf 128655344099490) (lf 8043735273822407524396) (lf 128655344099490) (lf 128655344099490)) (node (lf 5704933395) (lf 5682263782215928414216) (lf 5704933395) (lf 5704933395)) (lf 3227913)) (node (node (lf 112710479093893) (lf 1026922976333217816) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388631) (lf 8412580091001303466042) (lf 12282388631) (lf 12282388631)) (node (lf 14832853205) (lf 7305577262904345001996) (lf 14832853205) (lf 14832853205)) (lf 3506485)) (node (node (lf 1261025489527685128) (lf 8043618171436002656284) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8338874188302428700867) (lf 8634031099575349706824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 6494001592850987663380) (lf 127008828350631) (lf 127008828350631)) (lf 3441003)) (node (node (lf 1335331) (lf 981890277923356712) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 999900283084193824) (lf 974931) (lf 974931)) (lf 126450682626059))) (node (node (node (lf 1597587) (lf 1117019159478976523) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 7379535399074901999670) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531270608053633044) (lf 7305604282303086018568) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195157)) (node (node (lf 1450145) (lf 954875276826345496) (lf 1450145) (lf 1450145)) (node (lf 12685107371) (lf 8265123232001670463546) (lf 12685107371) (lf 12685107371)) (node (lf 15101321435) (lf 8781343810401557757964) (lf 15101321435) (lf 15101321435)) (lf 3547567)) (node (node (lf 119859250946194) (lf 8633977032190565351452) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907840311491) (lf 8265096220299510841420) (lf 125907840311491) (lf 125907840311491)) (node (lf 991333) (lf 7231844335302459260950) (lf 991333) (lf 991333)) (lf 3424633)) (node (node (lf 6778331173) (lf 1117004865827602472) (lf 6778331173) (lf 6778331173)) (node (lf 44535388921869) (lf 909811795379175450) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 7453376408669798318116) (lf 2040053) (lf 2040053)) (lf 900819985864507403))) (node (node (node (lf 13221601413) (lf 100059182333976) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 8633977046484216512566) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907031) (lf 7453223270889304653832) (lf 14966907031) (lf 14966907031)) (lf 3440925)) (node (node (lf 12013756563) (lf 1117015860944044056) (lf 12013756563) (lf 12013756563)) (node (lf 1581239) (lf 8633977051981774651456) (lf 1581239) (lf 1581239)) (node (lf 6913040483) (lf 882806691430170636) (lf 6913040483) (lf 6913040483)) (lf 3539277)) (node (node (lf 103914386186381) (lf 8486529180390187106332) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670172896167501956) (lf 8486511196778003169364) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176132714901618730) (lf 7453376400973216923670) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 94560952975371)) (node (node (lf 88859811120685952352403462) (lf 1053967664244621352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 134702523793446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105533) (lf 7674755353052736733222) (lf 2105533) (lf 2105533)) (lf 1053944574500093963))) (node (node (node (lf 13422895236) (lf 981879282806915096) (lf 13422895236) (lf 13422895236)) (node (lf 12550824099) (lf 8486484158687564480566) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 7453376393276635529224) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244331)) (node (node (lf 116558702747794) (lf 1116978477548240924) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115557171377) (lf 8634085138372831739968) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778560549) (lf 7453178241490100633620) (lf 6778560549) (lf 6778560549)) (lf 3490139)) (node (node (lf 1318945) (lf 1008906378532012072) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 8634103170363527299168) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 909828290133966874) (lf 15906676941) (lf 15906676941)) (lf 864776894657298443)) (node (node (lf 3288670217) (lf 8412580083304722071596) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 111063023444042) (lf 1712209) (lf 1712209)) (node (lf 17249018081) (lf 8191264192615101841456) (lf 17249018081) (lf 17249018081)) (lf 1117002666804314123)))) (node (node (node (node (lf 286727) (lf 1117012562409111559) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 9150539918246993887276) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 828743704423596040) (lf 14698586323) (lf 14698586323)) (lf 3178765)) (node (node (lf 253963) (lf 954868679756480536) (lf 253963) (lf 253963)) (node (lf 12886417590) (lf 8043681238323460374586) (lf 12886417590) (lf 12886417590)) (node (lf 15101305037) (lf 8781316788803793485836) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 85231410240267290920763402) (lf 7822284264148849655836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505150531) (lf 8486484168583169130568) (lf 55530505150531) (lf 55530505150531)) (node (lf 127008761233574) (lf 7453250299084138692628) (lf 127008761233574) (lf 127008761233574)) (lf 3285391)) (node (node (lf 11476967587) (lf 1053947873035026472) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 101164466003980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007667) (lf 7674737335355692335136) (lf 1007667) (lf 1007667)) (lf 864785690750451723))) (node (node (node (lf 872488965) (lf 819740897712504856) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 7379562420672666271798) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832804037) (lf 6125039683181291503624) (lf 14832804037) (lf 14832804037)) (lf 3227927)) (node (node (lf 1204243) (lf 981901273039798296) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 9150566947541339553850) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 7231844329804901122060) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 15944730714125) (lf 8043735265026314502172) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 8412697194487219961932) (lf 125908377215173) (lf 125908377215173)) (node (lf 8120999977) (lf 7231862349700968775702) (lf 8120999977) (lf 8120999977)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 1035944469373550632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12248998395249496195084) (lf 101165808181280) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121147447) (lf 828755801064947750) (lf 8121147447) (lf 8121147447)) (lf 981884780365135883))) (node (node (node (lf 7231862348606289805445) (lf 112155286634520) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477613) (lf 8265060179407863906358) (lf 4362477613) (lf 4362477613)) (node (lf 2040021) (lf 7453250292487068925960) (lf 2040021) (lf 2040021)) (lf 3178785)) (node (node (lf 1946329107) (lf 1117019159478976536) (lf 1946329107) (lf 1946329107)) (node (lf 175926222913568) (lf 8412634137495366893632) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 7453367388276404027404) (lf 7181459523) (lf 7181459523)) (lf 3260753)) (node (node (lf 6936696433977169445004) (lf 864785690750451752) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 8634103163766457532500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 6272613645666841002010) (lf 131407411962059) (lf 131407411962059)) (lf 109955994812427)) (node (node (lf 126456052375714) (lf 1117021358502264872) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854107422429315212) (lf 909820591472197674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941725) (lf 909828291207708714) (lf 1941725) (lf 1941725)) (lf 954868679756480523))) (node (node (node (lf 614411) (lf 1116987273641295896) (lf 614411) (lf 614411)) (node (lf 20669939732) (lf 8486511180285328752694) (lf 20669939732) (lf 20669939732)) (node (lf 121510733439131) (lf 8191264170624869285896) (lf 121510733439131) (lf 121510733439131)) (lf 3391789)) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 9150620994035402981440) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260036) (lf 6272613642368306118676) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244383)) (node (node (lf 53330676293661) (lf 1116992771199516712) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 9150621013826612281444) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 6125057710773940551712) (lf 1957999) (lf 1957999)) (lf 1008892084880637963)) (node (node (lf 58827831894059) (lf 7527172396562072010796) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436448841) (lf 1103496271471706186) (lf 5436448841) (lf 5436448841)) (node (lf 3187075) (lf 1071964475802632260) (lf 3187075) (lf 3187075)) (lf 1035940071326973963)))) (node (node (node (node (lf 286739) (lf 1053965465221333003) (lf 286739) (lf 286739)) (node (lf 1351106279510458380) (lf 9150566939844758159404) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728707) (lf 6124994647185017716744) (lf 1728707) (lf 1728707)) (lf 3293453)) (node (node (lf 9961593105864873558022) (lf 918844280247222296) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 136352328261814) (lf 8633977048683239768122) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 7674521151578461880332) (lf 14832738461) (lf 14832738461)) (lf 3506491)) (node (node (lf 102814874558611) (lf 8486367050803601473564) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 8486511190180933402696) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040457) (lf 936849887495585812) (lf 6913040457) (lf 6913040457)) (lf 3482023)) (node (node (lf 12013854883) (lf 1008916274136809512) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 720657312494387220) (lf 129207314768067) (lf 129207314768067)) (node (lf 13651140118577370775602) (lf 6494001601647080685604) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1008900880973791243))) (node (node (node (lf 1409392645) (lf 954848888546885656) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 8633941017687197483062) (lf 3288719403) (lf 3288719403)) (node (lf 1827027) (lf 7305631303900850290696) (lf 1827027) (lf 1827027)) (lf 3490073)) (node (node (lf 5570256915) (lf 1053958868151468056) (lf 5570256915) (lf 5570256915)) (node (lf 12685107373) (lf 9150620990736868098106) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457250336) (lf 7231862344203410636812) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162443)) (node (node (lf 1279039888305635340) (lf 8634031075386093895708) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289221) (lf 9150611993433217990732) (lf 117111747289221) (lf 117111747289221)) (node (lf 598057) (lf 7453232285785140805654) (lf 598057) (lf 598057)) (lf 3416479)) (node (node (lf 125355869642914) (lf 1026940568519524392) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082885) (lf 1103478676735262756) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249018041) (lf 882806693175001126) (lf 17249018041) (lf 17249018041)) (lf 1053942375476805643))) (node (node (node (lf 581639) (lf 125351036780568) (lf 581639) (lf 581639)) (node (lf 12886352044) (lf 8043735279319965663286) (lf 12886352044) (lf 12886352044)) (node (lf 15101239497) (lf 882806691161735176) (lf 15101239497) (lf 15101239497)) (lf 3195173)) (node (node (lf 5704458261) (lf 837755296490520604) (lf 5704458261) (lf 5704458261)) (node (lf 175926222913568) (lf 8412670166292385923136) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 8781559983183671934988) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 8117414155484147122316) (lf 981879282806915112) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520195) (lf 8412724223781565628506) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458690250) (lf 7674566195271317061658) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 123151744958475)) (node (node (lf 22542605918217) (lf 9150404810258172526636) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1103492971191943216) (lf 6376005711) (lf 6376005711)) (node (lf 17248936159) (lf 7674755355251759988778) (lf 17248936159) (lf 17248936159)) (lf 1035933474257109003))) (node (node (node (lf 9887797112474035109892) (lf 981884780365135896) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1396180759362289702) (lf 9150611981338590085174) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610245001371) (lf 5682263784414951669772) (lf 122610245001371) (lf 122610245001371)) (lf 3522861)) (node (node (lf 10256632915856606773254) (lf 7379517370382741323804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 8412634141893413404744) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 7305631310497920057364) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408225)) (node (node (lf 10625756967207516225564) (lf 981886979388424232) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490512069) (lf 1103472077786349576) (lf 13490512069) (lf 13490512069)) (node (lf 16040935654) (lf 828753601639006240) (lf 16040935654) (lf 16040935654)) (lf 94560953106443)) (node (node (lf 90068884532267569981440010) (lf 8412616112101741101100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556937) (lf 5682227753418909384712) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293443) (lf 936859785516154954) (lf 3293443) (lf 3293443)) (lf 1008922871206674439)))) (node (node (node (node (lf 1204357) (lf 1053967664244621323) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 8634103141776224976940) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 7453160220494521352200) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 1712269) (lf 1026930672914726936) (lf 1712269) (lf 1712269)) (node (lf 1414197357163462698) (lf 8265096210403906191418) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 53332690034719) (lf 828747003226963980) (lf 53332690034719) (lf 53332690034719)) (lf 3440961)) (node (node (lf 102265051635858) (lf 8043681221830785957916) (lf 102265051635858) (lf 102265051635858)) (node (lf 97926681115941660810297348) (lf 8634103157169387765832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843817) (lf 7674755343157132083220) (lf 843817) (lf 843817)) (lf 3424627)) (node (node (lf 1351717) (lf 1117002666804314152) (lf 1351717) (lf 1351717)) (node (lf 1053962173263995074) (lf 134702523645972) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1859795) (lf 828759099465662500) (lf 1859795) (lf 1859795)) (lf 1116987273641295883))) (node (node (node (lf 11074084997) (lf 1035913683047514136) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8043681236124437119030) (lf 7449468971) (lf 7449468971)) (node (lf 1826967) (lf 6493992579054663139336) (lf 1826967) (lf 1826967)) (lf 3244315)) (node (node (lf 14161191059) (lf 1035947767908483096) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 8043681241621995257920) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 7453232280287582666764) (lf 17248821457) (lf 17248821457)) (lf 3391821)) (node (node (lf 88521223397517) (lf 8486484144393913319452) (lf 88521223397517) (lf 88521223397517)) (node (lf 7822338331541218279556) (lf 8412697198885266473044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355992209000575549514) (lf 909828289865531414) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3539325)) (node (node (lf 1368103) (lf 1026943867054456872) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 1103489671851704356) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007675) (lf 999900283486847014) (lf 1007675) (lf 1007675)) (lf 954865381221548043))) (node (node (node (lf 9740205143286557491204) (lf 864785690750451736) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959873587) (lf 8634031089679745056822) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1071957875511640072) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 117108525670547) (lf 981870486713860124) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526433) (lf 8412697187890150195264) (lf 12953526433) (lf 12953526433)) (node (lf 15772442819) (lf 7674521155976508391444) (lf 15772442819) (lf 15772442819)) (lf 3359067)) (node (node (lf 6375612447) (lf 1116987273641295912) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 8634103167064992415834) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 6494019610548032061466) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 85764591550475)) (node (node (lf 2751782921) (lf 7527136367765052981292) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 1071953476592713776) (lf 7449731147) (lf 7449731147)) (node (lf 17181819102) (lf 7453367408067613327408) (lf 17181819102) (lf 17181819102)) (lf 981894675969933323))) (node (node (node (lf 11611119757) (lf 864793387331960856) (lf 11611119757) (lf 11611119757)) (node (lf 12416639143) (lf 7379562422871689527354) (lf 12416639143) (lf 12416639143)) (node (lf 999920078253801626) (lf 6272559594774731063308) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375413)) (node (node (lf 13745439023113) (lf 9150404801462079504412) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 8043735289215570313288) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 6272631656766815633428) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)) (node (node (lf 15100813469) (lf 1053944574500093992) (lf 15100813469) (lf 15100813469)) (node (lf 14027399365) (lf 1103463281961631756) (lf 14027399365) (lf 14027399365)) (node (lf 663601) (lf 882806692772347936) (lf 663601) (lf 663601)) (lf 112155286634507)) (node (node (lf 129205167022243) (lf 7822338316140471222316) (lf 129205167022243) (lf 129205167022243)) (node (lf 123159329734856) (lf 828739306377019400) (lf 123159329734856) (lf 123159329734856)) (node (lf 3482023) (lf 7674755369545411149892) (lf 3482023) (lf 3482023)) (lf 1035944469373550603))))) (node (node (node (node (node (lf 155653) (lf 1026940568519524363) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 5903624711100845686792) (lf 6107586627) (lf 6107586627)) (lf 3260681)) (node (node (lf 112711552835717) (lf 1035930175722176536) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 9150449853951027707962) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 7453151215494289850380) (lf 14832853197) (lf 14832853197)) (lf 3522869)) (node (node (lf 1261025489527668744) (lf 8264979100320919928860) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 828753600833699860) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 2885984291) (lf 1008911876090232872) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 765688910721662988) (lf 58829174317131) (lf 58829174317131)) (node (lf 974899) (lf 7305793446681575456800) (lf 974899) (lf 974899)) (lf 136347495235595))) (node (node (node (lf 1597603) (lf 1117021358502264843) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 7822257256844736544822) (lf 103915460010125) (lf 103915460010125)) (node (lf 186922681532436) (lf 7453178234893030866952) (lf 186922681532436) (lf 186922681532436)) (lf 3227925)) (node (node (lf 1712289) (lf 981896874993221656) (lf 1712289) (lf 1712289)) (node (lf 12685107355) (lf 8412697184591615311930) (lf 12685107355) (lf 12685107355)) (node (lf 15101321435) (lf 6051252709085342334988) (lf 15101321435) (lf 15101321435)) (lf 3178821)) (node (node (lf 1286173) (lf 9150485866255372320796) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 8486457149184428113996) (lf 125908377182403) (lf 125908377182403)) (node (lf 827465) (lf 7305631311597431685142) (lf 827465) (lf 827465)) (lf 3449251)) (node (node (lf 3020201989) (lf 981901273039798312) (lf 3020201989) (lf 3020201989)) (node (lf 42336231399437) (lf 936833393143447578) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 7674755351953225105444) (lf 2007269) (lf 2007269)) (lf 918834384642424839))) (node (node (node (lf 11074183301) (lf 102258474024984) (lf 11074183301) (lf 11074183301)) (node (lf 3288719401) (lf 9150485880549023481910) (lf 3288719401) (lf 3288719401)) (node (lf 122059885166742) (lf 6494001586253917896712) (lf 122059885166742) (lf 122059885166742)) (lf 3473693)) (node (node (lf 14161240211) (lf 1035953265466703896) (lf 14161240211) (lf 14161240211)) (node (lf 1532087) (lf 9150485886046581620800) (lf 1532087) (lf 1532087)) (node (lf 7181475939) (lf 891813890684928012) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 121506572230797) (lf 9150611967044938924060) (lf 121506572230797) (lf 121506572230797)) (node (lf 56629748359235) (lf 8634085149367948017748) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407546245323) (lf 7674755344256643710998) (lf 131407546245323) (lf 131407546245323)) (lf 100059182202891)) (node (node (lf 127005875298467) (lf 1117018059967332392) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 101166210834470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007277) (lf 8191264187117543702566) (lf 2007277) (lf 2007277)) (lf 1116994970222805003))) (node (node (node (lf 106507) (lf 1008900880973791256) (lf 106507) (lf 106507)) (node (lf 12550824083) (lf 8634058111277509328950) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844702937114) (lf 7674737322161552801800) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260715)) (node (node (lf 116558232961156) (lf 7084324429206577840156) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197695665) (lf 9150593972437638709312) (lf 141300197695665) (lf 141300197695665)) (node (lf 1603336999258325028) (lf 7674539170375017906196) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539291)) (node (node (lf 35736342749213) (lf 1026920777309929512) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120453641) (lf 9150612004428334268512) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 936849887898239002) (lf 15906676909) (lf 15906676909)) (lf 918820090991050763)) (node (node (lf 1400875) (lf 8486367059599694495788) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 134704134553680) (lf 53331750412365) (lf 53331750412365)) (node (lf 17249018049) (lf 891820490707484740) (lf 17249018049) (lf 17249018049)) (lf 954875276826345483)))) (node (node (node (node (lf 155659) (lf 1117012562409111563) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 8265123224305089069100) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 7305577260705321746440) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 385055) (lf 981890277923356696) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 8265042167208377647162) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 6272568601973985820684) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 85232590831888008332066826) (lf 8043645193033766928412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 8634058121173113978952) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387475110) (lf 828759098391920660) (lf 130857387475110) (lf 130857387475110)) (lf 3309935)) (node (node (lf 12013838499) (lf 1116998268757737512) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 1103492968776024076) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 7674755349754201849888) (lf 811091) (lf 811091)) (lf 918828887084204043))) (node (node (node (lf 1409359877) (lf 837755296490422296) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 7527136373262611120182) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832803989) (lf 6493974564656153624584) (lf 14832803989) (lf 14832803989)) (lf 3277079)) (node (node (lf 1543675923) (lf 1008922871206674456) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 8486511182484352008250) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 7305631306099873546252) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)) (node (node (lf 18143888187405) (lf 8265096193911231774748) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 8634058123372137234508) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778593321) (lf 7453223278585886048278) (lf 6778593321) (lf 6778593321)) (lf 3219847)) (node (node (lf 125905692565667) (lf 1053958868151468072) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 909815093914058784) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798647) (lf 7453250308979743342630) (lf 7986798647) (lf 7986798647)) (lf 1008906378532012043))) (node (node (node (lf 73735) (lf 116553870016536) (lf 73735) (lf 73735)) (node (lf 4362477609) (lf 8412634131997808754742) (lf 4362477609) (lf 4362477609)) (node (lf 1843401) (lf 828759097586614280) (lf 1843401) (lf 1843401)) (lf 3244321)) (node (node (lf 5704425491) (lf 1117021358502264856) (lf 5704425491) (lf 5704425491)) (node (lf 21475369008) (lf 9150503900445091135552) (lf 21475369008) (lf 21475369008)) (node (lf 15504023779) (lf 7453376395475658784780) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 8117288054694580748428) (lf 900814488306286632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106405347334) (lf 9150611997831264501844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407411962027) (lf 828750302701420570) (lf 131407411962027) (lf 131407411962027)) (lf 112155286503435)) (node (node (lf 15436529831) (lf 7379517379178834346028) (lf 15436529831) (lf 15436529831)) (node (lf 8707854109071898083468) (lf 134702523875376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941693) (lf 1071957877793341482) (lf 1941693) (lf 1941693)) (lf 981890277923356683))) (node (node (node (lf 1155085) (lf 864791188308672536) (lf 1155085) (lf 1155085)) (node (lf 169328146415636) (lf 9150593966940080570422) (lf 169328146415636) (lf 169328146415636)) (node (lf 121510733373595) (lf 8781559980984648679432) (lf 121510733373595) (lf 121510733373595)) (lf 3440941)) (node (node (lf 84022336846697872777953286) (lf 9150359765465805717532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 9150639008433912496192) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260004) (lf 6493974571253223391252) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277151)) (node (node (lf 53330676293657) (lf 864793387331960872) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899512329) (lf 9150639028225121796196) (lf 4899512329) (lf 4899512329)) (node (lf 7449960551) (lf 828752502127362080) (lf 7449960551) (lf 7449960551)) (lf 1035913683047514123)) (node (node (lf 90067113590792198824411146) (lf 7822320301741961707564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 936859781422514250) (lf 6510223437) (lf 6510223437)) (node (lf 3227907) (lf 909835988728627270) (lf 3227907) (lf 3227907)) (lf 1053954470104891403)))) (node (node (node (node (lf 548883) (lf 1117015860944044039) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 8412724198492798189612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728659) (lf 6493929528659879837704) (lf 1728659) (lf 1728659)) (lf 3326221)) (node (node (lf 1155209) (lf 954873077803057176) (lf 1155209) (lf 1155209)) (node (lf 16644571321) (lf 9150485882748046737466) (lf 16644571321) (lf 16644571321)) (node (lf 8265136760400524181660) (lf 6051225687487578062860) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522875)) (node (node (lf 120407060603027) (lf 9150449837458353291292) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 8634085142770878251080) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040425) (lf 999900282278887444) (lf 6913040425) (lf 6913040425)) (lf 3539313)) (node (node (lf 15235080355) (lf 1026930672914726952) (lf 15235080355) (lf 15235080355)) (node (lf 119860459299010) (lf 1103472078591655956) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007267) (lf 828753601907441700) (lf 2007267) (lf 2007267)) (lf 1026915279751708683))) (node (node (node (lf 2483134469) (lf 981870486713761816) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 9150449851752004452406) (lf 3288719399) (lf 3288719399)) (node (lf 1728711) (lf 7453205256490795139080) (lf 1728711) (lf 1728711)) (lf 3522841)) (node (node (lf 10134659219) (lf 1117009263874179096) (lf 10134659219) (lf 10134659219)) (node (lf 12685107357) (lf 9150639005135377612858) (lf 12685107357) (lf 12685107357)) (node (lf 193520556703776) (lf 7453223273088327909388) (lf 193520556703776) (lf 193520556703776)) (lf 3195211)) (node (node (lf 1279038238836817932) (lf 9150539909450900865052) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311429) (lf 9150621000632472748108) (lf 125907840311429) (lf 125907840311429)) (node (lf 8120770601) (lf 7453250300183650320406) (lf 8120770601) (lf 8120770601)) (lf 3441021)) (node (node (lf 125355399856260) (lf 1035947767908483112) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301387) (lf 792723702625468452) (lf 121510062301387) (lf 121510062301387)) (node (lf 140754200461496) (lf 891813892429758502) (lf 140754200461496) (lf 140754200461496)) (lf 1116992771199516683))) (node (node (node (lf 1122313) (lf 126450682626072) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 891813890416492552) (lf 16711950549) (lf 16711950549)) (lf 3162407)) (node (node (lf 5704491029) (lf 864776894657396764) (lf 5704491029) (lf 5704491029)) (node (lf 12953559225) (lf 8486457142587358347328) (lf 12953559225) (lf 12953559225)) (node (lf 15772475619) (lf 6493929535256949604372) (lf 15772475619) (lf 15772475619)) (lf 3473749)) (node (node (lf 8117414157133615890572) (lf 1008900880973791272) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503794375) (lf 8634085152666482901082) (lf 15503794375) (lf 15503794375)) (node (lf 1071986469458690218) (lf 6272640667264605274138) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 125351036649483)) (node (node (lf 2751782949) (lf 7379535393577343860780) (lf 2751782949) (lf 2751782949)) (node (lf 7449747535) (lf 909823890007081008) (lf 7449747535) (lf 7449747535)) (node (lf 2105583) (lf 8191264189316566958122) (lf 2105583) (lf 2105583)) (lf 1053947873035026443))) (node (node (node (lf 9887797121270128132100) (lf 1026920777309929496) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1396180759362289686) (lf 8634112154473037873206) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 120410684874907) (lf 5903624713299868942348) (lf 120410684874907) (lf 120410684874907)) (lf 3178801)) (node (node (lf 12282159251) (lf 7822239228152575868956) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 8486421118188385828936) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7453205263087864905748) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 10625756967207516225560) (lf 1008908577555300392) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 110514274869385) (lf 1103478674856214536) (lf 110514274869385) (lf 110514274869385)) (node (lf 909393) (lf 7453232291282698944544) (lf 909393) (lf 909393)) (lf 100059182333963)) (node (node (lf 102815948431523) (lf 8486403088396713525292) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432137) (lf 5903588682303826657288) (lf 14027432137) (lf 14027432137)) (node (lf 3318163) (lf 999910180299456586) (lf 3318163) (lf 3318163)) (lf 1008922871206674443)))) (node (node (node (node (lf 1335429) (lf 1117018059967332363) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 9150611975841031946284) (lf 103915460059301) (lf 103915460059301)) (node (lf 46734814781461) (lf 7674521149379438624776) (lf 46734814781461) (lf 46734814781461)) (lf 3260687)) (node (node (lf 1319049) (lf 1035937872303685656) (lf 1319049) (lf 1319049)) (node (lf 1414197357163462682) (lf 8486457139288823463994) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12913153249393756454942) (lf 7305604284502109274124) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473729)) (node (node (lf 119857237680274) (lf 8265042150715703230492) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111478853827) (lf 9150611991234194735176) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121016393) (lf 6272586621870053474326) (lf 8121016393) (lf 8121016393)) (lf 3506547)) (node (node (lf 3020202019) (lf 954875276826345512) (lf 3020202019) (lf 3020202019)) (node (lf 128657491845314) (lf 101165002874900) (lf 128657491845314) (lf 128657491845314)) (node (lf 1859763) (lf 7453277329477995986980) (lf 1859763) (lf 1859763)) (lf 837769590141796363))) (node (node (node (lf 13221568645) (lf 1053928081825431576) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 8265042165009354391606) (lf 7449468967) (lf 7449468967)) (node (lf 1630359) (lf 828752500516749320) (lf 1630359) (lf 1630359)) (lf 3277083)) (node (node (lf 10403111059) (lf 1053962166686400536) (lf 10403111059) (lf 10403111059)) (node (lf 864795044787617948) (lf 8265042170506912530496) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101206689) (lf 828755799320117260) (lf 15101206689) (lf 15101206689)) (lf 3440973)) (node (node (lf 103914654638235) (lf 9150566931048665137180) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412634141899923931268) (lf 8634058127770183745620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13355992209000575549482) (lf 936849887629803542) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3383707)) (node (node (lf 56628540153895) (lf 1035951066443415592) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301381) (lf 1103490771363348516) (lf 121510062301381) (lf 121510062301381)) (node (lf 3113082) (lf 1071957877524906022) (lf 3113082) (lf 3113082)) (lf 981886979388424203))) (node (node (node (lf 9740205152082650513412) (lf 900814488306286616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905947) (lf 7305793433487435923464) (lf 52232909905947) (lf 52232909905947)) (lf 3326247)) (node (node (lf 117108525670533) (lf 1008892084880736284) (lf 117108525670533) (lf 117108525670533)) (node (lf 17248559289) (lf 8634058116775067467840) (lf 17248559289) (lf 17248559289)) (node (lf 15772442787) (lf 6051225691885624573972) (lf 15772442787) (lf 15772442787)) (lf 3391835)) (node (node (lf 2080595991) (lf 900819985864507432) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 9150612001129799385178) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726117) (lf 828755800259641370) (lf 15906726117) (lf 15906726117)) (lf 774704900767711243)) (node (node (lf 26940786647049) (lf 7822284272944942678060) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 134703329247300) (lf 6375989319) (lf 6375989319)) (node (lf 2105593) (lf 7453376415266868084784) (lf 2105593) (lf 2105593)) (lf 1026930672914726923))) (node (node (node (lf 13758603405) (lf 900822184887795736) (lf 13758603405) (lf 13758603405)) (node (lf 12416639127) (lf 7822284280641524072506) (lf 12416639127) (lf 12416639127)) (node (lf 990912328639266970) (lf 6493920523659648335884) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391797)) (node (node (lf 18143619768329) (lf 7084387479601361141788) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235342531) (lf 8265096218100487585864) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 6493992585651732906004) (lf 65427854647335) (lf 65427854647335)) (lf 3457381)) (node (node (lf 123708011454621) (lf 1116994970222805032) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495625) (lf 666609718919331852) (lf 13490495625) (lf 13490495625)) (node (lf 202317522141232) (lf 891813892027105312) (lf 202317522141232) (lf 202317522141232)) (lf 116553870016523)) (node (node (lf 102266125508770) (lf 8412634126500250615852) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 1053958868151468043))))) (node (node (node (node (node (lf 286725) (lf 1035947767908483083) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 6124985639985762959368) (lf 6107586579) (lf 6107586579)) (lf 3293449)) (node (node (lf 112711552966797) (lf 1116994970222805016) (lf 112711552966797) (lf 112711552966797)) (node (lf 828762948696850582) (lf 7527172404258653405242) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853149) (lf 7674512144379207122956) (lf 14832853149) (lf 14832853149)) (lf 3359031)) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 42336097181763) (lf 8265123239698251857992) (lf 42336097181763) (lf 42336097181763)) (node (lf 130857387704518) (lf 7453232284685629177876) (lf 130857387704518) (lf 130857387704518)) (lf 3506539)) (node (node (lf 2886000675) (lf 1026926274868150312) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 1103478675124649996) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 7674728328156437577760) (lf 1007715) (lf 1007715)) (lf 819749693805658123))) (node (node (node (lf 106663500726404) (lf 85764591550488) (lf 106663500726404) (lf 106663500726404)) (node (lf 6936768500368374268044) (lf 8043618185729653817398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916741) (lf 7674539163777948139528) (lf 14295916741) (lf 14295916741)) (lf 3277077)) (node (node (lf 1712305) (lf 1026932871938015256) (lf 1712305) (lf 1712305)) (node (lf 12550824107) (lf 8486484160886587736122) (lf 12550824107) (lf 12550824107)) (node (lf 1843423) (lf 6272613637970259607564) (lf 1843423) (lf 1843423)) (lf 3162439)) (node (node (lf 18143888236565) (lf 8486421093999130017820) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 9150539935839179931724) (lf 117111747322053) (lf 117111747322053)) (node (lf 827433) (lf 7453205264187376533526) (lf 827433) (lf 827433)) (lf 3506553)) (node (node (lf 6778363941) (lf 1008922871206674472) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 1103472079396962336) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 8191264186018032074788) (lf 2007253) (lf 2007253)) (lf 918834384642424843))) (node (node (node (lf 13221666949) (lf 105557411561496) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 7822338321638029361206) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843413) (lf 828753600028393480) (lf 1843413) (lf 1843413)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 1053967664244621336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886425782) (lf 7822338327135587500096) (lf 12886425782) (lf 12886425782)) (node (lf 7181492323) (lf 909828289194442764) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 103914386137229) (lf 9150620974244193681436) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630151028807) (lf 9150593983432754987092) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407546245291) (lf 8191264178321450680342) (lf 131407546245291) (lf 131407546245291)) (lf 102258473893899)) (node (node (lf 12215181474) (lf 1053968763756265512) (lf 12215181474) (lf 12215181474)) (node (lf 8707800064226900869260) (lf 909818392448942118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007261) (lf 7453277332776530870314) (lf 2007261) (lf 2007261)) (lf 900825483422728199))) (node (node (node (lf 221195) (lf 1026915279751708696) (lf 221195) (lf 221195)) (node (lf 837769598262853778) (lf 9150566945342316298294) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696388194831515674) (lf 8191246156226359771144) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309867)) (node (node (lf 954848892909928580) (lf 7822194192156302082076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9445602263833815416992) (lf 8634103152771341254720) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 125909316706469) (lf 6051252713483388846100) (lf 125909316706469) (lf 125909316706469)) (lf 3162463)) (node (node (lf 35736342732825) (lf 1035927976698888232) (lf 35736342732825) (lf 35736342732825)) (node (lf 4899528713) (lf 9150621011627589025888) (lf 4899528713) (lf 4899528713)) (node (lf 15906480301) (lf 7453376403172240179226) (lf 15906480301) (lf 15906480301)) (lf 954848888546885643)) (node (node (lf 32438747504683) (lf 8633941012189639344172) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465225) (lf 114361558327376) (lf 5436465225) (lf 5436465225)) (node (lf 17248821441) (lf 909834889216999492) (lf 17248821441) (lf 17248821441)) (lf 981896874993221643)))) (node (node (node (node (lf 286731) (lf 1026943867054456843) (lf 286731) (lf 286731)) (node (lf 11068262641749675245580) (lf 8412697176895033917484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 7453151213295266594824) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 647199) (lf 1026926274868150296) (lf 647199) (lf 647199)) (node (lf 136352328261814) (lf 8412616119798322495546) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 7231799293808627335180) (lf 14832804045) (lf 14832804045)) (lf 3440955)) (node (node (lf 85232590957989897477251082) (lf 8265006121918684200988) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 9150566955237920948296) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071983720075411622) (lf 7453277320681902964756) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408241)) (node (node (lf 15235063971) (lf 954873077803057192) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 909804098797781004) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 8191264183819008819232) (lf 811059) (lf 811059)) (lf 954857684640038923))) (node (node (node (lf 2483101701) (lf 864776894657298456) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 8043645207327418089526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295802005) (lf 828750301493461000) (lf 14295802005) (lf 14295802005)) (lf 3293463)) (node (node (lf 1812111379) (lf 1026937269984591896) (lf 1812111379) (lf 1812111379)) (node (lf 846779546229620890) (lf 9150593969139103825978) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520556818512) (lf 7453205258689818394636) (lf 193520556818512) (lf 193520556818512)) (lf 3293511)) (node (node (lf 10477894764999764770828) (lf 8412670146501176623132) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125907571875973) (lf 9150566957436944203852) (lf 125907571875973) (lf 125907571875973)) (node (lf 991305) (lf 6494001593950499291158) (lf 991305) (lf 991305)) (lf 3375485)) (node (node (lf 125905692565637) (lf 1117009263874179112) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 936836691678330912) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929)) (lf 1026920777309929483))) (node (node (node (lf 188423) (lf 119852807553048) (lf 188423) (lf 188423)) (node (lf 11215908654132681343016) (lf 8633995060882726027318) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2040033) (lf 7305703361494888349704) (lf 2040033) (lf 2040033)) (lf 3277089)) (node (node (lf 1946361877) (lf 774704900767809564) (lf 1946361877) (lf 1946361877)) (node (lf 21475368992) (lf 8043735284817523802176) (lf 21475368992) (lf 21475368992)) (node (lf 15772459235) (lf 7674755338759085572108) (lf 15772459235) (lf 15772459235)) (lf 3375445)) (node (node (lf 8117414157133615939732) (lf 918828887084204072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 9150621005030519259220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411765419) (lf 7305631313796454940698) (lf 131407411765419) (lf 131407411765419)) (lf 116553869885451)) (node (node (lf 126456052375714) (lf 7527091331768779194412) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465227) (lf 101166881923120) (lf 5436465227) (lf 5436465227)) (node (lf 1810621) (lf 7453367404769078444074) (lf 1810621) (lf 1810621)) (lf 1008911876090232843))) (node (node (node (lf 42334217805837) (lf 900819985864507416) (lf 42334217805837) (lf 42334217805837)) (node (lf 20669825044) (lf 8486529194683838267446) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066955) (lf 8191291192222633558024) (lf 122610245066955) (lf 122610245066955)) (lf 3457325)) (node (node (lf 10256524826167014998022) (lf 6863008536317934354460) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 7822338331533634011208) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 828750302298767380) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3318163)) (node (node (lf 10625612834976808796184) (lf 900822184887795752) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 5436416009) (lf 9150639029324633423974) (lf 5436416009) (lf 5436416009)) (node (lf 13503516619794991923246) (lf 7231862355198526914592) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1053928081825431563)) (node (node (lf 90068884478223274941366282) (lf 8043681230626878980140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223433) (lf 1103512764549021776) (lf 6510223433) (lf 6510223433)) (node (lf 3252619) (lf 936857586492899398) (lf 3252619) (lf 3252619)) (lf 1117004865827602443)))) (node (node (node (node (lf 548899) (lf 1117015860944044043) (lf 548899) (lf 548899)) (node (lf 1351106279510409228) (lf 8634085127377715462188) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569923) (lf 828744803935240200) (lf 14698569923) (lf 14698569923)) (lf 3162383)) (node (node (lf 1319053) (lf 981894675969933336) (lf 1319053) (lf 1319053)) (node (lf 1531963) (lf 9150503897146556252218) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 6125012663782550487052) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 120409073885339) (lf 7527172387765978988572) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412128261) (lf 9150593976835685220424) (lf 46734412128261) (lf 46734412128261)) (node (lf 991335) (lf 7453367392674450538516) (lf 991335) (lf 991335)) (lf 3359091)) (node (node (lf 12013887651) (lf 1035937872303685672) (lf 12013887651) (lf 12013887651)) (node (lf 128656552321218) (lf 747678910258659348) (lf 128656552321218) (lf 128656552321218)) (node (lf 2007251) (lf 7453232293481722200100) (lf 2007251) (lf 2007251)) (lf 1035922479140667403))) (node (node (node (lf 4630618117) (lf 1008892084880637976) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 7527172402059630149686) (lf 7449485359) (lf 7449485359)) (node (lf 1728663) (lf 7674566185375712411656) (lf 1728663) (lf 1728663)) (lf 3162395)) (node (node (lf 10403094675) (lf 1008926169741606936) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 7527172407557188288576) (lf 12953559213) (lf 12953559213)) (node (lf 15101321377) (lf 6494001588452941152268) (lf 15101321377) (lf 15101321377)) (lf 3244363)) (node (node (lf 1279039888305586188) (lf 8265123215508996046876) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182341) (lf 9150639015030982262860) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 7453277321781414592534) (lf 1925227) (lf 1925227)) (lf 3473789)) (node (node (lf 1026915284114751620) (lf 1053962166686400552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 134702523777060) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007723) (lf 909828290939273254) (lf 1007723) (lf 1007723)) (lf 864793387331960843))) (node (node (node (lf 40134926082057) (lf 128649974317080) (lf 40134926082057) (lf 40134926082057)) (node (lf 450611) (lf 8412670160794827784246) (lf 450611) (lf 450611)) (node (lf 16711950537) (lf 909828288926007304) (lf 16711950537) (lf 16711950537)) (lf 3227943)) (node (node (lf 5704425477) (lf 900805692213231644) (lf 5704425477) (lf 5704425477)) (node (lf 12953559201) (lf 9150539929242110165056) (lf 12953559201) (lf 12953559201)) (node (lf 15504007363) (lf 828744804740546580) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 2214846491) (lf 1026915279751708712) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 9150593986731289870426) (lf 15503777987) (lf 15503777987)) (node (lf 1071986469458493610) (lf 828753601236353050) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 128649974185995)) (node (node (lf 26940786663433) (lf 9150422824656682041388) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1103496269726875696) (lf 5302214727) (lf 5302214727)) (node (lf 2105567) (lf 8781559999676346351658) (lf 2105567) (lf 2105567)) (lf 1116998268757737483))) (node (node (node (lf 9887797121271134789642) (lf 1053942375476805656) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12416639155) (lf 9150620988537844842550) (lf 12416639155) (lf 12416639155)) (node (lf 999920078253867210) (lf 6051198665889813790732) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211569)) (node (node (lf 12215050386) (lf 8043600157037493141532) (lf 12215050386) (lf 12215050386)) (node (lf 14161584323) (lf 8633995070778330677320) (lf 14161584323) (lf 14161584323)) (node (lf 7449927719) (lf 7674566191972782178324) (lf 7449927719) (lf 7449927719)) (lf 3490145)) (node (node (lf 10625756967207516209176) (lf 1026922976333217832) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 14027399367) (lf 134702523547656) (lf 14027399367) (lf 14027399367)) (node (lf 909361) (lf 7453250305681208459296) (lf 909361) (lf 909361)) (lf 102258474024971)) (node (node (lf 129204227498147) (lf 8633977040986658373676) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206733) (lf 6124949611188743929864) (lf 15101206733) (lf 15101206733)) (node (lf 3416479) (lf 999913478834339920) (lf 3416479) (lf 3416479)) (lf 1026937269984591879)))) (node (node (node (node (lf 1597573) (lf 1053968763756265483) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 9150620983040286703660) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647172) (lf 5903651732698609958920) (lf 186922681647172) (lf 186922681647172)) (lf 3293455)) (node (node (lf 1450121) (lf 1053952271081603096) (lf 1450121) (lf 1450121)) (node (lf 1414197357163397146) (lf 8634031091878768312378) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1576312652513787934) (lf 7453178237092054122508) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3506497)) (node (node (lf 119859250954395) (lf 8412616103305648078876) (lf 119859250954395) (lf 119859250954395)) (node (lf 125907571876035) (lf 9150620998433449492552) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121016361) (lf 7453178242589612261398) (lf 8121016361) (lf 8121016361)) (lf 3252619)) (node (node (lf 3020234789) (lf 981896874993221672) (lf 3020234789) (lf 3020234789)) (node (lf 1679437) (lf 134702523662358) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 936849888569327652) (lf 1728691) (lf 1728691)) (lf 864791188308672523))) (node (node (node (lf 10000375941) (lf 1116978477548142616) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 8412616117599299239990) (lf 1450033) (lf 1450033)) (node (lf 14967005383) (lf 7231862342004387381256) (lf 14967005383) (lf 14967005383)) (lf 3375389)) (node (node (lf 12013723795) (lf 1117012562409111576) (lf 12013723795) (lf 12013723795)) (node (lf 12953542839) (lf 8412616123096857378880) (lf 12953542839) (lf 12953542839)) (node (lf 9445746397716005126304) (lf 7453250294686092181516) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457357)) (node (node (lf 86322065875085) (lf 8412724189696705167388) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 9150566961834990714964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355992209000575352874) (lf 7453367393773962166294) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 85763786211339)) (node (node (lf 88858040197222780681601030) (lf 1117015860944044072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 1103496268921569316) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105581) (lf 7453367402570055188518) (lf 2105581) (lf 2105581)) (lf 1026922976333217803))) (node (node (node (lf 79791760605869319544422404) (lf 918828887084204056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282388643) (lf 8265123229802647207990) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 7453367386077380771848) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 85771907383428) (lf 1026906483658653724) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953460897) (lf 9150566950839874437184) (lf 12953460897) (lf 12953460897)) (node (lf 8634112179769926238370) (lf 828747003763834900) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440987)) (node (node (lf 6375596059) (lf 954863182198259752) (lf 6375596059) (lf 6375596059)) (node (lf 4899528773) (lf 9150621008329054142554) (lf 4899528773) (lf 4899528773)) (node (lf 15906726093) (lf 7453250302382673575962) (lf 15906726093) (lf 15906726093)) (lf 819740897712504843)) (node (node (lf 3288670245) (lf 8043645201829859950636) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 134703463465030) (lf 7449731143) (lf 7449731143)) (node (lf 2105569) (lf 7674737344151785357360) (lf 2105569) (lf 2105569)) (lf 1053952271081603083))) (node (node (node (lf 13758734477) (lf 954865381221548056) (lf 13758734477) (lf 13758734477)) (node (lf 101717107859607) (lf 8043645209526441345082) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 828743704692031500) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424565)) (node (node (lf 18143619751945) (lf 7379535384781250838556) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161633475) (lf 8412670170690432434248) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 828752501322055700) (lf 131407143526599) (lf 131407143526599)) (lf 3506533)) (node (node (lf 15101075617) (lf 900825483422728232) (lf 15101075617) (lf 15101075617)) (node (lf 14027399305) (lf 693631316683603980) (lf 14027399305) (lf 14027399305)) (node (lf 1007735) (lf 909828290536620064) (lf 1007735) (lf 1007735)) (lf 119852807553035)) (node (node (lf 128654404575394) (lf 8633995055385167888428) (lf 128654404575394) (lf 128654404575394)) (node (lf 6107603027) (lf 7453115184498247565320) (lf 6107603027) (lf 6107603027)) (lf 3178761) (lf 1117009263874179079))))))
set_option maxRecDepth 524288 in
private def p29359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9437d46bb8e661aea335c7330cd5190639986408bdb1c7c2f646258e3e1892359c72b1db917a639585e88d471cac35946a18d461a8234ac6a30d291a1635186848ce71a8c33946498d46192231ac6a30c691bde37c86f68dc71be437146d78df21b5a360c6f90d81191e37c86468e031c4c38246bf8e261afa37ec7130df917c639e85f08de31cf438046978d2e1bc2366c6970d991bbe377870c8ddb1c2c376464f8e16193a329c72d0ca516f639d85bc8e6b1ce42de471d8e6e16f238bc7350b79164e38e85928be31c5c2c940198be200622f6c5ed003117a62f480189d9f01347674eaf80a23b9274ec0b1009e3a72742c1571df9393e2d18e4e89db169427644eb8b4a13aa279c5a509e513be2d284ee89e3169427844318b4e10c22dac5a30b69197e2ef85d08cab197c0f7463783ae055c0c38067046a014405780ff024e00b475a85ff0e5617a431b865500323bf40868eaf1d0a132420282990b5a3852780c5630ba13b3e76780589dff10f466641f180d232ec6838209015e04ac0f8863d02153bf603380af024e042a77dc4db004d3be6340866f8e2619ba0a6c57b1ad1052e0a685cf02953bde77b8129024e321277bccaf025633d277ac209040e32d2775c06700c602841be83791ba6373c6e886ab874e00dc1e886aa8c530a2c6bf4617816205742ff872b0c5203ba0baceeb095a185c395864b049605d2764c4b7030118f6764863c9de71cac31b465b80ca083401a80708be700642f9865a9de302b407c80ec9ddf02641174eed804a0d0230ec1890369024e049861d0e161bb424e4eeb87a6024a774c61d012517d62fa80748c4f1c2c3134ee78d4e17fa772c2391d091ad639686b49dc700ac03a4ee18c06198a76fc3cf009a0bbc1b2834a8bdf0f7427c85ee8c43188404940ef809a03f407745ef83c60d9c02685ee9dbb185c04941b98372070238cc7330e32164a76dc3c11db30bcc217833a9daf01340e9802f00b119e630186789d5b03f40eb82350c0d3a36026803106da016a303c04d0c0e1bbc32d81bf0026001c7464607809a181c3178eac8ccf1bbc3334ed5831608b2769c0b51d7d1ac634b86b08beb17d40494ed1831606c230cc61901253b3e75d816e9d4306247504ec1808a3b02766c04d00e2016c301860e83db01a40f64ecb848e0b4a346c7330d193b2638586649d8f1b3434b86149267199c377861291671c8c34d483d907a033c0698932907b22cc06a883c8be71bbc2f947318b7a1c8439987309d2b3a540b946dd8e661b72762c24d05991c8e39287228c3f187c04946d18e661b4271fc25904d5197e32f8e3f049d3b0e12c82689d8306240d84ebf84fa03da75ec72b0cbd195e38f86569d771934301c71f0c053ad602881d71d693ae602780ee9d6f03f40b74ea9809e3aa2345c73d0d153ad601680588c1b1cb43064e158b2616f470a87168cc31cb43304eb382fa0b9a753c0511d5d1aae0ab8129012601cc2fac6170e56182a2f5c6550cb617ac2fa85ff0d5e3a9a30dc61b012517be04986170c3617ac2f785ff0d563a9e753805c9d631c7c3554eaf830e0702756c059000a03b233bc071049e183439686769d573aac049462b8e3e18aa755c61d1c6e03b2754c0930c3617bc31580f29d4f00241a54ea58e5618a2749c04f1d253a8e027802f01fa39fe02c80931cfe17fa750c27b038d3a7e385863c9d133a2432a4e9d82ba03b274dc72b0ca918e639686388d4f1cac3534e9987a2014c0af8e978126186c2f786ab06913a560498e7f0c953a4e0588e918126186c2f7862b01dd3a3e05a80f68c5b18b438586589d1b03b402c8e8b8c523a2639585fe8c471cb43114e878bea196a0dcc65b012617d430f41b3836600740dc4e85830e06fa741c0bd02453a0612780930cea39fe39586169cfb06240e34711831207222fdc5fb0e2139ee00f802503611cbe39785bc9cd339a43454e79832606542d04e538572124c7294e7780fa0f3273ac109026119f6399867c9ce708fc166467f8b7a12cc33f87308bfb1bdc2fe8e718d3e0b3a737ce31004d39b60b682ce8d0f1cf43434e6b895e1b4433fc7330de517e633f82cf0bf21a6a734c73d0cf5399e1358e338b7a38cc33f4e65859e398e34c85f78bee1cc42de471b8e36164a369c7250da51b6e36d873d0c7d398606185a09cbf029417346338bfa18ca72ec6cf1cb71cf436d4e598c86395e392867e9cab124c03e817b02a1394e0bc807d02a1387e2ca8e1e9ca30ae42e843c3891e158c19883c29c9f17742da4e4d8036008c19d4e4b831a062c1574e49855e391e0c581fe843b062c10e81fc9c8b0bec1ca4e4385f60e72720c0b501bd38fe39586749c7b0acc1574e3b8bc238e615b85d09c6f1c2c3164e358b7a1bec719c7250e6938c60c6818f0b411b9e39586e69c5f122c1e64e2d93d20acc5424e2985ea38a21b8c3711c570bcc1ac4e2987660e52713c5bd059a1cc439986989c4b159c2cb8e2389260aec2e84e218b2e387e15c8e1d8926174270dc5b9070e38662308e178b7a1b6c70ac73d0e5d384e0c881fc9c2316e41c3853e9c1f0844706c5bd0cde1c4c39b4e0b89161742704c5b9070e119a0e7c505039d381e062811c9c0b16ac2d8440f881a103c0134e038b6216141344e018b76096c14d41cf8322073a6ffc24b042137f61f583ef1661) (ReplayFast.packedGroup 6 0x34b67888d2d0c2e0164030803106b60d946d08ed91b450f0e179833a82eb08140ab8051046601a40ba83c31b4e17642bc8da882933b4c1f382051e2200fc5f58da51a8a1c4c1e1827100fa051c0a4861700b20184789803106b617446fd84e9036e009419e4bed8af62fb2314c6291aa10f9e0ab818700a208cc0f783e70cc634cc6a24bed97da18dc68d43e7846601a40f786630cc2180c30c83e700c1334e07e857b1a89310e0058d58975b19940058bad012a026c6218c6898db392c0d84c4382ae061c028823300d23a6430f86b31d0e199c32581bf03de07cc1388205040e0a5c62182c705920f0c092857902e631b42568cd298d704940734bad82ae061c028823300d2025404d8c0f18d2049c057863d052e2eb407c8c1b04fa0b1c21e843b0592318c63583dd095a3a525d6c15700a208cc0348bad058e0b240b7864b0d6615e41e98dc499a717646354bad84e209f43168c1a8c4f189c00c466580160764314c00b030e01a47958629175a32bc1048f048c533cac314800b014a061c1198ee10cca37cc6638209005607bc33186670c06184c02e83eb0e19199677f8187046601a416d8ed31e5e182c2ff8665041200ac386865500ba0fac1678bed1cc519960c3805100d2333c648815d0162199414b82c704e23abc743861f07a60f546698cd08ccb01a40f986650cc23a7c30c810b07a604947648cd09dff061c1198eff198e08247988ebd03dd3bfe11982db1e5e17fc7988c85199e00b407d805d19220d9477f4f318bfe182c104802b0e1a01c402e812b07d6346a770c18704663cc47704f3380b200ac6634f3184660b6c79785ff00b20184015836f199d3cbe0c38e9b1d7a06fc0f982711e5b0a5c1634ee1998e08240158ee099a717646694f2b812e026c2bd8d8c9e533ab4793c36f00c118f6085863d03e53a267448eae9e4b180c02e4f0f9e1e0362788c233040e3c42790c5a3051d3c3e76184010be219ea314c00b030e08cc0348f0f1e4232bc10486289e43061c1198069013a2ffc1048f209e1f025c7874f2384e20a2a790c1ef0caa198c1648657037e09c41458c568be713e417585f31d4d3c7e27c83d103713c7616d828a9e2b1584114462983de195433182c90cae06fc1388628845705740588eb8844f08ac2e682269e1f025461a4ef18362063c2ac4e9987a60f546e2cc6b0bb231b26e0ce371d7136fe2af85d09b2f38d4272462d9d5e18b474e470b815e057475c400b8e1635d40058e989a6702c4699400b80163bc2699c62b01dd1cae7528e9c8c4b02ec2d0400b9b6e055c1198095197608240948f071b2e00ec00580630142370c3128d071da634cc027837d06f236fc6e08037074e0f442fa462586b603e4699837d08760de46df8dc51b820bac395400b8466025465d820902523c1c6cb803b02ae01a40058ed300c634cc050804f1b8618940388007006e07bc6df866106ea18641e88dc08c4b02c40ab860f0c1618443158ef30c9e03b4085816f04e207c614b82c9058d002e1198cbb041204a4783815700d2341c0f880af006601c4307860b0c2218947798ebd0c9e036408681ef02e20ffc761800b0cf61acc72d849908c13a663858d751d32312478a8cbb041204a401580710c1e36dc3018f0f00b2341c07e8f1b9da634ca78acf151b6d3c660ab8127005a3b3a78acf0f1a0e3b4c78a8d329e2f3a940774f1581fa185c030836f0136370a1e1c03f01d2037c044802101360f0c0db4f1385ba17741474f11830a00bc770c1ef1dc20162787c04d02ae2f1c1198069024e03fc057802d00b217fc30086051de61acc311864f021a03640b883ff09323862786c209046601a433b80070ca93c2e413885710820aec784c56104593c1e01a8185126701c449981ee9dfb09f4145470b812e3bf465d8209046601a43858d07025600cc038860f0c16180c75e81ef00160274624805901f634cc21d843d1b8a37040af83dd0d651c2e3858db69d3315ec74c470b99763c1c6cb8209046601a416d8ed3013a34cc624804f02ba00ac0528dc30e160494038860f0c16180c35983e700b93c1e1048163178e01a40c28f059cca1952781c6a1059d3bf604e8ef183c6312217cc2f905ee1682772c15f0d653b8e02c8e8b1d393b762ef84a70bb53b3602c8ead8bfe3a9475c4ea384e61a1c33d4e998142370a39ec7350e771bdc257473987521cde36087348e670ffc186841e8e170604223870a8e5b196471b80f28e57019c74c46558466195233bc0650ced17d603285f4837301440dc45ef846a17ba2f5c0530bd51c960ac8ea28e3f0194766471b82b23bc2077c15901dd1c4e0ac8eac8e1b0194771470b808a03a202ec04d00b90166026805880bf013402f405b809a016a030c04d00c1150e2db85428a7f16dc29f45418b6e150229ec5b70a7914ee2db853a88cb16e423244618b721182085c067021506fe02881be80eb019403a41ef80d207ba086c0670219044603381108697014c1a5407180ca01c21c5c06b07150d260298348869f014c1a7434d80a60d32087c067021d070e02881c2838301440e040f3809e03ca078c04f01e103b602780ec871301ac1c4407380ca01ca03bc06500ed1c161f683a883e701a40f9429b8b760a6a233c5b908cd118e2dc8462854316ec150429f8b760a7a14ec5bb05391bee392871a8df3)) (q (ReplayFast.packedGroup 6 0x2cc00585f305be026464f81db005601642ff8d6304720b6479742df83b60d140af81570472026416f810f195e363c01580590bfe3a6c75385d91b2213ec2218d8885bf026416f834502ba08e416c8f2f0bfe0164015802d01323714648434583b60d12316c66703de081412943458132195c1a2434787a61aca1a2c18704720d1c31681f30b7608fc6638d7f1c4e0d1232bc0990c5a0b7e11c82df1e5e17fc799462d830e08e41a381f3052e0b640f38f2f058e17fc13880590c5a00ac64842e385c617421a3c23900d2014433186610c06195c30c805900c23a9c018802b06b60d1c27a8ccb1c56333232ac55f0ab117ce059800b0be6027c61245f38472061c04f80990146029c5ff8c3518d204a40ab85f30c2f306c62b8ed303ce303c14b80af0c7917ce0ab8239030e01a402880b10c7a0a5c2f982c704e23a7471b8e991dd117ce16c8c5687cb133c27541e785b209f4163410f82ae057469340b3801635645e38dad099231242f98cbb0056185c3118d7502ae0f940538dc306de016c38f85ff0c0a079c779864f0216043c0b880b3095a38621f2c00b1ab2132462485f31976188c6ba81570c2e00ac0268067014e370c1b7805b0bfe180430286b30c1a193c03983e502e1188e051800a8c2f04a40518d748be7026400545ef891e1742264c09f001505261758348801705240058dd8897b012419d400b8292002c6e543e785f20cfa1a2c02b02523b3a16ec2830b4105d62678558801705246b1800b030e08d40ba820903de199c0348051029219940ab81290bde187c2648029006e315c6f380a11be60f446f6837500c505d60a48cc70292026c2bd8df2829305240ba8db11ac2371c66083451af2055c1f38c511b4200ac16e8d0f1da634dc05881db1d990b766d082dc87cf33046d882391ac235e409483e71b3a019c028803b00c602846f0837d06f2376c3558ddc87cf082c78343459b8e061c6b08067047233045e982db013a314401585f31a1e3b4c69b815d0162076c1a28125099208141058d9d008a0f9c6ed823906da34b402e4345830e08e40288181097a12dc6f08de31e5e0f4c2ff861b037201742f684f506b60d1417483591bb917ce16d8187047202bc09582dd01f634dc13e843b1bc6057c796863c85bb2f540ed82dc899300ac49942dd825602bc015818700ce08e402880590bfe180474d8ebd0bd2188c7578ea703de07cc2d684c904160a6478741758292002c16e8175046a357c64f8187041207bc331865700d20764668865482eb17cc0ba8cbf0c2e03fc07e86379a163b4c69a4617805604a45e581d702ae01642ff8ef30b7a1a5430b8d0b1da634d405887131c02042a30bce850c27096414d4175846a061c0ba802b0bdd05d65c78637190a3b4c0eb8c910162184c0188ccb171e18dc64280fd1e2232d40228b8d0c2e01841ad8367199a10bc17980e5067e10d405c81748c2703f45f680588be708d402885f3197e312c3098ccf1a6a3afc00d8eea999f03e468580391dd5184e0ec861298870e9c03946138be632fc0948c4b02c632fc413814b00723c2c42b8205041a34cc6cc45f3988617cc0148613199e369a6e2ced31909184e2f98029030e058c11a80f91b8a2ffc6078209025200dc0f78c5f0cce10bc30980e500ee008c1cf833b06f602a26e2c029199f333c09481d90412061c11a81ef0cc6195c7868cd19d5e0b247914ccf83b2061c0ab8067046a018c0508379199e3c7c66645f3830e055c033823500a217bc5ff85f319223afc00d80ab087610f46688ccd07ba186c2f682eb199636a61be80628be7076411a81870bde03e464280390162019c028806306fa0de466585f3199935a613882c6988707646b48c429b4f2ffc60d80331da6303a621cc431da6324410481291e1535a66b480290c5a09c40c380671b4e089c77a88409ad318b4138818700ce08d42f78bff1886061c01c8d69196a369e1458857059219541028d329ad3066c1038227108117be09485ee9887058c77b814b104d17be104893285bb002c11a814905ba357c64f8d51030e08240f786630cce180c309809d184a075c015805d0e1a0fac0528d6885bb002c11a80510292019c3328d77013a312c0eb82dd1a6a10ec21e8dd51ba2057c2f742dd80ce05740528cbf0056374c62186b30bfe0dbc02e400b9ab2002c6d64149812a05246d88d611b8e314404b8d791b420b7404d8de09b4b00940da4da384d219f434c82cc9b4303fc07e8d0f1da634da16ec15705ba34dc7698d0f03b600b411c8f1900b20b24696cf2f0bfd0b760ed82dc893338c40da42dd81623ca20a4c095029236b46af8c4b00a208d40eb82dd1a163b4c69a815d0162025c6bb80fd0932374c7698d3503ae3ab401f80611d1a0d6c1b38dcf1db6374224cced31a6a357c0ae80670932310e1ea83d31bae17646ea449981fa1acc2ff8f2685bb357c033823500a202bc01680971aee055c09380ff1d6a17fc30086051de61acc311864f1d0a043406c817104b20a6c1ff84990d261b8c2304149813605220a6c2dd0529052662181d902920532669c25b175b0a74314c68b0e5d052604b8629188605245d64bed9e2e17fa0a4cbed1da6334c0a443e7885e039401080bb017206dc0bac4e70b4105265f68ed3007e3c441f38205029205d403e8d2d10ae34ce0d9855d1de1) (ReplayFast.packedGroup 6 0x333a6bbc485010e045c0a94d75866210c26b1c6bb0de5358639786f10a7d354638e87010a81351e2cd84ed09d6012417b833a9a871bc43344d37866213c2683c68f1cae38fa66cc1f91c79314624b8478984b1b4c347481f899e154a408c485072211da3e9c4870fa5201e37886b88fa7045c23c47c189a6009a3d8c06700d62f541ff86df0edb1b4c21046298c52177c408806b00ca1ec434886bf184a18a42f087d30bbe20443d886930c8e303c3b6868b0e5e019c03585b90b7616dc40387c1103e0e4408b8ba28ff71fec1354c4981ba10c23f5c4d309a2009a3d8c7eb0f6212a440348239c2e11923f5c7eb100e1ec641187210f61208e2dc85f68f6318a42ee88231c0a1ec462482c50f813126033806905421fee2c285b08fd71fec40f84110c52177c40885e10fa61704035806508ee11e41c887eb07da0eb436186bf0c921c7460785bb1a0d206620584768ff718a42db85df102217843e985c100ce01ac03487350e5e191c3788c0f0a821db42c782a10f821e5e08b8783882211e2314c8190c52204469b880709021fec37286950f06174462887968f0718a44088d37100e120425285970f0611da40cc7fb0dc219bc032806919b2207c2ae85611892206266cc7fb0dc21c0431488111a6e201c252806b00d214fc2b585da8f2f33643cb4d3b8b721cd269bc7fb0b72385a628c06700d20acc6284cd98ff61b84337806500d23362693c2b30ba122ce45982ce9a0f1f0408b876c999f092c1094ccb8cde1a423fdc6291022333c3fd880705e21e0e69387eb0c5220442528d2d0bb615142a787831046168c2e88d07199534d606a81349a0f019c03485bb1a0e2e82665c06700d6019439a85bd0c8e1b0434a83ad19960f8c3b684bf02c604ca3c1c5310f0534ce3618673042934b62b985da9a4f18a440884a50bb618a440884a51a4e34b423b4d278c52204425285db1a4e34b61c885729a4f18a440884a50bb611ec2b985970abe174415283f7016605ec25f4d1f8e021c72683c2a50f811fee314881100ce01ac5ea84470ff5333e033806b090212244038bd50ff532d6345863e989707e42aa4bed8d261b8c2324629989632d43148807199e1f4c66087c117da17442cb85a3104633d4607876d022e12a423c4cf58c8619243918ce38b7a15fc2d84bed80ca01a45f682b30c8a1e5c3378cd9842a067c3c14cbb8b7632ea668c2590d160a82314ccb5189618a43b685b900ce01ac66885d10b4e1cbc3fd8e5b17a933462dc806700d6334470b846699a3019c03485910e5e16f434586490542303c3e082b10fa518a62dc8cb51896019c0358e1717aa1fec2d385d10c52332e0338069056a314265accb519961db265acccf0fa6303c32286490d7e32d440385b90b79333e66082c10f81333639b8cae9997019c0358491090e124c3fd88070fd62f5465786bf0dc133062dd806700d232ee314829e996b32bc24287ea98a30a7c3e04c4b98a2312c65787eb0abe158c40f8c57103132be03580651835312e35f8caf103215746254caf8d8619cc032806918ae207c2b08c4998921e5a62bc06b00d22f82628c06b00ca1c1c38086c1184a157c625c81f0b6e1c72624c21503421e0a61ac7310b6130963f58c1b87da0eb2607c06700ca2f8a5f6c06700ca0ad43b68be382d604ca5f0c4c50a812f561ff846697a71afc32246af80a21abc7588e870c36003c0e04bc7803606c25c7c48508f92e36177836706970d2c499cee700b91c6e019804f0e161c6c752860a8e1704b403846658b4a06d232bc03103c60db402e463789aa154a2fac3a5006e17d2316c48d02a9188e773805a8c2f104423b44fd817a046a264c56707950bc62088481094611da0f3c0b70272046a0bac037074e01d2087c55d02e902ce08d811f018a11da005c00b0166043c04f8c4b014635dc07f80fd0c6e372a087c0b303ce188c0878d5101fe03f46b18ce31da6347a087c62303ce195c059800b014e043a14cc4dd1df5043e30b8239030e01440348665021e02d476980f71bea35fc6f98be317c20a0c21b815b07a610f42d0861f0c3637b426086671d620d941a684fd069207cc17882991c29043e11c818700a201a4087870b01fa34ec264862c8e1708e40c3805100d21c2c5c6462d8c3e0b643164665887608e40c3805100d2043c332861f0cce07bc1028b8f01fa24cc69d4b8f830e08e40348051171b187c33381ef040a35fc499c2d904a51aae27f85a08ccb1aac07e8d4507a21992355cd8d07a210e46c446658872350a30bc6ab0cca3bf430b470b9b1a0f4c6c746ab85b2199668880ff1afd185e30b8d2701fe336230bc0fb01fa33d2264cd4507a6351a0f3c6570472061c059800b0c4613246128c3503ce309405386168c7b12442e8461798ae31a411c8157030e01a416c8ed3183602c404c8bff025218f414b82c704e23a6475441e7986a055c60781e701f2185a32bc0b3099231243118d7501fe03f46db8f1b1a0d0d16358834885bf0be419d41e7981e049c61a40b38166002c16f834503ce372a2f9c3ff08c1079e0ed82d91abe079c6858ed31a6a05740588099197e00ac02c8ee30bfe09c477985f31e5a042a2f9c1290cad079e6af802d00b217fc77981e70be634d20f3c1e7052e3a1432bc0a31aed17ce01680590bfe3a94385434585be002c04f8c4a85bf))) (q (q (ReplayFast.packedGroup 6 0x1afc1d6477b80d60194034877b0aba15942b187ed0f1a16dc68f85410b1e1f2470682128f93092c3e48ecd200d1dee3bd806500d21fa42b3855f0f2a206c2db90090426092c3e88d1f0b6e019c03580690a82163c397868b0542403616087bea01316dc706477ba01a40242b385270ef540360348065034e0854805c66d1cae19cc134858b0b7940262938772a00f0b043dc469d8d3a0b32802c59d0a15400e267855d09d937ee6fd85548bd7153c2b9434b869617aa800c4a90f053ffe02280e69ffb0c547484ff18a4a3fc27fdc5250a3214bc5b54ff9899a141a7fbc5170a62265a7fac2af043239227f9cff1163a14c44ca4ff18a6614bc4e24fef8a2214942918b1e96332c7428b8b1888e303142384fed881611e27f5c4d9004d0e2617683a107113fa62a78eb49fcf031423a812291d702f475f48cf919e067c0d188ea919f233c0d388de9fcb07e4114417585d60f440ba860f1fc73ac41a44f9589f63e527f0c49302a93f4e0968fd29fbf123c2184fdd87fe107a6eecddd096912ee239811c897312e425d4fdb82b237427ecc1b109e13f5e1388dc49fab0b4c25a86f70d3d02b60ac80ad1d713f4e10680709f9312447e44fd184960b4a172c36d05c912ee25d85d09f9f04b403940d9806604ac06c4fcd8b3610c27e5c48f1f9310242184fb19f6231741b48c649f630d8c7d840f184e203c27e3c20d00e90b961b78df885c70b941714fc58d0a09ba7e1c59f08893f060eb82351f7f1acc6e885ff000a01627dec1870371300663483a518013eee1b38dee9afb36041b28d7c9f730dbc62a4fb78e4219f47954fb58d5a3ac471b861b001a3ae27d9c4cd09d93ec61af8c609a7334e407e8d7a9a9f0d846f44cad9f62353c0958cac9f6304b40938c9c9a4b349407d8cf29aeb10242478d749d270e442a94c1f8ace021c1e64c0382ba3a4a5fac7210cfa09a25f9cbf3180a2fc40948c0297e72fcc5fa812b183d2fce096812717e53ebe6f28c548697005c003834a9f570ad47d54de586ca0dac6f24fad8bfe1a9c1a44c938512324a797c5650ba1368e12b8da29a4319f434c8cd7849a0b4a60ecf2f04d1305e07c8c168e5b1cb407e80ff19ad1cb667780fb1a41070e39681c29823307407c8c109b5b0aec6d64fab890e045c0a74cdb81fa03fc66d46f59cae1bd2616cc2b03b230b26b8c1db03c635c27d4c4870ba13e9e60481db1a053e967828e3e9f47015c6174fa183ae074c6cd4f9f83723e7600b834e9f3715942794f99899a142a7cbc6050d5a0d941a4800900b53a2e74580f08bd717ac0e04f95847a0702792c3f11e4a1b226d4c03d1b513e4e1dc8f9185ea0e527c7c2370c3511c623881229f1b39e40e34e1d856a38727c5c45f02213e2602781610c3d3e1e20983010b413e162398e449f070cdc02284f081d305040744f8182fe0fdc25f4f7f857605443168f7d816e048a7bdc54b1ef30c041cb4f7782f63d8a7bac71d0e0214ea7b9c7010dc13dc6378867a9edf3dbc41c80d3125d3dbe06780d5115d3db636d81329ed70ac42e84f698812168271cc5e71c713d9e01c8062900f0c4c40384230b1a16442728f2f04d5201e36a86d90dfa1a144034f658b0616147854f63891a12fa7b0c41108ee3684222441d8b1a1074272421d843a043a7afc39107953d7626684ea9b3313b427580491b313d6e0378f598e3a1afc1d84f578e6e1c127aac56d098e14ea7a9c2bb0ace021c1164f51863e0cbc0134f4f8342091c10b4f4d808602227a5cc471b660d846da4f49899a3d1e1aa850a9c2b066c7934d418b5a131c70a4c938bca16d2647cd4119260e846474d4187460e946a04f459bba12c22c9c5931e871b5c20f4f4181ca054a79fcf311c7d0f2624983c89e7b160c61a4f3b8b761cd279cc5ab0b7630d279bccef19be04a463f4f358cfa38fa799c26b1e631a1439485b09e5f1bf43404f2d84ae033c1354f2b84ae09aa794cce7025231da6cecd9d0b793c9e7198ec29e470e1c29d4f1f8b761c5a78dc0d304d63c667828f109e2f034c7884f13870e1182788c3ff08413c3e13581090cf61a2c14e4f0d870e1502785c4211e0f09ac782c6850db13bfe205847c9dfb38cc1344efb80560162259c6f709653bde0f482a10a7a3bd63808690971b0f5c5c64ef3899a1682778cd1f0a793bae38e85fb0af93b862dd85f69d9b16ec7664edb84b2399a76cc41108f93286096812719411db63b687169da7363c20f4ecf882212a423f4ecd83d21cbc345829a9d93065c0cc85a09d6b0e5c1ce8ead890a1e0a753c06b07b21aca74ec2ab02350ede24583b70ba13a667148479085612e422c4e95831607f2748c4c509c93a361d183a119011cc63988e049d0b092c71346238c460d226fdc55b0abe0e526fac0a5012e321a499c3d106ca24cc1a642fd88720bf42ed84ff06b137b616d8f229bc7117c1c44de1808a03926eec6f70e69376e2af85549baf030c15484a90245375606181229ba3013c7484dcf8bbe176a6e5c4d70b41371e1198185040e07ba6e2c2ab058d370e15581fc9b63395c34d4dad8926021c0aa4da78bca1742074c0b70235038e074801b01c5368617d83589b3b192409a480784da163c2724343900e0eba19cc339003e0d0a6ccc2f50675364612b868504d1363e36b87349b1b0c541d74d89881610c26bcc06500d2) (ReplayFast.packedGroup 6 0x421e0368216a10b034c4184bf597ea3812839c2b5022e41ca7a0c07d1e8118d636c86350209420e0b182d2983b307427250818082022283fc1a720fb095c134507b862a1cd438b8bcb0d821be41d7820b1ff91af624382b50d793f167e285bca0f30ac46d3507780de0eba83ac56b0a0d41ce23c85978b2e17426c8cd910b7941c67068214a0df01bc39a86c1075d41b606a8c1ea0d7095c830506982d639927b2c23f0451307e7b28c1ea0cf0c5406a905aa0cb1644211506380da08ba830c19b04d1417e20c811908f1417634186850dae16f42c4842297a72f4c211505b9b1e109282cc2fb072d415e2b58f74a0ab047471e4bf584ae2fd27bac5b7098a3dd265accb50a8d414e29a851d138123060b581671181414606d8026a09f05a46ee4f639ec62442826c0230739312624783331891412e15b8da6a0930fbc25a4327891e0c9c06f8430853f041c14f50478046411600f80e4a0870324135504181a609aa2f1c5a30bc6174281fc413004d40f62f085daa07739a43094edb8b763b6a3b7c72f1aa2396c3b74e179c2e2f52180c30120730bd427550379d8a272a81ac3291eb940ce05e811c983f16c4390867d0da2307a818c591084140be2fc8f2aa05b05ac09b502b9b1e108a814c3ef1bb9409e72b826ea04b03dc222501581aa4052811c02704ca408620a85a0a03f0ffc5ea8e5d083d407606a80d3105d406e2cd80f5018d406607a9017882a031a80ac16b20273cac808cdb105a5403e00f81b4a01309441184da78b46369a731ce6305a1401e14f8e691d853c0e78186d89f6f3edc70248b3916638127f2c3351f9f06bc2784fc781aa16f46a886850b1e09aa7c7ce5704d53e2e72b8f2a9eff034c06a88369aa316dc6a84f6382d2223a7afc0d51aef1094782826e9a6705ac0984cf58322080a665c2030042046a5e5c5b71795307e2108bd38b2209aa5e5c4c51aa12e9606a8d9c974705ac6ee4ba1891a3dfa5bfc0651f1d208e2b08fe481b302bc06c4035806a3f1a40fc15f1f15206e2428f5e9013169c7b4470b80661c2a3f6c2b51aed1c7e015871e8d87121c361453f890614fa1c4c3cf07111f760198fce8fab124c60f4797890e1e5a3e1c4fb0c511e4e2ae881e8ef70e641cb840b05ea10c21a5c4fb06951dbe2c684668d87045c23d46bd822e19ce23c859f055d151e0338069053d115e0ff8025072d115672c826a827704ec22a86bd0d7e1b0c324845700ce01ac24b867308ca20243e1876f0a8e1dec033806507da1c743c98b7f01362e923e1c45700ce019409a80cf0ead1d561f684ae8d7b115c033806b092e19cc23288090fda1dea339c4570ef61af437044558ef601ac03280690ac215743aa85b908aa1e4440287dd034e0c5410a8673075d115609d87550faa115c035806908e62f2c22a82ab0f851f762ae856100ca01a43c888050fe2069c699881a8ce719cc361479388ae1dec08b84a50f8632bc3c947558276125c033806b10461cdc2ae813b08ae1dec03580650fb911563bd855d00ca01ac1d78457195e1e4c1d683eb10361d5422a87f90a46200240dc77b08ae32bc22387928d7b1afc65786bd0f251fb665785468fbb32bc1d78793094a201418a84470fe11f56033806b00d22e8c2a48ba08a8f12943c9413b8fba151c09d845700ce01a43f687d50f6e15842ae825917a6332c15047ed88ae1dec3e18caf0f261af42b0855d0fd91f0e36186bf0ce61f0a3f6c4570ef601ac0328caf075e1e4c22387550f761e3c407866f1af1151e3bd85cb0b7e019c0358065103615743f68547075e0eb41f183eb097e058c223875508aa1d9c4008cf50265151e40d85bf00d601a435f871d0bb615142a38bca97a70194034878b0fbe1f423f6c81b08ae1dec2df879307da1fb240dc4570ef61dbc3ea86bd0f26204e6578bd3181d1af622b877b088e1af43fe413b8b961e5c22b88130f2604ec40d4755862a1d5240dc45710261e4c033806b101216e439a86e317aa111c3fe413b8b9616fc033806b00ca01a440d83e3097e35842a28547197e04ec6af4d618b7e176a40dc5bf0fd9204e22b877b0b7e0fb465786bf10261fb62ed85470fd9204e40485b90e391fb6035806500d215146e9809b197d1f7622b877b0fba1e4c65786c30d7e19cc16087c3901e1fb42b087c2901f16ec38e47ed8e3a16ec3e1855d00ca01a43df87890fbf069c10a47dd88ae1dec223880f10261d542ae86bd8d7a11343ef46bd80d601941f5830d075a1af4369842501a61d5a3aac06b00ca11343ee83eb061a0eb435e86d3084a034c3aa47998fda1e542ae879890271dec0358065062a0ebc35e86bf0da6107c2c4871c901f1dec2e585bf00ce01ac03280690ffa15842ae878f0ff2069c10a86710c8e1b041d683e3097e058c0be81330ecd1fb62b2856110351e4e3bd85cb00d6019403488130ac215743c9880f034e085433686690ce2395c72d86c1075e0c1418a87f50fda10c4064826e8fdb019c03583fd0816119c40147c982fa3d8a29fc1171fd9115e3bd87c90b7e01ac034845718ae14fc2a0856b0b1a176c3f684970b6e1c7470d86bf100a32bc252880e8fdb16fc2ed84970b6e159438e8e1b0d7e1e4465784a50f251f6621c850688af16dc68f445588ae11543ee83150fb11f262db806b00d23584035806500d2383410985790e3a)) (q (ReplayFast.packedGroup 6 0x18ea18cd11b0e2e395c51082c521fd067682882c5168e282c59383ed14bd006600c819c862f06142f6866303d906760ce82c5062e16dc79e87350dae1cc421080d310e50c5e5328a1104ae338c3428269033e26da0ced051167a280c38b8e57058a294c12b8269033e269200cc5f1062e00641ff85b906b60ad416287350e2e1cc487c86d70dc6395c39183050842032406680d7033a0c640839133034a0954883431987fe38242d88e0321da29d20cec305056a13844e7819d020e44cc8798e02833b1e943d38bd505da0c6435285e9033a380a0d2c2b51c9100662dc905100320b140d283870b721cbc3788c350b0244e429d84cd06aa41d20d2ca0914b6095c38b8e57212e09a200cc01920a216e44fd87171cae0694523825704d2067c4ce41a5a0a216e44fd85f70d320afc563824b114602be0b682d2803341442dc835b024a138414b87f50fe628145a28b23070e1cd438b86c10dc6395c1628a5504ae16ac1358269034a067400c858d080a101c6a885e904161a9418d83ae803316e470d86fb1c12057c26580af00310c5e16285f1062d10061ff8387061a0fa420f83a9070b1afc36a4317824a189c3998317223617dc39a85bd0de61b0436b86850e4e2c3c5338b61101620345098b2f061a0fa476984251bba12bc1d484010806035c0ad838509421e8437547278b7a1a1439a86e30dae049439383ff052e108487c80cd01ae0c341848a450fc61f844fc8b211c36382424d810b0c761e862f6819d20f91c9e1ff85bd0d0a2cdc528825721f235041828b35099a43cc83e431794720c5c39387211c0a445c51d8735061a1b5c79e841e862f28e41ff85b9052e1c9c87c87350b7a1cc43908317061a0c2436b86e30d0a1e8c3d08a43139a10847048e1b019a126c085863b1c063d0e0ce85ec947328e45968a49149716dc3984a398b721cc42978a368e672d547a18b550e65189e8288a4b14722c145058b2707d2297a06cc5bd0d0a399c134819d04161dbc057862701b1297e59f8b3d0e6a2c9c5a883870d820eb40368a5d04ae16f43428ddd02c641f488f820b01921dbc083814a94732cf4398852f1471292e59e8b470e62295200cc10b1d3e0062399c7350dae1cc45258a3d0e66297a724d1331c9213c487dc5cb22393f66598912d16ae38245b44f4396622c5c5b4830d22193bce1ff8e088e4f1b442fb85b90b1216dc393841e96ab16e42db8b5498db1694779453599c61a14134858b0b0a30d228ec5350a3a147c4c74727965a0c3458645f18be21b6625487968be3158c2f883291fb244d436c84ea8be3124c2f89001226a0ad4899856318da13b22f8c117226a44dc19185f10db3166c89145f1822e44dc16283050be21b6488d87171cae3b4c87c85911372442c50946d9822e158c89a9137058a17c418285a509da066c0d88e3107fa107c36c86d70d0a1c9c70145f1a26a44142f0856320a21694276819b0362062471885d507fa14247a18b3d227244ec134867b0be243ec2638535960214d44d54b3d8b7216dc59e513b84ae14c44af51398b5616a452c5137822e44d42b184eb09e6134c0d851358926158c00f8083066a4452899c59d09a6430a898c0e5224944be12382cc9e87297456b89af1e86282a896cb5707fe2d1a73bc0a51ced3f66012801f09a23f62895c15500da3d62894c3ed2119449e263856d0a79449615a911ca0a3414419b83250812448e87382b52242009c08990c2a21b44345ab512184c609940135051a2261244204843101ba032422585a5223e095482885a0a23f09ac88f8e570afe1c5a88fc26b1e66446c719511d829e025c0a9511b8b7216dc5b051198b7216dc56e51178b7216dc5324ce38e52338a88ac39d0795444e254853ea2230bd41cb510f87da1cf2873c5a521cd4436598910d162d410e1fe85912085443638e83870d7e0fae1f583a8a0a312442cd84d309a24144218510b833e09a2884c1071c11441e83084eea06b158c81a51058b4a158c70e5043a08610c2881d06109e1440671881b0a1ff29e44e590fd833e41f287dcb3d16a2296c2dc8730a1f316e485050f78d320b4a87ac16b21a604da879c19b09dd43c61f6806f075929d62d485ab14e943be35082cca1db066c875c4cd09dd43a62dc8e84a1cf098c26985a0a1cb083413750e385ea0e6a870c5dd0bb5437e12581a71b453e3e7c7857f0b163cca86ec1a71b21436e0b584b0a1b305a409850d78c86192472b85bd21ab162c13650d38c86192472b85bd0b1609aa85dc1a7217543460d381a312a9433e0d390b4a19b13642d050cb834e43260d1895aa18f015c08250c586660f32861c1ff055d43060d38952a17f097440450bd84ae42ee38b90b59cae1be413690b509c9115612b80cf08aa04d285cc06f17c53e3e61a87170b0a3e3a85bc0f71ec126ee0cf89baa16b0c140648430a167120c20590b18092011421850af848e389a856ce5720f9420e11f90829e87091c6d146ff9e861bfa4a5c1a70346252a73bc4931ced42ae0698420a1530c5476950a780920cfa852c10703ca0aba851c5a9186942861ff8ed2a13f034c60f509d83ca08ba84dc315205542660f28be09e0f3c1c2125097833e26b284ac2a52001424e0b182cea123095c2d685f0a11f3b2c4d747c189e613b419a87c0a11b05b46ee508b833613b2844c4750b41) (ReplayFast.packedGroup 6 0x231c1628a6887770b044aa82d100320eec4e68c1f01a6219a4e6c95500320b4436c87f7058a1cc429a819f12c90eee5038b4b0b6e2b4c12583ba92ab0b4406c8019169a006406c8b6d0b6e1cd436b86d916ba21de78b88c88f4b3b1c1f842d18a46036436c911b058a0b444e987171cae432483e42d181b2255416282b50db20b0488d89cf05a22bb486f8a7885a30ffc4e6824b0f4a17dc38b871d10ee1b5c34c8e570cde0b440b189db0842107c06484e3210e3f824edd07f14a1273e7428ade8d471a8c30549cd8a4e26324aac5230db22cf406c8a0b034e1c5c72b907d058a297245ec1e51bfd036616288bd01b2006453488bd01b2231e00c8a1516c616dc38b8e57137641f245ec2c10db2036445e8ae3142e2d5474248778b6e21da45ec0d9058a22f42db871708a2395c292907f147922f62938954915f095c82048a783464302452c1a72159228e083814e90ef0e1c83d487387da37721ddc3bb115d21a606987398e2e399c3699030815f092c05745f18bee1a647e843ad860a1392188c4c50a790366160845101b20b1400c873906220eb44348a1b13e6219c2db85f090d3092c43483ef21d222e44518b5a90d32c2444d85b9077705b473143ad88960eb429283ba90bf16e42db8a10877727b44f7885d0fe627321d6c1a7049614941d685b90b6e2c321d6c7170bee395c34c907d05a605b443743118bba168c70e8493056a045c188859f04aa2e3c1dd815102a6058c06483ad059d1ce622882c500321b6439c8adb111e28c412b8f1b10bd1ce688c8739034e1c5c72b826904ae1494515480782da3f523fbc5b90b6e2d6a39cc9d90a4a278a2f8c3ef2119126e73683ad9b6209aa18dc67d0c610c4624982b521860abc00e80211d92102c7a043079ee614ea06cc2c101b106960d38efc81b30064162831b01b2286c53881a50b721b645ad41a58e2e395c83e819f1385036618d880708a2006416285b70e72217c2f883e9211a03640d288b881b316dc1f4908d0e6a1b04397838709360ea41d6806706220c1c22585b7140e1fdc52b825701b1217e2258ad28e7327cc4e78a3e86371144162831b0e72217c43988690b0e162c463830f10ee00642ee85a3056a22f243bca11034e3072434c2c510d121ce162885f0db22b7242fc5b910be21a638b8e5710e60fa4846886920fe21da439c9ff20fe293a42fc9e721ba28ca39cc8a70b721b64586431b900e114400c82c50b6e1ce418d887310be0fa41878717211a1be474881a7034a218a439c5b70e6a1c5c3608e570df2276c1f4830f07523a441c181a713ba277c24881171dfd14fe6b183a88637006422888070e7213142db82c510e61c5c72b88a5022e1c5c15a831b0922102c29f847d092e0e5c0128f45218605b412a90cf10b9229651d907f13dd0c6e18d8afa90e72aec55c89d91456121c20581a721791ce62db82c510e6229442f83e9061e0e1c39c485f8b6e1c5c72b885f140b17dc501c6991cd9229643985b7058a1c5c72b88a5070e3dd42b590e1092e16dc7a2816d08962252439c2c510e616dc39a87170d82395c4ed83e9061e27f61c383a893b7276c83f8a2c90e713142db82b515722adc4ec8a2b0922069c12b871710e6167c85a480788a20b1440349cf8e2e395c83e819f132917c652689fd0be21c5a463c6d9165922f624385690ba1229e52190dd13ed22964f5907f146d205618990f8900f106c00c831b100e20544e78b0916b622e459583e9114716dc84648158b72205445188a508020fa484688c6914b226c3f98a3e9147229c3f98a4c902b2b2c55f840115cd201e45189cf102a2c3445e8a1101a6069c40348158b6e229450183e9211a218c0d38814940728ec4d08896914b22944d08a48939f223488c8a2f1343034c06b48a38b720ffc85485b90e6a1c5c36b8e571e2e217a439c3870b721cbc5e590a5093521c61c383151fba407c36a81070e02426415745f19342395c87e431b856a045c243831b0be211f48618265072e411488e485f914e217c83f88708937396c378849a904316dc40ace351ff917c600e80210be1202e0a781510feb00fc07247f384ae3c6a3f0c0d31e0d1f66275804903611e962db87348f4713343ec47a18ad6125c87047338a6225721a8c24d13b10c0e209835106051c9e125824913051bee20985a08d4b396c0838ef28c4f092c77545f181ca44722f6c30d07d239ac7ee45e98dbe1b4c7ee40198582006218dc117090e0ad418d44cb849a254a257c04302a5126e1c38e0908ca163424b853b0ad6438200cc019058a115e1458e4e880f3d44275440584aa4182201c32f09dd0c6e2cf84192186007489843098612278412689548613092c184431981a6399a184c249130906962fb86f3022e121c15a84af092e19cc22b847a833b10442d040198db20062066c5b70bed00662f88019019a446c50987171cae0b14533907d0217067c4dc40d784ae399a066c19d07fe446c39a86d721f2108406480d3019a035c18c831b058a21ac88d87350dc60ffc18281a50e2e395c15a8125052e21e46a084031c120c2470d810700ce126c085863b080a43ec7ae440590421e82201cb35099a441a0d2c25504ae06948848a5086370c141ff905122361c5c72b87350dc6049414b8b31102e205450c8fd90612386c083815f034a042c12a82691e86)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc05d8478a1bb12442184cf3825a326a1a5c3df0695338667081df03aa36ba670cd9b03b236523b7c5b70edd32a66418cf30252338264dcca9024e326a867c12b1a99430686490c1138a14444e450c98a62148c28b89c0a183149c28d8b6aa11b00bc84650bd83c6018285dcadd01bd42d60eb8658a15b39e40e450a9805601c2086c62501bd02c6058810ca14b0ae40a850a1855602ca84cc45b0239425e76481fc8cf319e41274ebb9d760162846c1dd00b1421e015805a99ab01bc4354c0984b60a725e3ccd5178e302264cc06900ce326226bc4e709ad286e0128023143541ee0348233040e3a0283ac03b036a06c4830c56509d5415e0c881c69c8300e47205051807203920dcc011002e06e2822cf7908fa44442774fd38aba3f4a820c391171d40e624084a508f140c672c8e74a023120c80044d7809206da1abc4d706ae142a7bcc59b1ef211f2804c5db09520e527fec55f1b4d3fb61c984769fd7012456d4a2d895228b27f2c5bb209d3f661eb82ef069112ee10081fd0332154a170c0bd09750b5e17082d70ba1335607f80fd19a93f4e26785549ed33da434c4fc189063fb27dcc2c305213ed62b28f5c9f43181402d4f9789aa312a7b9ce5902613dc62a783969ed31a347a04f4381aa3caa7a0c25905393bfe2488e509dfb104425484449dd716741434ecd84b609ca625c56118953aae0198fd29d330f447cb40ad81f202b2504c087141121c624388708f93179c3e44e918ace3f9269bc5631a6d208e15988229037157c40d49e7890e279a5adc56516b535062db8d409cd7013c7554e5586f63a621e3c04f1f690f161e385cb0789394e1b5803100b5196632c860500b2001c0e0462381fa3e5c1b28e3701de005400286229c93019c6014e35a02238fa70dc5f70e2e1a6472b90e505a5358e2ef84811ac5382606a8e3e9c0739d46e5ce591c7d35b60678f329ac7129425f4d5180f64022671c03d00c5310e2aa8e130a1d307607a8286982f29248104c1589a20c942754bc781fe03e460a4bb98c7218025d0c2b902fa18b25b1c3ff084529d62488a75004d2d6e26981ad09d92d560aa8151016e3782108c1e904211cb63968c2f182e302a5a5c1e914be3dc429e4b4586620f3259ec325081a10c259bc40918912cb60f28612965729240ce49e7822a279a527c4cf09da293c591c04909d52b9e01b8c428fb316740c687d895c702f407b4add80422f1a56dc2f5004d2b4e17f83948e3317e4134445d8d1a1c6422e829c959735f46174ac7890e106408a839708f929d606d8113224929c64cd89bf07d2268a535ca490b4107460e88c3d1f423652534c2591d992996123820e94bf067c7614a5b86c63ee2529c4331c61293e26785591da213b2524c25f1491293621b85a0945b104450341d183a228b2524c261004d28fe0288fc0947b05b451cc3e9096907460ee81d1188d28ce7a88a31882a09842d04a2f810e0f22516cdaf1f42313250dc26705f1285e02380e48c4b02e43124a11851616d24eec9dd1b5e076c6264a0989261322503c48708ed258e535851b12c527fe4df81bd16cd27ce03d815093db05ec03d8ba093cf106423c49dd83b2078c62346738576133c2b081f90aaa277408b84870bb219ca4eec4cf0ac207e42ac89dd20720e524eec4cf0ac207e42ac82bb010e124c7f28f53071e08bc0d680a3004e044c0a84955891a197a463c2bb00f609441164875882e0e5a438c11708f91e5e00c84470f2d217e262853a8f2f148c3cb47f7862a1fda3cbc7970b32006424682b510be15a432f485f80320ad41548e54904315ac76e4815894a1f4a3cbc01910be21d43cb88c72236205459b8b61062a428240ac85f10ea231c00c844d00321e5c15a882110e2205457c48219426208459748c790be21d400c8b51164e1e5c59f88a7870e415c76e479789461e5a43ac019091a0ad42b485e290bf006425383f705a11fde1898af885a3177c7bb40d99ee6382200cc85f0032231c43a885f00320b4488987f701b22db4162873114e121d616082c50032229c42f85b70bee1a643988a311cda21d2453c2c10032217c06c82d10b6e2ba44648449211a0fbc58e485f914e279c4ee86d904ba0954671868504d2069c42f895493bb279c06c8a21114e0b44248859f13ba446c1d649dd93ce036451081a705a21244453825d04c6167c00c82b5022e11f416089dd01ba0a3c0db8bb90759279e29182d1114e09542cf89e701b20b44224852513f1279e24884c50b6e42ea4eec4910862054c1dc877a914f0b4424888a72226279c5aa89dd142d279e16889ed114e279c294844913e127b645380d91432279e2db82d10922277620483ac93b716844e8c4d71fd5273e190843092ab1cc44e848a78a460b0445343ad834e0eb438b48a785a2229c2dc849101b2102438b85bd0d420eb40d389e91cda21aa1d6c6f91cae09bc13480c90b1e0eb421848a785a203644538955137211242968b0e914f273c162801903660b4424880d9051a102489284310892045c6d48b0f137222fc45380571879273e16889cf2226229a4e7c0d905a20a5400c81b30b4e0ad44e790c3055e06647b449cf8272045c6b68adf02da22fa4aac2b512a9273603683ae92ab045c8618117004a121c208847d1ca60e5a410c1a710410eee2098dca85a30b4400c83bb118f) (ReplayFast.packedGroup 6 0x31c404880ab014e027c0518c8717e231d407e815901da39ac71b80030c0a464a1a5c3d5191614140e440c19f3a3e52028c1ab00a2322c8cc881f18f202f46398067012213ec1ef80c118ea055c3578f9e818302746fa917906962fc2028c81f18f2014405e8c7300ce030405f809100462dec2ec85a11912057c7f48c8507b2117c3768ee8a333207c8be8c789fd3152c7f45197887632228bec1d903b631f47fac09f17e13fa61ce8397090a11e25dcc54b0b41207e8bb82a2812302448b98091054700840e340918156008c00d8c79047a08d411c8c8b18fa31ec8be8c870146027c63a8bf11fd20a5c89082ab054631cc8cb8ff518ee17642b9802f03a63224256809101821064638839d01fa321476b8bb9103d024627a809116f616843558c8306ca2e347928c85073e3dea8cbcc79047231ec7f48023003608f4645802116f615348114fe998f208d463e823918f608f4645802116f6080c0fe854d04a228c41634eb58a9a1682356c3d3092e2dec4758ebf18e602fc20a843d190616841b28eb5190a117c7ec86ad0ddb1bb42504eb59d7e008c13e88eb1fd231f416c8eb521c20a4a75ac54b1d693fa611b823319163fa463d43d587aa46560538c86a3270dbc02d519183ae01728c7c3f1073e39148c6c45b0939462e2bb8c8a878f0f1c1a451898872320a8c3c35d0291461671b80eea3073b241015157a2e6071a6b8c1e118ed24ce1ef83e119061c9621c8c88835710f464141938476322c1198c7d0356064a329d05718f5070e2bb8c7c801f003400781c2835706ac5f884438142027c8bd8c86835706140cd8505190613d4017836703c201745c685ff0c02321475e84430ca631f41038dc7035614dc8ab857b05ea321c1d983968887029c643844307a20f5464185051915110e0538c87005e13d422189331905110e0518c75009a01a42828c8b04761c943598c7102b6110a0c9c09f17e2028c63a80a7190e460c63c81931ae207220c9c09f17e2029c64380a318ea460c63c91851906064c0e45185814631d404f8bf1014e188c6434193813e2fc40538c87014631d48c1819318f135c65bd83d107a6320c6b88c88a30701a411c81d30e4a3e9e1e983d50cf33e9c64441f181fa03dc63841ed8466081c33c81f103d946061bb8c86a2ff140c2d041c198fe3a8463b4013802607028bec235014e31f213fcc7f04fe31e20cacc890af23e9a0c9cb7b032a064c746517b8af631f28bcc365013a2fc28bbc27f18fd45d673e8c76a2e709ec63f4fbd80d23ef28b8cc7b1b8a31ca8b7c23d03ae0d941a5516d87a20284643516b88e6390a221c4431911450e0ee8c76a26717646fa857919153e9e2ec8c8a9e6f0aec03d8154955316dc5544eed881244ca64dcc9b1e6d3a3621a85a09ae310fc73c4d6b977e2eec1d38b8091cf2b5c06a891490c3218406780d311cd218643080d510512aa62dc85bb155134e669c8c529a333a3468c4d2f9a5e346c1d28c869a5f0e9c1d08c848c3b169430e4cb78b460a545c440e7807e039a622c0430b4a169c6224c4f808e039a622c2f5228530f62d285a7003a3bb2616c5a3052a2e6a609c84d01aa209a5fcc5a3052a2dda00acdd1078e00541a441d597f2076c0ea8c3c97f336540f08c4697ef45542d04bc79076034c498471b980e30b45e381db03c634bc38d8cb6978f2f1c0ec8c130e362fda5e3cbc7189e2fe4096883a985b35c46164c2b9a063112614cc2b1ad6076c6144c2b83c207546154d938b420a9c2ac4d039a0605b40b488d49a0726140b388dc988b2144423816b104d301e6038fa69877030c08d4c079a0607646034c39988a364c61c8c451b2630ea8b4c94b130d31160ef81e103aa311261cc1d91871404e0679012a0cb03548328e66a2cf05ac73a5165890e3b628b1c3ed0969458606a8e66a2bf033c7c74f2984b23c6a183c387060e1182711c27718d9340e0ed81e31a0533f6105820919f935262b38e2285cb0d9c1724cdd9e523372652cca51a9204ac673515d836a089a165c1670595364e0ed81e303c2364a731c5bb02d6398a656c60f1d623f62654ccad1951313e62784f91889456e0cd8d90a2b339f47d9515798ee138c640511789aa445a3e0c5630f814556012802304cd454e2b184eaa2a3133488f4fcd891e0cc47e68d36a29f008c20b811b171d431603f82b30ace08bc11881f5014e4314013514d804607e4132810f1c7a04641ca4fcf8aca0cdc7e7514b83f20acc7778822a293134c0d68d36a28f16dc61a4ebb8952176a0bbcebb02ed434646183ed11513b9e82b85089b4b3b9c1a64a158092369419f49bba1a226ec50a51458346238a8a1c3b9068145060518230a27f250406a8b46a27b069c464513b81a624d289cc355226f16942d190c0a26711142248358854309640f482a0a26313542aa512d89aa3d962b885549c03380416681e51ec944962dd8e26a247169c15d863ca23f415c287511983ea38f288bc5710a0d226644c88c30a622142889c5651cf5226622888990a662142888c5b90e2d44362b284ec8f471e8c8704c17982e009a884c57121c1441e1c886c2a1ff15c428450fb88222b4a2d9c1bd1d9905362d9814c82e712b40b94679a11a077433c50f38a46250a867c5a709061742844c5cb0b9e08b2679d089055d326e67990cf193543b62b184f2a1cb)) (q (ReplayFast.packedGroup 6 0xf6433c400598ea03b463c800918e2110c5f880fd01e602a463e808f00060654641805903560014640837109ea461485a40ed811e45d40048c7108862fc407e80f318fa023c84685ff1d7a07b40768c7a83db03cc63e808f0006065464181cf231506160798c7d0006110c5f88185228503ce00180a71f4e321a047c00304e2023c63c8fa7001231c42218bf1190e37d40538c750e2631f2047c271011e0024638844317e203cc63b8fa7190e37d40538c7518fa03f4745908c837f0f4c39240f3832a320c0c480f3039106561ef83dd0cf106160c4844317e207240c281e318f9061605383d5190e322c1e885051905000e0ca8c79000600368b9844317e239f46b84003832a31e40048c7108862fc400180fd18fe31d413d8f1c80070024638800d06f200340048c7102c232240ca8c79000606fc8998c7c81db06140f6400d832a31e4001800918e2110c5f8804d1cfe00140178e6b18ee09c473e4003801231c42218bf1000e2dec034806b00ce022c001800d18f63214639805903220aac74e85ff1b8633d40918ea50ac211b40768f3705ae35a20cac00918e2110c5f8819501fa31d40edcdf5014645ea0cac00918e2110c5f8804d16fa065416481f10bfe18140ed864f18ea056475b86b300ce36720f8d17d08862fc402c827f000607ca0edc2db18fd06560ed8c7d22fa07c40f9800918e2056463a81951be909fe0048c7102b231d46fa81611912110c5f8806122f246220f9c1db18fa00246388443147e2fc20f8c00918e2110c5f8806900ce022c63d8c731fae181a0edd17d001231c42218bf1014631d40ac860718fe09c416c81bf00d2019c8b841bf801231c40518c7502b2110c5f8804d1f7d06ae2218bf10062110c5f88007076a01646fa81f081830864129400996f6002463c84371cf2071c13f800988862fc40ed8009014631d40538c8708862fc421e843b190632241e8815b01821ab463f4009835600242ff8c7d069e31e411a84f9087607cc6444009800e03dc63e834f18f209c48cb823508862fc40eb83dd0182056c63a8df522f20a8c0df8009068a19721a7c00722ee03da0f9c3dd0d4e110c5f8804d069a0d3c1b280111bea07cc359419582c206521dac03106d601721bcc15918e9030627c80c08697415c73e822e85470d9402e41f183e231d20f9c15b18e9070e26784f0830f03dc13c8a4c82231584118409182b63a9a028c0a70385003e2ec8c8907ba320c1ec8c8518ea2fc407e837707f60ecc640836d1091001e5bd8023000e320c0078c730186031402883df07ba0f5c6458c89190a11cc5dc839c80a301446458187022101460038c8300a231c40488c7d014e321c0f98c750c463fd20f9c091014631f2048c00719060a8c63c84fb00a231c404881d90182056463a809d014a2fc48b78c86837340f46e2418780a2001c24b800f18e60314222415d8a9e080a060c6af03720d3a007c00f00a231c403380071906024404f80a3014e2fc463a8c8701fa0f44601400f80a231c40ae809100ce013c1a586210d2e1864330800f18fe09c40608c8b0bb232241bc8c7b054631e40c3805118e20304645815d0122008c5bd85d50942127c22d845f190a0e741ca85370a8a07cc14b82c705b60b5463a85d1095a0ed4643437980a231c40608c8b0bb232240ae809100ce013c1a586210d2e008c250845b08be32142a7839c86970304645800719060f74088c5d91911003e63e82a318f2001c641805118e2003c1e8916d1bea2fc43898c748183001c64183df054631e427d805118e20574033804f0122187c3108e870d62044463e81d9018104460288c71054631e463f800719060f7c0ae809100ce013c31086b10c3e1bbc30c8639069613ec055802305b20b1c14b856f022214dc22d809f17e2029c643839d1dbe32121a5c00719060f7c0288c7102ba019c04880ab04e23aa2151c02122ad003e0288c7100ce057405580911d51001e0288c711f2a0a8c63c837917e2076c011801b00a2001c048800f09ea0d2c1388c7f0c5e31f416c82c722423ef463d8dc5202d18be0288c7118fe0de45f8800f09ea024405581d70c5e0b6c63a80fd1b821962317c00f231613fc00382710046006c0108b7b0c5d0a8e003827105450de600783550036018a1a5c34b17e2028421c8c8707a632221a5c00f000e09c40288c710046006c0108b7b06f20d2c07e893318fe31d464584ff05b618be81182c686f3001c1388021038e076c63c434b811e003c27a805118e202440558eb91c6e196463c80f38a0a24cc645400f80460d648c0872500460d640288c7102c20f4c007837917e1003e011835906b6014463880910156003c75c8dd11c6e000c7d0400f800e014463880fd18fe37b463a4007801e321c00380a117e1001e1a58c7d001e008c003841506b2014463880ab087232240b080f31c6e18bc07e8df518e918be27a805118e202445bd90b518f245fc28280c3191631cc1f08e4886974654007c7250046001c1ac84f5082a0144638809101562dec0b083d31d52019c0078c7318f2030c8bf4007903e38dc302837917e2001c63c834b18fa0dcc32b8c80869700841a586ec800f0de45f8881f1c6e18143178e8706b602440ed800700b906fe0eb9191000f001c0df481f80a231c440f8f9582c21c9240fc05118e202ac07946ed80a2) (ReplayFast.packedGroup 6 0x3a2c45985bb214605b415d88b30b7620b406485af03a613f42e78459081210c459e8d75066e249c26688f31012292447b4927a252249a479c5cf081210c419b8b3d05760adc0e9818109fa0acc2e484cd052a338c404872d190e10ec21e8d4d1b06117c6bf8e5514d62b2c4794ded857637b4745ce87116616ec41680c901aa033c2918e8b0b763a4e1f78ba29d17173c44d889510de2cf42048431066e292463690a311393a1e0e9889903a60aec067852f123922ce15982bb1166112429788ff019e21f2459c2b3057622cc06a853111a522ce159853112e120b615b82b305763ce443d81d31d0e2414416816d11653a1e15b82b305763ce443d81d3019e22040b588b290f723f4067887a9cdf3cd434c4e6b88a223fa567c5231fe5240e2ce901a8ddf042434dc0d50ddd101e5ad84068c5f070406a88aa83a72b3c223844d089e13f415981d30d36035460f8903117e18bc443490381aa307c27e82b302ce240c5878aab1c7e1a0c3198e2f820a015c4dc490382ce0354480cf031e211fee71f816720611a6e34d88b50a5e225234dc167019e1a6c5508e03167d1a6e16786990d3619f439187fa83a7113c15d844d088e13f415981d3126a14bc48c41d38956240449e88351206074c0698f3e920338bc48089069c5f39247178d5a9c933e947884e2f983e034c6f6c52f10612b3e223844f09fa0aec15982b7040a2b3c4858915213e20ba567c4471bda41b4567888b14fa033c6fac2591e1d37b6223844f15be2b5c6ad8e2d0c5f3c44084862e9b8338fc0b38f729ab7356c067913a9ab722d406a883e9aab16ec7324ac995920c3455e4d4b90fe1ce218cc2590631347660281e319d930860b58f4489fb0aec15984fc8e27356c6a58d551a3a1c4c61044fd8822173c2e485c309523aec8008d3f08ee13f42a58dc108891bbe6e586ee9bc703544174901983e21fe43f890101a620b243fc0d5019e21fa6e8c16b01aa40ba6e1cf8b0c85370627f85729b3b20c46b8c90902da24726b4cf7b08ed3546782826c9a7f10448008c3b0b4133d664c8f60843b133c2e684ed1b32087264cc43b09fa1e0a628c10718a1322e20884a91d76404440c84fd088a3d842b89058991316642cf9182990f030c09046af89aa1aba51fc63d147d32161c6914e99070ae46a8479789c21e5a5f8c36f17e132061e8918698ff14142b949cf891e273a63ec4d521fd135e0c784d698f700ac02e4c71891631c240cc483103131e609c811c87cb15741f24c7780ca326222ec5bb08b905d61ae817498eb097c8664c73890e41ca294c52920a531c62f38f8098bf01147374c25841242a2601c18b016a011401381fd1c8e0a9c0c94bf1805e078402e4bc78a9e391a5dccfaf1bdd2df60b58fd4947f28fc00c4b7b895240044758f60963312148004a3f8ace387251cc17905cd16ce2d685b2945f45647cc49c18cde085a4cbc48b0cbd24ce1ff8f1108c6228e06488a2903f159c693472b8b4a3cba392c0d508491bbe06a81308ddb12142b1838d06460f2a358c06f1c1a085a357c5710c6e156c2b08e128d5b02fc1334679885e128232ec2b5022e430a32cd0ad050d194e6b98d3101fa311a06cc38701b214ea31ec55f1c39070e2ae81c28c7312a420888108c5f30947a0462387a2188a310c15902e1187e06780d31215181e19490ec8adf31841d18c5e8a7f323c69f44a1808e411c19f4471978e035406788b0878b0f34242839d078911b61ec8de288870a8c1e88fac8807054401f814e87e707a489343d7817640fa1eac1f9229a19cc82a43798a7a3bd414d411d816e04721a7c31b1c7d0d162ac8f93045d0cce19985110a322652199c9970a4a2702004cffb00110b5e1f4853f147109fe2af8e92847b00940fe4239855611c211ac03b00c508663f584ee83e715840fc82b3045d07c61998fde83db133420141db82ce033c71a41d782ce39920e9c531136214c429784a703a60fe44c841d38bbe3ddc22385830afe113444b8afb123603443b641cf8046007c06f41c181a6033c49541bf94320fb450041ab87e638ba0cacd3d1a2603ec62c419389b61bea0c8c0d51f4a10920c2c06f20e103ce10780f19df209a2077c56509e103b68019044815338cc87e408f8ac207e42ac4051804e13740fd801387221952007c2b50b4e18f2006c567145d00267f78b18800f010c56d40058abe18da001c00504e2003c63c800918e2000c73e8c770326194a002c00f18f20024638844317e2076c63a80fd0006001c0068c7d0466001463d8c8303220d9c85e80130bfe1cac639400d801e31e4001800918e2003463d8193038100360078c79001a0024638844317e2076c63a80fd000e06440098c731dc600a40178c77043206c2009c2ab1d3a370c09184871e6d003e63f8003046a31f416c823d1916003c2ea8a110519003e0048c7108862fc40ed8c7501fa003c63b8ed70bfe3a94001808d01e1003e001823518fa0b6411c80c118f50036001844317e2003463c82350472074c63e8c7b18ee31fc16c80c0800b000c1198c7b046e322c11a8c7922e6073a001c003032a320c0078005037e37d2007c0f318fa110c5f881d7030a31e2002c003088603cc054808f190a31d40ca8c83001231c45f880ed18f200142ff8ea51d36004c1fc8051001e322a009cda109ea004c077408f87b6))) (q (q (ReplayFast.packedGroup 6 0xaec15981d30a5608841a7803702ca241c2dd8259093e24d44a087350dee13f44a28449124a399c0648d75107e28f449444fd928e11242898924893f00dc15d852b02ca08844a3849f128a1454471449f806e0acc15d852b02ca241c2dd8e15006e14ac15d816509fa24f42e684f306370c1487c416583a614ac27e8037069e0acc0b28aaf10f6033c46141658a5613f401b834f056605ac0b2849f063634844dc449f869e059406a816b12010c6e7048aaa82cb0d3c0b581d30a560aec01b822105660adc2e48165063625f40c08887052a033c677852104d61a0c31990c7093d1486443897d0812095412b8a290cb239046178057093f112454a431b806e0d3c29584fd063626e445f81db849a076a18dc34f021205ac4934165869e05ac29584fd006e0acc59f8aa10212249a01bc34f04420acc225803702ca0c6c24f852d08a222c44268521112914b60b586ef093e211444284510a4221f224fc5b9093e21a454e897108a21484544449f819e222a231c0d51e150c6e0b2803705760acc225834f06360d6c41982b305760d3c110844b006e0594231831b093e148441d449f82da015c78b80d30c69118e46988271e52236218dc31b08c63c6c12c8e6a88c7114448c431b88a220c20b2c4fd057608840b2893b11b61484228891a82cb00dc159844b09fa059454c845111562bec18d89a482cb00dc1a784fd0566088406a845102ca118c481831b0a422a9a231c8bb0a42213a0b2ca8b112e23f4704403789fa074c15d82b30442112c1a78205006e2a8c4d889371672382433e8699116e059c66b4037889600dc556897508a214845464037806e24b47bf8e48806f042401b8165019e22b20b2cdc1115900de08483ff01aa1bbc70481650cf61a0c72d86470dae2f542318d3508460f641d2803700ea127c373860a869f14ac0e984fd05760acc15b85cf0b9a0d3c5408ad9121e2b94084844b15a2114470480d507fe19ec3418e5b0c8e1b5c5ea8d3508460e0c036830507962b221a7c52d09fa0adc15982bb0a562b7c53f834f121914b615b852b0a5a22cc56b82051c5a0aec2e18449158a0fbc7f28890916714b4110844b056e2b5428d89808b8723c448a452d85760adc2dc8d8f1e2e378c7884221856e14ac11082050a5a38b42e184fd15be042441bc2590b762eb2296c2210a560acc29684fd155616e42e181d320d22aba296c52d03a614ac27e8221106e170a445cdcb22cd21ee43d8b56906f38fc33d868b1e8204244598b568a5b170c06784fd0a56088445f82b3110e04240e988f71185088629685c30442074c15b883711ba0354067888a91bb23742258e4915a123767248e3f0d06191c73a81691117112c44548378442170c296810903a620dc43d8dcb1a6521ee71f86830c8e39d40b38898906f170c0e980d5019e112c456844b0b86033c06a82210b72114474988948a5b170c11081d305760acc15b85cd0a5a20dc2dc844b1a962a6a41bc5b908a2112c7498d4b151114b643d845114f614b42928a828a5b3ecc7ae844b03360c146bb8a7c8443170c0e984fd05660adc1108a7f15b20d3e4c184511576223418dc169019e38fc18d90c6844311442e181d309fa0aec15982b7030208840b3834f160e26c402b88370a5a2d4a1a7c167019e0d3c48181a31a4209ba1a7c8dd069e240e4b98e3f11fb19f450148dd88a217345848fb31eba112c0cd83051aee2bea1a7c057106e04141a78aa484430adc0e982bb09fa170c0c084510b9a22dc427889702d614b445c8fb30896088407182350c5e34722e1c4fd0576170c41a84fd0576170c46d852b127a114448d82b7121a074c49b816d00ae060441b852d127120de22885cd1f66112c0718235038230122e1c52b03a60aec2e685c31282114448e883711ba14b449f8fb31eba112c0cd8305125a034c6bb45c385660aec29585c30b7223f42288907146625148a28f2691fb0aec15b82b30a56241447e483391b224644818832920b16e42fb8a03106214cc413490382da09341f78fd48b870adc15982bb03a614ac48188fd0b8623ec41f87f302da39b449a869f0dee112482489248b87170c15b8a10920724144a0883708963ca449648fd91fa245412c882f1e3623c6225890a916738fc447c67d0d3205ac167486d852a33ba295c52b1f1d20b61c186378ae218da2c9ca49004e1374404452b905a032427e82bb05660adc2e7852b111e164c2048431167a0cdc45988f1019e21b2459ca4910121fac08f89028b270adc29585930576187e30f888a8b270adc27e82bb0a56035448683ff111e22cc12c85bb0b9a24240cd84f31f6613b41828913098216a42c94909916623ce2dd8f26911f14ac15d82b70a46223c06789109057242406788888a5722cc0e984fd11e6112441580d5125e24c447b8109167614ac4d24931968214ac4d3492f905603540e988f3089220b4498892f14a924c647988b30b7613f42248f271056035473188f70212077c4d2492f83a6269c519851f168523d60b58cd690570aec4798449105a20ac47a88d9125e147c498492f857628cc295892e905723cc41682bb0836034c41588270a3e11c42958839146717242e68b5b1eba133451949279ed20b3a47bc5bb1cc63c9c2de8cbb047e066c32481e5044e01b45f148f385763a2c47985230a5e247a479cded1d0e) (ReplayFast.packedGroup 6 0x1b5636a85ee954f159c71d4a9d820e400254ccf3d1da52a4e2b3904a951f10fc84b4a8989aa310a4ccc2b909263ff24c8c55f1ec9138e4e8896f1332149c4c8805121f2138c793499993322c22541c55f0c6d28e629388d6932b159c043822e8dab09344ca46cf84a228e2230c387062a0ffc7ee86d50d9e1c0472d885f0f4211824f7c3ed1be525be547852712dd1abe88b8c7d1c8a1aba4e8caff0a4e263a4cccf291135248e26a85710ab516661598598905716742ec85548fef0cdc7c184308d8702247a6803f08610b3e0448f4d0082070a139c59f10e1088611082ab208108862af83910bb2155a02cc811220e166c23140518fee01442db827316062a0c56180590bba088416782c514861b0c58a8dd112460ad4243872b00311fde13985b7163616dc139852713311b0e22780588d7b0ad47d44273844212a402c85a304420b3c88482c504e6157426784110b42364c1328da12049118e24283910026428423d427380b209cc16782210bba126c88480510c72113c35e8463162624842fe8af48d7b246457e8aef0bfb05ac1f685fc88c7162c2c484630a22247a343cb050fee2c722bfc53f1fda009a2a4c481094a166c23b854b0599126e3618c730a921af2028c44b0442102c241857f0862014402182cf1506111c36c8181058a0a3c5ce8b8b175604b46ce405180a216dc44f82210afe120c16784470936033c4918119856a045c88e40518442102c241857f0b4e0b3c02884cf167a1a1a028c2cf0442102c241857f0862014417a84a91031014619e904102320142343d1210b41126e54185b70b162b0c44f849b162915fe22580c90442120c20585a7059e12a4808857f008a00fc343882b03e629f426a8908905716dc7c78b208d0f12a47b082c51d1d15fe24184a920be1b6406f405995060b3c162828d044212a420882cf0db20b1454185b70b1615fc02c80c91d1e038c7998445202220645908da11b8a29f202cc2c50952104436c8b710b6e2e7434384832022206482f851515c616842228f6100b207c44e84687907a11642ef848115021e0a139c22115060b3c13986d9105509ce54182cf058a28ac2c585890afe09ac33d86830d0e1b5c13981bb13de2b14210844b157127be2db8a831586145c63e8ac08e7715c47cb42cd894a373a110c5b904422c3c2988990844316e45418abb151208844f7824b15262c1c870849715320b342ba873b0d3d08862dc85b7161a0b3c7cb8221161614445844a99951216e45418abb040a092c1298bda951316e42db8b0d0ae22a22549c5b91526113c5874a938bbe16e42db8b0d0a2e2c2c2538a8095132c2c28d899095070b0416747838f062b8c7b042cf8b760b3c5448a8c950315c42ed49018906322a167c5bb0b722a2c25485bb059e29ec2f085b7152616e45458901152a3aec2b88517152124062dd85b7152644241678a7b058624042dc8a8b10fa05a447f848713ce42da480c5bb059e29ec2f085b7152616e45458a8115062a3454d83fb12022a6416d8be6953712141c8855f102211ec710841902352a662dd83fb12022eba544ca9915392a062dd85b909522a2a167c5bb15362a2454c8a950b160b3c33e826904d6035447f8a81033e25ba540c5b90b762a2c24385dd0b4616dc5498a8115462752167c6990b762a0c5468a99152a17742d185b7152616e454582cf059a05ac12588ff150227542438aa38ac2174254ec44f15292a6e2dd8a9908962a5254cc5b90b762a2c2c5857f15362a24205887d15062a346b68f330b6223fc064872121ba1aec18284a915312a6e2dd85b7152616242bf85350b62066c39086d1083e0c140e18523151d2a662dc85bb1516102c2db8a93103220441c18a8712020ea2541c5bb089e2a5443e909f088e2a22540c2b5057627522fec5fd09691f4e35e87d303ea14fa29ec5db0ad60a6c2c7853c94fb13542b88d610aa929562dc8e18947b0aac08f456f8ade2ff2519c5e705723aca508c4970ad640f249dc5a70912197a49cc4831b1124c622d8394925f159489144a389463d82496c0d317a5249e15d80870ace08c2489c42f142d243e0bc89f2921707ec15744af808e12ba2ccc56119b216642ce85d10baa312a484c5a1055a425a482c525162d240e84b855892030fbc1f68a8691fb15c43d148f78652454a478d05d04d6162c2c8902a91bb1694873902291a7134c0c484ec91770e8c38648b191623372459c8b3025604a467b48b38006049c65848b1994a04b40938c94915b2b3c7f88ff30a4e266a455c06f00050cee19f833b0ac63eca445d03d058d21ee126898e8a03140411a43c78e4a03546a840158aca08b2008c01500220f1a41dc06500d6327a237c46f15a520ce4d1852716650f3e1e783a307e23b1c03a46fb881e10c2377c3151eb118d637d8c168a7f106420b80268a07323c29f86ef19211406388837d0312140c28090748a07140c01d86350e211bbe1d38d448a071c441be81890a0641d20d5c567035518d60c48ff90369182e4ad824b131917be1f6857d0ad6438424b8754860f131c2b683068b873ffc62784f08a5b0acc0fc8f088a5703547e2452180ce3b9228ac2a91875144e2d385ee89fb33f400140599b42416426a8e8c805b00b407f8058893f01a4119861a869f435c09b422183f23f4a0e9c59d0a1105960cd8718806f)) (q (ReplayFast.packedGroup 6 0x31641b68de89a430fbc7f24cc7890e1caa583c7eb160d330e24082c5094a02ce05983970eaa008c08d438da306224a08ac61720020e3408a802698a3067c4b04a279d86289a5f0c4810cbd217e2d2856512a91bee24381171ef10c5e7e68331229206bc37d423b98ae217c5f0823b062d2b8686d8c511a652b1e4b485a09533068c83e49e182d22782527c4cd1011292e0518926921f080c117461fa03a187a460c0dd01b61faa41cc83911823d8c57047c789261f1a3e0c2b7121d10a64cb87c0817710a405d49cf80462b1a4cbc4d1132d20ee033883a881b10344e749c78b6e3bc2221c04d1cfd0d961b28442868f056c1a3493f8ac2452a0b9c15b02e524462ae8a4e9073244441c816d127d270e00f8085008e44524b4c59f0a2a40e2468c04706811f2628b85310f9225344b38cc70a6223443e4894d12be2a644b448d18f9214c4291894d12c91f263e485310a46270c39847c98f9214c4661873111a21ccc4a6897b194a00623e4c5170a62292c4e342d1894a0b421bdc37b0f9133f628b853111c133d628b90f291a3331c298894d19ea23448af884299eb16ac7db914710792a662db8a9899bb05a425a4cc788921cca661c44d0e6532c62b98edc994b2d6c64fc1c71e91074e2cf8f8d03a532561b9844484b7096c77b497b8b7616dc4bd4c9187fe3c4a647c41113ce4092645c045004d321e1c283ae975b12045d64c73813608c2627c25722c1312e4a68517148130d604b822c8e671ccc2d5852f00a230d2399c52f0e65144e2b38512940f169c50342e585ca3ec252dca5b1f76316261dc409090611f461d8af095332a6429a4c43820e01b48524a9983362a6418290ea982f038c0014733929a1cca20fc589083d30060f48ed30b1a3bc25ffc6d9058d2f8e2d5825701a63cca584c5a509ce2c225d6c59b094a35a41664b8b85761caa4cbc32322a508961ca810e81c3189407041ab8aca16941948997044a06aa4bbc041008a05524a6c94d089225dc2988bad213e2e2a5a1c531168525de4a689770b4a13341aa8a311f3207147a890eb163b066c29a4ad18952120c7b0494d967225dc2d284cd146225342048c7515a22c6e1928b1a95a3133487584eb22262b424a6c94d0a5e14c44c7852f00a20c1454c494d92ee133427585650a5e14c4028894d05863a1458e46178952185a5edc48d0bce39425e9c5651c712eb628b89aa817702ec50b4b1d8a5e2c72586c0251619101e2b284069717145c42a4b438a2e26225a0c4e70c692c36011801f1cf615945864b398a5e3fda568c5a509d6172c5684b1d8a6225fa58dc4cd066e103a58ac27b014e397a581cb03182a1694275859b15a12c462d284cf14612c367a887eb09d52c2621385a0960f29244044b0389e613b457fc3370fd51f662ce87d895eb08d467184f28fb31f642764acf81922b3a3b6c0d50ed92bce2048444897712ec2ab4af18b4e102c2d0440f8b4e103c5354aef806e08ba56ac0cf02ce33ba568cc5f086125de2918976959f424c7d54acb838a142a4bbc2c50a6216bc45689770b76214c434844913512afe55f8b4895930d5488b49c38b6e270a55fd06d1285276e20989da956f066c84e4aad87da3d6a54ec3930aa52a0e15d86f9810e124c0a84541898a1a3c34886f90cde1c0427287df074a150251cc5a71dfd28de7b684669437157c2894a078812276a14ec29d13a3112c4564995895233d21d0c99513a20e8c1d08cc293a3379c1d38cc68adf15bc60083a1074e2ffa4caccc91be60e946f4496f8246054a496cfb905cd247e6d88fd091af41f4795819b0192235a48eca1b0679245e1c88a8291af36b48418926913715c410048938576265243dceef045118b6571911c88c33ddc0bd809b0c590a7614e82c108c11b5606a908488c327442308abf0a4e25fa230c46107b2014436a8a3920d2149c4c946d5913601444344461915a168c14e85dd07b228fc36a805108c21cd438b86d71cae21ec36c831521f224b444b487b93d641fc1628a3688c322b42d1829d0bba0f6451f86d50db2014423088691125118614e80510a2221ec434846090f71cec16280511482268444e4461913e118444b46d58b460a742ee8a3f00a22c4457987350bee1bdc38786d48937129424d487582d621ca3e3c81f0c7a1e5a3aac4a5207221d423d44e3953a0a8214ec4e3053a12144b780510e5e1a2c80081071e8114f60f4853c853b274427184a9053a014416187551126268451b4755915a393c456829d0f8e25bc27182d50eaa0c54293819111ad1d5620882c321c2121c4f3875514591f1e14e88ad058643841ec896f09c62bcc58883ed11363f94208891f140e121c15c89e70eab369c07b854520b211121ecc44f115902ce059847a853b138c25488ad00a2113c2fb86f30e1e0a745778ab915fa21ec2f7429d92de22b4556844f00a21cbc34587170da61be42fb870f0de60a7455b87c7157a0c542f7875522c63b4c2128f570a4e056c2c8841d07b241ec14d429d89c625bc4568aad089e0144742829d13d6138c208896f115a0a7457890e10ad617742d18051006e24742439069122d247623b85d1070615847ba8af6853b014438e86bf0e5e1a2c38b86d3062a3b4c21283fd0b220a74083847f08f20e0c2438e650e0a049c48e4aad915a2afc0288af30bee1c3c379844f1622) (ReplayFast.packedGroup 6 0x59c8094f9782d6035471a49e38336400a4c3c2490423067c1088ef914bd255e4ab89870492278a7cac1af035a009a356cb2b01ed196e0c686ac849f083432d8167049d3e4e29388389f1705540a880b720a13e0e4dd816d1297252c8b4819f13c53e060248043121d361600c82009a8736141af836d18650c460f482111a860c427bfccd90b3a023a24dc5df09353dde19581c29ee714e42be4f6da11637fa7b4c31520c923762048325066e2372703c5a500b2133c0fc8e910caa448466c8e070b4106860d0896a9ecb179c6b8c5a51ae13d8e43581e9110d3d860cd88f29c2b18946f042238446094a25bc4b7023638526c2cd8506ce30c27a6cf87072d3d0605181549a9f006c6a74e0b9f0e0e524e0c095138135c62b18e0a9a5333dc61b80fb1a512af66b8816902ce2af256acac5124a2b544504f3da27a21aa79acdb507ba36ea4abc24d0496255a6a9cf3d1ea1339679a8f40994315cc87048b39166354c4598ca119c93d1604b82309e8315940e1890e9e7f16942cd84d10cb110a65ad8027035e10a232cca490cb2009a79ec1c90dfd3ce62b281af066e13ca79ac56509a606b42784a93890a2a4a799c5a30bba3522797c39112213ca613090189e4f0fdc6b14bdb8aba2f6a272c4110b4a133c2724f1d866243b278dc049004d2c265248b0895ff2bfc4604f0189263c0219ac323066a292272cce59026d3c4e5a780d5128d3c4606a89ae9a13282c06a88ec89fb000c27e820d1a110f1e42683c7104d3c3e42583151099310e0d38c4285bb10dc16e4c438346210260ec6810cf619bc345821718863d02481c1091e811bfe1308c1c881b073c20645878922037425790dc871f0e3c50444e58722240a20ec41d0b0e162437f84e48a8307a42a082a09e1307dc2bf4f038b3e18d277fc0870576124c6d68f0902a138960fb88929bfb0e3c01345978abe124c15a8dfd0b2e3c0a6fec1171bf915fe24389e70afd387e2af8ea502f23bfa408d04d024509fe24985670bc20b0470f8e25010e36b485280b7024609fc2ec88109e1302dc50b4eff858201f424982b91dfe3f82782cef718bd3c0e1c888709dff429405b8a171036048a77bc025201d228e71f88a31e8129f60d98a7c9deb44b482b8c7c83e701fc0f94ef183ca44b2411c19b1045130e26190908a1315c42844e7389aa2afe2b8912d06aa447a02cc391011e166c02c4a57957e3a2c2978a56957f1f2474585230a5e145c14e8ac9157d394601b82bc904739cc4114ac78b4e102c5d68ac694df2534537499189aa264232ac4db0ca91b3e15b86ce9057123c8624541834e1502110c2a71055016611080588c5f04943174a7d9d1616bc4a687c9218239442b884d520ae29f42aa85c51f19295e224829c91f323e48368a568d6309243584eef8ae23b72772c395011d3b8e291853112ad3b7e8aa8f869daf0ae47d44cc78576331a32cc0f50cb134b62ef8d2c9623070c5888b06883f1b4420f4a9f8b7616dc54f4ed38902326425148c18b36230486e4b07866e0c94583496f8922006c06e896e9d8f18942e14ebf857e080a251c48109453af615a89549d73121c75bc5650b4a38ea759c1fb14e93aa619590ea9d4f3bcc4518f109d4b178451c4b8f8aca3eca4e0c09f046114fe4e0868080270e4400981f7004e14fc7308b8e883f107c2fb43f390ae210442a83f310893a2e80187c89c2b120423c46ab8d563852743cf87141138561728381053911d6053847500190d160fb83448c1738543054a7d94fa11bc4914e7f8ae23f4a73ac095013e08b2735c8bf070e22a2731c8e3134601bc4ad4e5f87da212a70ac24d1c2939565998b5d070e2db2728cc7d219139065668aed070e2b7a71cc527143906e653e85710371323e51684a9191d38b629389a29c4326bc2938b4c9c3318e42b98eba9c2b09244f44e0183ca0e0c0874d8f92fa149c558435386a6363a6fec391090a410423d859b0ba609fa6fdc3e50f9137c65a38315166137b6091911c938f15b44e34de79f0e0f2a6f2ca5b05391a1e1258e0e86270c4c343433d8b36136c19e84309bc70e542ac4c8fa0b2323a66dc5750a75304666d8c109bb716ec2db8ab48aaf15542ab84db07290a8e01782a299f713f467d423d853208f40134a9d85322a7401348e982da23a2537c51714dd373e28a90109b97120c224899488c712942a4846291d3059c4744da79b4e372c0b689409b9722446d389149a2f2c8457c8387161d15be2fb85bd0d321a54700450989aa376c70985088a07345c2b780fb0a0536766ce883e9b832b8c21d8fc08dfb045c2438417072611f220ec71d20b63b4c37e841c847b08f432a43139b822d341868313166537061878313164d35166fe8d449b4f05a40b38ae49b3b230c0b5889098a714bc629436b86d630ba6c9c5b90b762aaa552c5b90b762a9232ac38f0ca9363e26a8dfa9b13089c11885612305110622082869b070e3c0874d7b80de085a697cd6113953466746850a93b740844ed80269a2f34bc68c8d169adb13544044d699d7e11126a7c023067d351657c83ed162d314e29288c881c3011c070436b86d6360225cc4b907ee15a25dccd4506de0da4629435d97720d746a78c589ac3268c1c389b89aa307a44e3475589021d521aecde506ba314a1b5c36b1af535366f884f91b79352e0e482869a8b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ac2908e950556355a03ac6b301261b1422d83f1073e0e8c03a42458af236f20abc05b1b720dbc0a4cc47013e02462bd8dae80eb39146db405da2422924445405b814e026c0508daf1972311c02e805b03c63bea02dc05d00b636f40508c47014a35cc04d8cb9014e36bc1f18bc300ea0d6c37680911a0a05240ab836d1b65055e217837105e6011c27f833b086a19d20a4cc4706ce36d2055cbc71b5501d605380a51ae6028402e86ed00ea0ddc4ee88488123181432786010c1a17fc0268bc5025a3aac385817102de30946ca8205048636ac5e3873d012236da03acdb500b636f40508c47009a029c6d780750bb23cd203ac5ff0d4e180c24f8dab069205247ec82e91b6636dc1d98f7080bb0284623804d013632e40158065014a35cc0538daf1786194c07f85fd1a0a02d421e843b086e36d479a8dbb02b601d402e85ff0c061a9c24f8149069236ac6d982e905ba0664023802680eb028462380a51ae6194c07f8d05087a02d44898f4a80bb013405080a700ba074462f82e9048a3a5a02dc0a1188e026c65c802b014a1a740558dbb049e3d2c03a805b0876194a03ac24f1b6a0f7c0558dbb014e36bc11b80a1188e013404d8cb900ca02946b985ff00ea1acc0ab8d56849f02ac21c8dba81571a740538daf046e15ac0508c47009a026c65c802b00ca02946b983e102b62dfc30c86b31d62180c306864b05c23d2c1ed844301563414096870b048e05ba055c0a51ae6056c04d8cb900ca028462383e1014e36bc11b869d1b6601345bf86030ad63ac41708f4b07b6093c5e18045087a34c421a8fdb1c6202ac01382fb1b6e17d41028e7a87b7028405283a5887a194a170cc47210e194c21e84fb1b6901d6300860d0bfe1a746d980a71b5e08dc0508c47009a026c65c802b00ca02946b983db0d66056469880bd00ea0e946db847305c23a0c0928c25055636aa03ac07500e608240928e9d1b550f6e1ef83db1b6a36dc7c2916b07ea31f46d046758c4a317a127c065188e013435986750c3218340158daf03a2365412784428d3b02946b9869d0ddb056c0ac8dbb087634c234ec69d1b6a0f7c0538daf046e0284623804d013632e40158065014a35cc5bf86030dda110c01686530bfa341407a89128ddb028462380a703c636ba36ac7dd1a091a760538daf046e0284623809b197200ac03280a51ae62f0c1798439087a10d46dd8d310ca60f840ad84431fb607440558e311e3517f66b98c470ca603fc7478d048937234c0e344758b46177451f44298b4a3c0213fc17904fd0a7e0a981e5053d100e2cb8018871f158415d82311e2a0204784432783363a2a191d0951ca107d636a8895019e2462077c8d9019e2132062c0c51b5a0aec37c80b701de224c4cb8f9481df03146d682bb0df202dc04385a501de3e5419186ed14123e1c1568dd481df03146d682bb0df202dc193838f226a1fac0778323004e07d4091438f924e0aec06286f91b5a02dc19385a5022e11d48c140c58806031419385a5099e1892193c327099e3a447ca8e25004d0c9e191838e818b265c15d8493010e054c20185a5099e0c9c0628e6088070aec2d284031e02265c1ce84290bae279a201c0a500190c9e7ca8a4a85971fcc5758b6b1566100c4a382cb064e2d3c24d8b671e26434c816806d058a29dc80a80d7047e16dc2968b6e89370b2c6f585650b4a100c1938b6b15660acc7898be116be16e406b82c514ed0c9e22387f315d6100c4a38b67064e2d7c2dc8e9309350c9e2018327166a251c3f98aeb0bfa111c5b343278fe62bac1658b6b1566120c20582b30806251c2b3805912762dbc5b385b70bee16f4379864918422b84749849701922c7c82f81f1064d0b2e4e48a1f0806251c3f98aeb048e1a7416588ca8d3b287c0cf8403128e1a6433e8faf04dd166624381170b31100e2018dea8937112458f44038fe6100c24d8b6f0b6e389c575449b8fe63c7c57544038fe6100c5b38b6b15662bac3398a1f0496126c7e9856b0d3a2cd41f687158afa43bc38a469d89363f4c5b58ab30baa441224dc1e50fe62bac5b58ab30ce6287c12584cf0aba1a743378f6c88071fcc575848d16d62acc15a8fb116be045c24d8e85143e39940b18403094a1f4a24dcb6b156616dc24d8b6e9f6316e43f98aeb1c4e3c7e12689c8953316ec3978e650b7a1a2c0b18a9896d73ec43f98aeb16d60aec2dd88f30b7a066c34286951cca389c3098163047e079445185cb045133ee2e085bf057601ec8a08f3696d733ec50f4a998d0a228a3f9cfbb0fe6251c1618a770b763ef23f9cfb7153215941618a770bc23a946638b4f16be1fcc4654a9996d63c7c72b82c314ee2a644e44e59819e3cb40b48e588a7f092487e819f0a7d3ef638b8e571e5a232a5edc5a517b53ede7db8fbb85822aca7dbca1f058629dc2dd87171cae43f44e44c1d84b2067c8858249183933ee67d88f29f6309644a385bb1cce3ebe06788ca9bd72dac29389c899f7067c4e446a391f6035452e446d805611b43518072884f166c2ce80c6867f109c19f44fd89fa33ea619cc3306ce0d8c61b4c339b160dbc61944fb82920d346f584fb1b653eb68658fa7938a067c50e4fa5857216942f08f009f4340ec71f4f9f8aba00627cec0d314061b4633e86d11f3924be2ee892e9c07033c0b48e029f3b09ac2c890aa9f33) (ReplayFast.packedGroup 6 0xe5c04a87c9059600041d089a3037a294200ac09f012a0f9422882950522008475f82d5002a2b72019c5a309ce3852018c45b073900b62888517119100ae7e48458802f18c408240119f82038a000c001049e32e2000c0111b76014c6b9805b1b7212b41e9815700ca00b41f886c70d8a1b2c306864f002e05cc039800100560d1c623809f1b5e090c03b4017806234140298d73002e04940948090805b016c6dc83a7005a36ca018c05b1b7200446dd80531ae612b41e98157006604b405a8db3005a1e94039402d802e016c6dc839f07463e446db4017802200b42cf805b1b72116c00b80311aae11e42e585cf090a00d465c8129025635cc682809d014636bc0278045008e07446ca82311b6608341d3894e809f00b422d80170062355c01a8cb90256341405c80111f8231aa01ac011005a116c0188fc11aae005c09280971ae6049c68280b901cd00c600b81250a2a00b200bc05b1b7200446dd83d302ae018465c80751ae602740518c471b5e005c01a8db5009e10f46988071016200c46ab407180560134032863b1d3e180c3088ee918f609040384031814636bc04e8c47005a055c28a803102721c7c07d8d04809f004401a8db51b76058421e8d30802f01d46b980a3013a018465c80111b7602ac046804f012636d400b8db68157016c6dc8157002236ec1e98061197201d46b9809d188e028c6d7849d00561bac37486030c1a31ec124807080eb018465c805b1b7200446dd83d3005a055c0b184ad02b602ac69880b51b66127437586970c56194405681711a0a01d432940b5874e1e945734061805a0184055c0bf050603da030c05b1b7200446dd80971ae612b404a8d310ca61884326860300c101d61be8f66806300b42ce859f1786081410480aa8023016c6dc80111b6600c403a8c471ca617fc3538c81016900c603a843b002236cc02d8db9188e10e46da8c810d52183401882eb06ca194c04b8cb9074e02f2008c05b1b7200441e880b5887236d2055c9091b5501866238157210e018465c809913b90046016805b1b7210e421d8db51a6203fc0088c471d3238dc05a401181fe36d40ab809f013a36bc6b98159002208dc05540ff9b5200b462380fb1a0a02e448940b58456375c6ab40ab8bb236f2048c11d1aad00b60168075813e0242016c0ab1b6a00b405a8074817b028c6d782490e1902d6623805b1b7210ec3118d30815710e4016c05b1b7236ec01684ad00eb35cc029c0a3012100d602d8db91b760fb401a8db700b636e42568d73012e32e40518daf00a6081410682091b2a36ac5e3824480a7016c6dc84ad1ae6025c65c809d188e028c6d781570e1a183c30182e0806b016c6dc84ad1ae6028c6d780971972027462383d302ae0bbc01a8cad117500d602d8db90746055c102820d041236546d58e470a6e0e2c35b8603049231ea016c05b1b7236ec1e98157005a36d41278cb9006a35cc04e80a3188e36bc01580171b6e0e8c04983cf04823c9200bc09d188e00ac0518daf0676016c6dc83d302ae005c1f88f250d8e0744306870d040a08240554017814636bc04e806500a6016c6dc83d302ae2f0c1cf83a706923dec6d98dab05ea3e4411983970a6e005c33186610cce180c30c8f890546057c69880491aae02f43564017841208cc02981ef1b8e060c00b8d951fd63f8c24f815f02c2355c05e8d30806b0194029805b1b720f4c0ad80350c3602d40a440358676016c6dc83d302ae03fc623809f1b5e08cc6d580750d921b1c758860d006a3f646db403580b636e42a78349006a36540c58e4702ba081415582e900ed0d261cf83a71ee20bd46d9407582ae016c6dc8bc307e20e7c1d180751b6d03fe0ad805b1b720f4c0ab80b50d921bac1f8839f07460e9c6db8db3231a3e4205ac05502c6055c02d8db91d62180c843865301fe341405a8c81122636ca19dcdbd00b615d46dc42a3988e07441518d94849f0264048cdaf00b615ec6dc40759f0e3dc2016c05b1b7236ec1e9824f005a36dc17d80911972025404c8c471b5e08dc11980751b7a36ac3648f710c0601fc1dc8bc71b6607441da40919b76093c0168db700b636e41e9833b0c1e185430186cd00ea36bc051809f0122311a19dcdbb049e00b46db82fb0676311c04f809d1b5e35cc11b82331b7a36ac7b8854f073e390c01a87dd090a365468290e50316322a19dc02d1b6e016c6dc83d3069236bc051833a86930bec0ab8237046601d46de8dab0d923dc4301839f18f60904386433b805a36dc046805b1b720f4c0ab80910bfe182437386cd231d0ba60948d56812301540ab82e8805b016c6dc83d302ae024436486c70c061ad4306802d1b5e0264051809f1972311c174c3a5210d00b60ab805b1b722f0c11b82331b7a36ac0168cb9074600d46ca818b067636cc02482e1188e027417486d51ae50cee1c48ae708b6117c0928a3d1aad0ba61798375004e0d6427f862485c3078c63d402d9b5608fc0ab805b1b722f0c04a8097188e35cc4ee90bd17e200b43298d951a0a087c601409182ae016c6dc83f107460242127c05b1b72013c048ccb90132024203ac15700b636e41f8839f1c8a016c6dc8bc30af236f47bd819c809f016c6dc8dbb07a6055c032843d1a62013c0b080748127311c015804d1b5e016c6dc83d302ae0e8c1e783f11e4a081410486c503a2)) (q (ReplayFast.packedGroup 6 0x177c54080e905a206c41fb8f4d20b20a0480241b1838a03a60b98011099a25a457880e28023120425290e502e60b340088913036207244b480df01c600e42d3840b01d21aaa0e4c011038b02cc5ff41b18022120425280b3103211ec0718117058d03a60b984a50bbe2a0405982c707ee20540d84011858a00441fb80e9094a177c0b98a81208e06861cb82f081d312942ef817315020b1400883f70eaa03a404d8183090243942d3840b09723c146c44011894a358c16881e70021060e05180a71ac505ce0d081731ac60fe47938bad094a177c16281830902265425184610b920b720d0c4a5090211343c14183894a120487281a10306038c08d8fc0830706840c1840b01c5060e6588549034225a40c185a30b41060e24082cd1962129423b8545034205cc6b184630136029c29683f9058a02cc2a490e50306037c3fb80228363073c1cb41a182e6358c24084a5059a104423b903902820fe4696854512aa178c2d2800882e705cc162817b089a3b4a0c6c2951a95062643580d3141505fe57b8a87130e27aa0b9c173014602cc04b82c7089e3b7405985730a5a008a0b9cedd0b4a05ec2b98969099e0672059c17f02e60b0425285df090231c40c48a81016506260b984810582358c1fc899482e7358c25282c3014e28cc0b990e1052105ce17882b90bbe12942308d6307f231c45d682c30582060c7528af10a8a05ca0c1c4a50902411c3c18eef072d05ce8aa839682e3069c479416181ae29b205ec0bd13a5057e067894082bb23240acc1a310b1055e2db8f750ad640f4834889082930cac6fd413f9036102c49c8075208104e6245881e82571694267893f1d2206b40fc8d832045048682b8e7d0451047607c8c18820b252449e8387125103fe73588cc81db011485d40e7964613b206cc8a919aa20fa020cc43008102f60d08a72816b09cc15740b19ab6305a055c09b02a1024e04a8f8a80e717842d2857100e62a02048c5a517a50236890819c80ef133c04781ad035e45341c9802680eb00fc05b813f01bd00060de800080e7157473f8a8f151101c62fb870f0de617ba030c4930576021c14f889280bf3d747d98a2f00920f0a029cf5d06e628ba027c053009e269a02dcf611d15014e5a38531134d013e299845115f90106433819f10a500d62468a568047008c4a6828d04a6148c4ab8bcf0a462534298873112c9008e0118e3912b5008e129860b03663eb45da8e85131a149c5744015806a3d24011801508a216941ad82710dfe0004020894d161a0b2c27c806100a6013c65e8bfb198a3abc02d8e9b004e17fc014804500be112400180d3135d018601a86ff00463d245868f950316354c1f28e46809f00d401180151e9225342288001059613e427b85a5009e31540308c5a809f00d400084511e92253416584f909ee008c13885a506b6013c6e68dc900c3016c6a983e50ae5016e0c684411c61010601a80230dfe169402087eb080e39ec5248a4d050d014e02d80230b4a014c0c7818d1499014e01a86ff1e92008c02981af1e7e101a029c035002a014c4ee405b806a00544ee86ff1dd6101c029c2c304a5013e7448c7a806b169402784cd0046062464f8015146240d41aa8f51080e0f947ae8381006a39ec76084490b7e172c2e6809b072e0b1458a80a50c2e1cb45aa8aa9024217dc64d8699104e20a4897882e809f1c440114035850a2932011c6071d16400c2288035139616dc02982cb0046358468f8f548047181c7458451006a013c27985cb089226bc27784d30b3a166c80189cb00a60b2c2b684c70046256c076810700b619746a8897c80b73a2c80189cb0b6e398c5d288e2809f11443038e8b200600d44e58053059615b426385b70046256c4d18305065e0cac18f89af009e016c471906f07060bc455689be80b710447459003139616944e784870fd603b45958107022e25ac12d897c809f268c18289cb0ada131c4ad89b9009e35841ff830701b201b47318f55092e041c38187090e0e1b4c35086c108461c1406489bf02960dec0b18fd11319014e22886071d16400c01a89cb1346169487581ed099a3d24182831f00a610446b089cb0b6e11347ab89be806b169401a90eb03da13347a4831f00a6104401a8f491f6607b42d284cd08a2181c74590eb063e014c2cf89db038a105480180230b9a172c754801521c6113402d80a70146094c160843712260a446f6872d1ab6233445490d1117e0e1c68d405b882a244c148805b1ab600646f6405b99fe34340ee8c0a80a729ac7c640358046005401a84511d16008c00a8c39039a09ec161860b189a07846cd403584a60b0c16c81cd03a9008e22886071d16400c00a8b5b006e3e6c8868565060a133416581c9004600d443d404f9396268c6b0856d068614ea01ac06d03ca086c61c89cb1346449c38386c1075e0ec41c18d6107da0bc44df40238aca2d6c01b910d099a072474584c1200608bc48781e50046272c4e382ca8047075416082c50515005600a8451052a11447dc8015802a008c1be84ef21d6134c0e44023812a00543038e8b200611447a482cb0142027c2b98ce10046268c1ba90590741005600a85011e9200ec2d287eb080e0df41f284eb0ae616fc2ed8a53036100561be80148047000427b8d4c802b140400a86ff07ca008c7a48451012a028456e8565078a) (ReplayFast.packedGroup 6 0xfec52d43b9876e1024218803d088e0ecc12e808114ae112c1e28449074e158401b8375077230ca1e2c3b304ba0edc040848319323bf2040c561006e448c040896f216633ea1e1c26104ba048a1dbc3b708922c444e843b9814e31ca1dbc3b30b3a15841db84eb07710efe1ae872d05990ee612f81b4876f0ecc12f8261160e06d21dacd6d076220221d9c8091ada112422583b1899e00221d3cb0f059a2a5458b8e0312490e964c688e302d626fa1c5cc6d03190e266ad8cee831b03d4130802103190dd66d38d9c86e7314c16643358b4a0cd45a04371824628b408d4365991208b2197c5bd1cce1a1412c826f12fa067c4eb401588a20b0c14a8014863f0cbc18f8a490b4a0d54266828f13b50d4600c8d5b01ad0d262dd82c115410d1e4dd804102d2233a1a2c8f305dd0d0e0718de11a922b7219fc3ef19b90cf6245809086770efc1fd4323849235ea016c02d118a0c5e29182ca8623237c28888e0860f07a4124835086030c04414885b02d62192180c8e913c2239207dcd23186203ec67842f781a623c205ac11701690a664cb8ef68227044c31e82990abe17542aa42f184ae3a8c79542ef82e20bac299845105990bae44382eb0a46220a175c2eb110e1f242ae84cf0f9214bc28b82cd157e2212175c94d110d0ba6193907c85c3444416ece8b1cae41aa166c29d059a228402882dd03361c5c72b894d20fa21ba16ec2cd1d16228216ac19f11e50b36166889f053a23f416e817085a3389c47985bd047e066c34a8b2d04510b3616682e108ae0b54168885c85c30b340b882d510ba014464990af11110b5616a82e1058221f2170c29d0aca05c4479819b0a363ecc44e42d582e20b5416ec51b11390b5614e82cd00a215945ad8b8f1eba066c18282d50516177458d88950a5643e44188cc7112d0b5672782cc85a305c41668051192602a443742cd8a6e1f2445040ef81a603ba0b8c2cd0bba168c16880c9050e214c0b8884b089621347878c1321f2107c20e884f0de601040088487057621445518e5f22c6215c0b185b722550b467c7885908960a1c4298171109a3c3c478417182e20b36168885882e305c4227885082e3168c14388530bba05c43e38f33108a0104479417182e212ac615828710a60b342dc85b7109e215c48b851110a90b360b88e65108d05c6166882705a221642f2817110820adc1618a930a26210c427884d0b72313a0b8c171058221120b8c28702e2214a168c2870a46214a166c28710a60b344cc852310b10b361438853059a01043cb88f310890b363e48f3310b10af62468b8a850f0b34227803385a2213416682dd0ac60b54062828710ae400c1f28305006643e442782bd09c90a1e16e82d5018a21042b1885105a2213416685370b6e0064422871d0e020fcc81a8f5d03d20c141f782870f421cf216ac2d1109a209c16a88570b6e0b844238c2b1cc90b5680182d507c90b86168884d05d20b3216ec85105a221341668e5f05ba209c17088570b6e2e8c42382e99926313c42142e185ba0b4480183e503360c14170858b078d0b861f283052006066c16e882710a2397c16882cd1746211c649884304ae0f1a16ec84b10a20b4442682cd08a207a418682dd0aba159442b8841003216dc42282870f42443a16ec2cd08a20b446a381e91096214442685dd1c9e0b7442784010bda215c24b88fd07ca38ac7268d6885bb28b475d8f7b1b310b560cd83051ebd0b4622582cd90b23a2c0cd853510b10af63f68402854b3c6479542a385ee0cfa14fcb0d1ded0a3e26c8aca850f16dc60042858ac20d12141c4cf06790a062f086ce822b121408a427381aa37d212dc7930045093e06790d883d321240f7844f132607a44bf81ef1f3a093a0f4c1e9192607ba0f4c1e903dd093e225898e848b034c02880d684870c048114241917a3f4a11bc25d00ee0f52115c73b1da239fa0f7c99b00a225343e488ad12ba07b68ad900283d301444ae844b131e268442441e7958a092c4fc41dd8e2e067c81341d593fe29b20e8c4c71e450726146800080e70b0403941c5899e007c19b8fcf044a3a540e14013990a004a096c1c5034e092c10b8e3304de04b42f841c5834e402a0dbc1a703d240ec76141b18b4e3bb40c9d1550325060e26a8a811246264489684a921f60e542e28bf682e701dc49f402b80560602074c173155e1144074417382e611240744173809e05cc069888082e7307c02740e9951a14cc4ba40b3891e0c5a008c447094a177c0b98a810f9206c40748011089e05cc166856b094a177c54080b3082240e408383f70306358c0b180971ab607240e884b7057a0804010801b1ae206dc0e284fd13ae1a6c50541d18166113c0b982cd094a177c0d8903907ee358c04e848108ee03a44b48011058a0a941478d7117360edc35541c981d2113c2ef81b11ab602cc008848103920b1440f828f173507260d88481094a10442ef8173150240e41fb8d63012e159c07480b30306332c191822c838b241c48a8949128a23b412581a7062106c61788173094a177c540875501d2330c05982c7054a1f246e28ac7175a25a4008844f19e6356c7908b9a81d300440b984a50bbe2a04059848105a205ec7d580e90b3e11dc16383f7050641647e140e985a20fdc1788173002212942ef8a811e9a1724230401185e205cc00885a5094a))) (q (q (ReplayFast.packedGroup 6 0x7dc78a408580ba169c2048927018a312424c405d80fe02fc6b680850056169c00481930ae2445c21c805c817f00246e5803700fe021401585a700f2064c2258561088e112414981810762202408680f7004e02fc03180c7085638ac2e88fc30ba6154c714839506623792063c4471f960fec06340f78b4e00ac03f8009032600dc20482611f9638c426e8284818f0d641df40858892112c03f802b0012007400d8267076901e6015807f0012112c2b08449006e178450d90cf04a2021403c81c504620a74024803b05220b9c0528bb8810b169c015807f0012064c2248561006e17848678a1b072a18dc1ac8251088e02141fd822d044a025414e891d05c9021603f80370b4e15842f08a1b219e00940048449005610241ca80270c6e0d6404284090b4e176475a80bf036102162b082510f260a7448e81b51b12270404d82e4801301fc0fc873b089200ac01b84090b4e00242478a1b0c7207cc32a8e3121620d6453a85d7018e2bca004c07f010a1124225873b0ce60022042c07f0e76112c224802b010a03dc28a83d5001103de015807f08921cec04280c70ac233647bf8e4504422bca063d03319b2099407b40859b822b4203fc44b008f1f2401584090b4e011c03f8c8f0db231241c68e31022901fe0238491024a111c224802b006e102403f8293010a02940638d450732046c6f98d17020643746f48c79012e02741768d6519920e8462c835d08da10e46fb4103885e1244316809d0329031e2b3808707921f54190839c810b011c2238449018e0fec08180c50109031e023802b00fe0a4c24884470892031c6a28399063a046c6f98e4102da2da45ab83871661040e22384490812169c1fd8dad15063d4c49380db18be048c19082ad1d0d0216053804700fe111c224802b018e351414980851b01031e6d6842f0fa902161b98293073237cc7208e5502da241203fc0470922112475b88ac808f111c224803700fe178428983fb0056102401b807f0bc2144c224808512020e6402385a7088e031c1488d451be6344c08280cf01fd031e8c18045007e09441134085858201fa023c02b052200dc03f85e10a26111c224802b0812169c16091831202047c1cc83fb008e028c04e8097010a42242b2829d123a10c408682fd06b9011e6a283fb05ce02646b28df3063a011c6644085806e028c61a407f888e1124015829303020dd418e802b0526111c0c0837500fe021422482c7081a111c0c083751756448406380b715aa33bc814815f1131031e2d384090b42281c3f58008810b111c2248409003a006c00f831d091e0214858882a80ff111c1ba818100560a4c808807f018e111c224831d0ace04a2063c07f088e0dd40c0802b0526112420481f1063901fe2238375030200ac14984490b4e01fc2ce810d018e4484206831c818f111c015829300fe0dd40c08cef018e025408180cf11222eac7324103852620fc39680bf01ed031e64d89151aaa241a03fd011088e00ac22480c702061034004848f0ace0cc403f911482070dd40c0829307320b8c6bf8d1700c63e8c69740c7940e1124527829d0b4e0eec223901100560a4c0c0837517561cd4319831d091e159c09b83e3018e19e488a809506d5031e1f184470812031c075843d07de35f40818898826f169c1dd8a4f088e4044149818106ea2eac6c08137078219e464d8ddd128104de24787350c8e44547e5806d0192377409b8940863b0fec6a28d8086073b5411842e3852606043e480ff06ea35fa012c02504c3158426e81f71bc5097e0139121223100ae224802a829b0b148c1402b80562742094c48f138500ae01b8129005610ac0a6872a80573e6c015880909ce04a4268844b052a098412f89391f2a0afc08f8f2884c3139c460425f8252112c14a842d1d6d04a62d3802b081231b440484d309a23ce432c411b8c2e03fc6f9402b8b3a00ac83080df8896012e22488ac808f04a4082402b84c2097c0158027160e0c744e8402b860a00ac130825f04ba16740038037088e02140238049065a010c7c085cb08960cec0aa877b14ae30ec08d8ddb1a8a22cc4948941020a3d5a015c25f04ba001c025802b0092010c10180a3044d00ae02584470056037416181808057112c2248447058600aa042c0370812159c04281f1008a243a025c4470096159412f825d000e322404b80a322b9012e161804b22460602025c5bf04ba001c01b809701460d92003c5a70ac20ecc12f8261000e012c1718adb004e0bec06f84490922112c181809d014a38ec14a849106ba2c0c14e430387660b8c025825f04c2009c1c983c3000e037c01b849113e50b8e003842f00960ecc12f82610ac216740138303088e001c17180370812169c06f849108960fec71d83b7053a0e9c4e0829517710ede2ce856109d50e9e13085a71e090b8e6fe8027039e0c84504404b88960ecc12e8007008a03746e78a571b2600f612a80c91ccd001e1d9826104be09742ce8561076e020401e804b187624e4859800708722bbc74e8fc0809700f41d98409076e07c412e801f08921abc1ac403d87660edc2ce8fcf081207c4223803d009200ec224829d07f60b9201ec3b700f20edc2b08037046200f4215809f009500f620483b703e20ecc12e808114ae0f142258447006e169c2248431074e00f4171818107710b8e2b0823105c6) (ReplayFast.packedGroup 6 0x6d4001877100ce019469a800f82061f5c033806b00ca01a4322863f0cde396c6678bd501061e6a001c003001e203408187d701161e6c2dc8136801f0044007408b801e004400180f70fde02b4007806b00ca203404586e10d7e1c0408288250ce620741d7830f062a1f8c2298800820b000c01b800f18ae217c40e40f78006031440e85270f0902b6001800f0f8a151c34986e301160044406408b8006019c0358bd501070024400400f8006003c3da8cc1058a1f12007c003102e003c3cd800300d601a404188250b6e2f2c40e80c5199a1fba041c00301061f14339881d0e761444314408380ce16ec669400f8006040c3eb806500d205b408286808007040c2278003011602b42ee8083100604ec00787f1016f3e743a8408380061774041806700d616e409d800f016e385c3d440b7800617740fb813b001e16e410d878f01521df2056c003056a03da045c0030b46022c3e6813b0bba1af2045c0830f3e07dc3c5800300ce01ac09d808b0f962f5436f8e5721fa1de2045c5dd001d020e1628002804301a43358cce800707dc010800301064384056808b058d02b62a78200811709c4033806918ee357404b8095013209f413d87128107000c0fb8021011631dc04184a900fa0e62041c02103ee000c2ec808b18ee17742d184a9027615542ab84dd092636fc041823d028e10ec213408b8b46019c0328e13040215442a7909708de01f464b8ca3087e143c3e18c9c800700840fb85a3000608042a790e10472425a001c021028a17740fb85a3024a022c033806500d22e1409d814108e63a0c0918dd51022382c64680b7092636fc001813d194e02b407c862b0c9a05bc7428cbb0f1105062ee85a300ca01a4870856b058e3f9c65e88eb04ee32342d084c10a9620447d48141027a000c65380f90e860bbc3ab8b4b02e100862ee81f70b4600840a181f700ce01ac0348d5f0402065c09d84ba832f01ac03380691abe07dc0fe8199032e384c6ac889b0c52168c033806b1d1a13e46b341458bba168c0a1c143028a0712010c06500d601a465f883b03fa00841b841f78442089c22581f6844f11d4110807b0b46089c1cc8e0b03f20aa463b422780f601940358069197e0aac41d4221857603de2d185dd01ed07de033806903ee086c65d87bc8437019c03585b91c2d07de033806919761eea0f8c5470f6d071609d85d0826f01940348e0d199d04163378cce8207040c2278103026e04140dac447100104de349813683632f5436d8d34820b04143b8806700ca191c69a410580ce01a408281b1104a06d465d87c4836b15840fc88c6836306c440e8c570e121a5409bc547026d06c608281030bce019c0358069198e1dbc40641058f360414412878500ca01a40cf81b10cd208520d8c0670d160a8409bc2c10f890416082878482371f7c452866c820b040c5ed85271039040e081811b020a04dc3ac416da1fa1e1209bc1030236041440681151002046c0818105101a04ec0328ea50ee2396470187b5057e1f12082c105026e05b4225874e82db04dc228806b00ce05b423284670b22160c2c683fd092e168c035806908960b0481e82c30f7615ac3d4854708ba1a44344870104ea150c07587fd088a15c40c9835882db17942d1806700d6019437086e50d7e192434a824f0a8e112c3b387bb147e306c3f2413780d6019c5ea86e50d2a1b7c369901f0f6217942d18f1701aa151c3a3873f147e1d3418684510e9504162f285a300ca1d4422584510fe21f6c09d80d302521ef464987ab020a39643f38e1d0ed104160358065020904a668385468237040c40b88030896013c3a9811581a61ec2082c3e9061a10941c283aa8207019c032810502060b043e285470d221a4c33786bf0c8e04543b88d35026a04ec40080c91272046c2d384831c761e6a08dc30500d6019403487df103a41dc19887ee822b0b043e285470d221c0435f866f00ca01a408a881d0fbe315c3cd882504fe32bc3f74115857217842d280f682070454081812902360b04161879c82370454081811b0252019c2a386930c8e093c64987448253046c0328e5905821d1c2a3868f1cae43f43a0411b82360b043b0411b8a8e09643478e5722161d6a08ac13b0b46178476b81150eba0adc16190cf0ebe1d9c39f82c10ec222bc7348546822b019c08a8483209641e43a18789196a093a08ac06700ca046c09a81150c85046e06780d50e9d04563698e571e5609ac2c8842105861ea2082c06700ca205c081876b05861eb422a87528207168c2f082b901ef04ec7d440c78f9a00443e740c38576121c1c789770afd02fe739856100450216137808191e6221c0698aa080ff121455340759c7e0bba02ec929159a05ac5984025982234a2004c449005600dc2d3807f0ac200240c9805d092200940428ae300ea3d04040808704360a0c8968ad11bc501d6042805d00fe15842d3802b0012064c20480dd01b601d40138c5f03ee2bba042c03700ba01fc2d3802b0012064c20485872022021406d802718be3894130408589224472012c03700ba124403f85a7005600240c98409010a02fc2c39011004a009c06d911c817f01fc2b0805d0b4e00ac0048193006e102406180bf21b9030e06e80db00ea0c0c01340bf810a00dc02e849100fe169c0158009032611240408283123a202406182671f2a)) (q (ReplayFast.packedGroup 6 0x19c36e8bd5083619f408182c520fa1eaa009c08b0252020c2b080770026169426781af035a03cc15d8cc7090e15fc2e98fd30f262a7410f84730c4a054a009c67d0006253400940778116020c33e8129058a01dc0094059826e0162045c08b00d6019c36e8bd501061aec34681290006295c09a811b0275022e20d8083025207cc04581028107020c33580030286148c3ca40838cd6003c001806500d23a2c0cd8ccf0cfa000c83e894d0f0d009e83e879c8027000c2918114800f009c3468547002619f409480830f1202cc83e80070f3902ce3468547004e000c0cd8e8b021a068c3bb40838d1a19ac001806500d21f7c06383270219009e00986dd0cfa19ac0828083004e066c13782690192164449c80c700ce01ac09e40278106041400180130e461b7433e866b00ca01a47458a570922410c01380b30fbe44443c84027856a04a449c81170dfa037406d91211216009a041c083020a000c00986bb0cd601ac0328069060a0514745812f0fbe0ebc3c641458cfa19ac0cd84d720fa42fc0638786810704140098083028a0cc40d94145802619f40078083033609bc06482690b220414335806500d224e40a2879114ca1dfa0a2c6dd00ce01ac233413d88ce1e42041c13d04ae000c74580830006050629187ae827b04140078003002619f416485af04d603247e68022820b002400940b380ce01ac2338804815b24fc0cd826f04d2032412a80b3004305cc1ea40138d1a04a4082802100261f942a387bb015a04ac3fc4013820a008436e800300ce01ac5ea8013027a0164291880480b304a402c868d0006148c086413d80d6019c36e8bd50d1a190409480650fce151c69a87b90b321d9209dc7e70b32151c3dc408b82520e4402c80f3124e029c006401380d6019c36e8bd500421a3409485a5099e022c0628e910025022e27081290fce151c0454137818a06bc09484cf0b4a004e09580130205008609e813703360504010813a828735e400741418cd6003c03280690f1e083c123877c827b19ac0078065025e04f43c78f4f0ef904f6097866b00ca01a43ef813b8f1a01ac03386dd17aa1e443468641025201942a38d350f12165c3ae41379d16000a010c0650042003a097c66b001e0194034813a820b1ca4350866b0006003c0328069015a04bc08281371d1604ee6678794826f01ac03386dd17aa1a3433e866b0c82003c032819b018e1e442a38d3504de1e24567875c820b01ac03386dd025e2f5434681350336041209ac12900063a2c52b88050b320432082c68d0cfa1904094808320fa151c08287af0ce61e72097c39f0d1a19f4335812900061fe4745819b018e1e3c83e85470f5208dc3dd41298f92000a007c0030a4614c43c080030a6214bc28b86290f92003c0338069025e400c0cd900700061f2426a80e7200607a414f8777206a378c7728ed081ef019c03584670f55003e007800300d204a407b85810b0a16ac2d48629095240f42f082c1150215ac3ce83790f6503de00180f70b6104be001855d0f9104a6161800e823701ac0328d8c81e71a34320806700ca151c0794115a0fa1eba086c5470f7d040e36e868d00ce01ac08685470205043634685470f75041603380650ebe34d43d4410397aa1ef207bc7210d1a003c00180830a46040c16080f68207151c80640f78d1a151c33e800305d21e72079cd350ec1031e0328069042902de07185a70219020e4a68002801f000c4a6879f0006019403480830f16003c3e882dd0cda0c9c10a40838f3e000c3e480ad0fa2020c16e868f03e2381c0b982e10f99020e001806700d219cc3db80831d1502b62918002801f0194034811a8007040c00180ad0e92033c001806700ca04d4322866f020602b43bc800f0f1601940348249042502b60568003001e019c032874302ce033c09786470d3e335c3b940ad800602b405b81670e8102de125800321ee019c0328641026502b60cf824b00ca01a405b4003801e000c081806500d21d743b180ad0eb6067c05bc0f30b1604da056c00302061d8c007875d048e1d6a007c00f0896031c00780ad0b46000c081806700d6019403480f70302038c05b87f1009e1f2c3a7816b1cb2033c7018a3719d61ea43dd83fd03f2053205bc105100602dc3e6410580ce01ac03281b081ef02b400187690ece045439f40c7889e003a056c0ad001e040c0338065018e04a42ee80f70f6e0acc08287cb1a6a03546e140f7818e03dc607816b0c8e39c207bc129018e019c032813b0d06191c07b8134827703dc7954129815a004409480e9058a1eb2094c00f089602b408181290f6e1eec7ce87468253031c09d800f0bba168c0818d27090a0b143cf88130f4d031e056800f00061d842ee82b3018e041609d90ce818f040c001876300221dac3b38f9d0e7d02b600180ad018e151c34680110ed6280c39f40c7818e04a407bc011019e1d4a063c0ad00ce01a46078cd10c7d02b622d80030206019c06387630a8e1a4c323824f0e91022e3dc81730fd1020e0cd9006801f003c08187d700061dc4032806901061e6c667808b0ce1020e0568825001e01ac03280830c8a18fc35f868b0a8e1f1402c80110fde306c40b4083801e040c3eb800301061dc2056c00f02061f5c00187710b6e1cd4045c6470107303c0088816801f000c3b881030fae20340078c0f102e) (ReplayFast.packedGroup 6 0x24ca03bc029000a2334006801905de3d8c4618cbb00260e0c083807509263b6445f845f1e761bdc258407580520014466800d00320bbc7b18cbb020e004c1c1916501fd003600388910026001400680c51d7203fa034c8f31dc21c3c0ef857c801b01a4043849300260e0c2648eff02c600341f180291186001446685b71bb901a601488c9040a001c44882b900260e0c45a8005119a22a486880ff062a121c034807505d61044438407580260e0c65d81071db101a62628125070616dc0f28539016a0bbc0f58ee11b2e3d6438781a9034619dc2be401380d2079400988b5000a23342db80751f8e20fa03ac00711220b0c148828080d301a40ae80291186001c448801300d2066c00288cd056e16dc2b2822f00da01d406288a90e6e306a03ac8b5000a23342db883f1ab645845d28edb04aa041c71e82ea80d3001c44888f30101004e4358013068a001446680290b6e00646ad8fc48053001403a80690052004407f807710d603642238d5b01c602c40448099073200746878d0103fe081c6854077800e224403b808308920dca041c489012101de00888bf005220fc6ad8df500ed00a6008802900d222a403a8005119a001c44888bf01fe111c45a8083010a43ac165408582fa123415c8f550e061c1c36986e31d4d020e45f8447116a001403480ff000e22440be848d057222a4466830501060dec24b85e91921020e18282cd1c9a0fac40586a50d7100a6223808301922324003889102fa123403488a9000a233445a8315005201b48528107010a22fc5b18e5d1de502160348083208e00140d04029810601a482388d1119222a445a83150192001c448817d024a01d42558005010a273c3fa905101ca32ac5fe8cb30052068c0bb40859152001445f80ff190e2d8a041c007112205f42468f37000e224415c848d02fa053c0838005119a232403488a910d615043cb82ea80d301d40038891000a2334034808510d6022c46487970105022e003889100d20ae42f38428810b159c6414069891601d400388910bce01a404582eb05623d94464808d103e144c0718084811b0014466808b05d6001c44882b11eca20fc2db8f3d06e6114c29588b4811701a476d408582b22e52041c1b705dd01d603a8e57000a23342db871680eb066c03a819b000e224483e82bf10f101de03b82ea800b0014464807700ca0bba002c00711220014040c2c105d500160428879010220fc00388910bc2020c5408005011622a2002c083000e22442f085711502125c040883f1322245c00281e5117e0e0c309810917d9022e24b808b094e230a045c5bb07da19fc76d85bd024e1a546044085800e0b0c4484081800e2244161808081071444165408181020b2c28d885881030204435807705de001c44880830b9605e460e81708107001c44885e11502020470f88a909c23cf403b8ea5225a18dc45a81fd1d2a11bc18a8ec9187a2eea040c291000e0a044484077800e0b0444840759d860bba034c4471ab5016602c88c8800f001c45f85b90b7a1a84762817080cf3d8469b40598a4e2162007c8230a55001e0038639000e003c45a806705d623342db85bd0d421a1402c883f004f45842c8876c801f019c1758007004e23240088331027e233436c80090b6e003c435400780ce0bac01388c90b4a01a446685b70b7a19240038075033a095473380c911ba24e203ac6fb107e120c454801111863de40838009217221aa003c0690022019c17582c900ee01d437d8295000d01de0088069119a16dc2de868500ce0bac01388c904aa0974733826910f203246ad819b06a233ec66340698022019c175802711920b24267806900ea097414986d9000d01d601388c90b4a0672034c06705d6009c464855d099e1694241840b0fee02342418b3d0dfa073a033c0271192019c034806b81923b6a033c0671db501a600888c3090624e4182832b06620b34454861707d20e0c1d486bf101d019e6ad84870b76009c4648067119a01a4435856505760b42034c5bb0b7a1a542714067804e2324032c9e311e5009e01388a900ca22d418a88f10192356c03381590101019e243811880cb019427080090db23cf41a240658906009c45484e10022230c164837508920a7430b830f07060b5a013c485004e102c03282ef0b760eb4004886a80cb121400888c30c2e12a431c86d9070623340ab883e804f009c31c88cc804f138429b85b70b7a1a843428695004e0164177808500ea066c79e80c900c1016600882c50032235c43c4027802216dc2de86850592356c0038075058a0a4a009c19f10b1003e16483750be1001e071818106ea0e22001c003129a04a429b8003000e148c28b862909aa003c3cc80131d16039c1154013801e000c28b86290a46001c094873b0f29003e001800f0a2e18a42978129059216bc00980bf0539004e001800f002601940348ccf05ba19b2009c7750a62000a003c0070e42000c03580070d1204a400180130b563b340dd8c7d0a2e18a2009c06900ce401c0cd80031d160502003c027058a04a4009819b0106009c003800314ae166402c85b080d738143ce40278026066c04580830d1a151c00487ba8027000c013867d00260b140358009010501ae83e87a880b31b7400185830b5603da013c94d0d1a19f42a380268027020c20d808b00d60164009406b80d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3660338ac501b2079c7cc800481b30a74159825700a24584582856501b224ec58b40d980ce2b1402885f70d3223d40f74067825624940338b0501aa014476d80d7152a0afc5224067853a04942678121152a019c0908a95026e27e4095892515f207a452f8ef901b104960908a95026e27e40928b20824304dc4fc8051057e048452241378256249402885bd0d0a0b0454a8e0900f22c12095c12b05822a52095c1e902560a742b288f30336320a095c2d513f104964c381ee824302a40f74113935214cc14e800d08a22d32085cf2d0dea0cfa006c7c9026e0034291810b1352147c5a4410b801a148c089813720da250c28f88de801b253401681370226042c801819b024200345a1412197ea04ac477400d8242044c09b9003033616bc7618bf50cfa1a6467e800d11ea258a085c10b03f6043c873813721f6133c092410b899e15742d2810b021e039c121410b83f21574267810b200504de4a687c9026e157477a4137929a044c29188f902262fd40cd8a56826b124c03e8e7702a104be131890a822704bc09a87c9005a16bc011855d099e169415a83e52006039c3ec89111da20abc67981131f2104d63e486730e764322097c94d005a0b1a094c61301d104863e48eef0a5e145c2268c4b113a2f8c28e40c38a5e016a01ac5e105b616d2019c0ef006500b601681291d6e030c01a81ad02420b0c0e38c7d0f91048659c844d018704a4128802d1d1616bc4a685e102520adc061829105cd030e0bc802d02520adc2b2894d02423adc0618dfb0f9231f42738b39024a052424a412982521f22095d06d144904a6094802d099e01cc092412981860b040168e8b1d2a39ec11287c8824b23dc59c402d805a1f2208ec1511efa0552016c02d1c3e29f4016817904a200b42d7811c805b25343e482c10bc200b42b884d51dce060a016c0c3024a0d6c02d85b90a4616bc38b8e57005a29bc7968cf4824b0494294829c824f0be46f34125929a04943e485611de9049606182c10f921424357411d8572178449640c389520b042f087c9153604743e4812514fa05e415c856104a201ec18180c2824b2c7452b411d8b4a178408e8fa51dae1574093411d9d1604742d280110b5e116416182c1095210440948d3f0b960492094c5e1099a386409485e11d760b047bd8ecf15ba0dc2094c5e1082212a475d82c1058615946528125099e15ca092c5a509d6168432d8c94823b3a2c16085e1024a24e42748a390239049621783e5024a3e94093c2c3191d049685984831d6e42ea08ec32b06622402086c171021a07a208dcec312f1046687e8db11d95045608a811908a226042998ab88233253456b411588ae2b5c2988980821b0094619836f06c60474606410b81ce3b42082c23519c613c2081c31f1eb903fe2b18b4481ef03dc08180ff020616f434282c50209040e2dc85bb15421b6459f40f781ee040c0278ad7126a05ac0858b5101ee2b5c742858b0e32066c0d390031699042e07b8ad70206013c0b580cd0d32423a081c011167e16e407b8e8515ad03de07b8103020b2a8452f89ae82070d2415f80ff94ba02a44d740f78d0a0d242de40f38b4a3b1a001c0031d0101a61f6806881cb0fb4313871d200615ac337819b048103660cf8322818f149402d40b591723e7459d405b8166016c06380f301b202d407286730f91036606c80c501ee246c836800915f5036605980b51d16066c06c894d1e6241f451340d98b56036435787c881cb14c40a480e481ef1f242988517159226d2079c05b018e148c07987c90e76145c5ac40f3954a1cc44a68a6081cb269483688da818f016c05980e5018e02cc479819b1372146c0d182cb171e2d72072c0b3161e016c072844915be26e42938b5d099e03cc0cd824d0ac22cfc07b88f3155619cc8a682c5127a170c146852b01aa2e7207bc12b018a06ac555893d1f2e2d5a079d003017d03960598adf223626e41268e2680b702cc02d80e514262b7c07980ff01ee284c1258fd303ca040c801819b1c1d03fe07f80590595040e2c5810b01e303c46ff40ff95be284c2b880f7a2363a12079c0b30045039602d80b3016a008c3e48dfb12220ca47c840d98b52005453140b58a6207ba02dc0b3016a2c3c14e80d900b62a2a06cc29d01662c3c02882bf14760b7438b40b5816a03643e485310a2e01cc4da40d99372284c1248059059601cc5b08211018f0b0455540b5816a02fe4dc852716b902d629187c90a2e2d642b88c7d222e0d4c1608e128167114405982c908ae02cc0f4844b15f6225c06982c51d8a39bc54540b39576324c2258afb112e01444d08a3a81631c9c26589de811b0fbc403408b81a61b42044c16b0be10216042820b041a2f22042cbb104122eca041c43d1bdd020621e8d8a80ef068c5b640758a36238a02cc51b1371009e28d897c801b25ac28b8966800f00445b24005800e22440138005001a016424185a70582185c1618edf072d016601488c3004e43444548005119a00342db80ff0e3a1afc60d804701b20e6400c84491b0a3d8c1fd8dd2804f003424785a7000a233400388910bc22a9c43580590ac63dac53482ee80270c145b1400d801a20fc45a8005119a16dc013400d801a0014466802900323d8c177800711220ae40098383116a3cec65d86d70dc6041c03a84931db222fc22f807702c6) (ReplayFast.packedGroup 6 0x142016c55d093500a602d80ad00a2149401480ad00a200b41868079016603d40338952805b00b422580ad00a214cc4d24079805a112c014839f015a01e402880b50aca017c07a8519136902d605680510a6626ca059c0f502e1019e03c80d30fc235dc12b8c50805300b4227802d0bca00a415c8067016a02cc214802d0052266405f80c701850336292805081872aa403c8a6113422cea05fc0c7117102d60018029005a179451f80b3815a0144299899e80f300b4649805b80b602b403c805081630c9419b8a48811b1464028405b818e016a033c44b0059016e03380b500b600b416480b3017e2834058808d10c502fe01680b30052031449780c3005a02cc0668533017d03367ce80e08187013c59488b7061a0bda05acb5300b6283c00480b4815b1144016405b81ea092c02d89b300ce26c4046828680cf113c016c0c300b614cc4dc4029805a02b4033844f005102b6066800c805b016c06680d90c5e02b4016800d15be2cfc0b3808b0c6238ba06cc0ad127a03340e08c1f125503362238066815b113c033c0ad00ce00b40668a7f005a016c4868d211119033603380ad019a02b402d88db049a023441a40cd82d6031c02d83ef16fa12d412686f3019a25cc4d98065136d02fe22589a4815b00b456c806701d224dc45b81db1361019e05682c500cd02b6162810b015a14c453340ad821614c406c810b005a02fc56f8b5702d6093447a8119202a1a645098b3f0cfa149c0568b5c81b300b405f82c50f92446c53380d904ae284c8b08047167d042e02d852f137103d6299805a81b32b7c0448b56817f016c29988da80f314cc4c14059800604e2016c2c3005a019c05f8067005a299c49e8079142626e402c853f059601bc597903500e101e6033802d01b22cbc02d8a6704ae24f403c8b3f01aa0c3478340d980ce00b449e833d16ae299c02d810b0009019e227845100a2019c06c80e18a6605c206cc45100a2021446d810b12c1021622880718a660142033c45100a214cc4d8403b8a3214bc1654003800617142e480670b4a06cc01d8665031639d2033c07100ce000c06c85c70b4a17242d185c506fe0df404a8231079a3eb46b580f4805f00347884003a26e03842d285a3218203640178b7500062f5c1b7805109ea15d45ec850517a20e041b780d9024a2ecc5f883d11b4900be27a8003010a15dc2bd8bef0a0a2fa41b38051070200bc092c0490c3900be0f180d90b4a17242d185c5177e00bc5c68beb188a2e44118820d1dc63eb2042c0030af62de2026c511062d000e2d285a3115a04dc06c85c90b8a31cc1bb81250006384c82b85a50b460afc011400382760ddc09b80d90b4a168c2d3800d014a008c7d682c917662dcc5de8ba717622f0404d8233009a078c0ad83dd000603640428b871702081c5c1413b86ee16942ca85a30bb2141c86041258b4a16542d18124826f04dc09d85a50b2a168c8608ea10a1504f627a90c0827744e40384137826e2f7402480d90b4a17242d385c503663bdc332834107820c0a09bc19b0b4a06cc5bb8b7101b22f3410285a50b46169c0f186570c02183409b894d138a26bc18a852b13461c344718087171104de5b885a30b4e0034095cd9112d5049628590c081eb16942d1883281b3036412880d90b4a168c0d980671f5a0b645db40d981ea04942e285c9226e165404c834b01b104962d1828d0b4a169c0d98bb7001a3eb207ac0a3226e16942d18023014e026404f8205115a13d42d185a706b60d5414a8bf9196e2ea45f28bdf07a205d4311834d17ba2e7c35480f50c1a285c3858c2c81c3165406ccf4700e3168c2d288ac80cf169c006405180ce113c028844b00cd014614e805101b201c45808b0b059a3c5c36b8d3a80e3019c03884cd0b46393c070827b1a31038613b8e4e80a301c4033829d0bba01442da84111c45014614e80670bba0144663807103d203645898b0105860b144908ac1152203540b5824d1c69014603880671926019c129830701c2121c727829d00a21f642088c6d16f5038616680e3030207d455e8cec80e3019c22b806708960b340708067053a17740288f5d145e1e8c47e85b51b5231fc03840e181b229041228b0080e3019c14e844b03d201442d1805f1eba13347d280e103ea01c206cc51b03d101c616c8c0680a303642e685cb0b7e0a742ae872b00a227645618071025629ea038c0d900a20a742e685bf0b961cac1628a2b024a2762028c0511d0a01c2095c98703d101c62e685bf0b960a7439580d900ce0c1c2b189eb00a201c422789f0824b014405481e881b304940f480d90586014414e855d148602a44fb40d981b20a5c29b85cb053a3adc2b181e902fe019c0f4812b130e113c03489f082570a74033856b0ada1e8c4c389f481b30b0c2e685cb0b7e07a414e872b0ac603641608a2313aa2a1c47f806f0a7d03662e685bf0b961cac29b82c300a2036400c8a2301522752092c56505390366227806783de14c414e80d9124a019c562805102560aec2b2812505a22a52092c0d9124a014438e87010256159415d85a5024a2be43398b21026e345c7aa82cb099a04ec4aa8b1682773d5c1829060826f036436c8924825727e40338ac500a23a12092c0d9124a019c5628051053a031474289f881b3036412c80511cce0486067800481b32a5406c82c51489)) (q (ReplayFast.packedGroup 6 0xbe67ad81e682eb05d449842f7850e09ac014405186c60142176c36100a10bae1b7805085d30d9c028405780ae0142172c36900a10b8e1af805085c30db402842df87de014216ec45b09290b6e22d839885b3116c1cd411f88b6047a091c45b024500a623c802885af11ec01442d588fa00a2166c47f00510b2e1c8802885930e4c01442c788d600a2158c4690051045e08b8028855b105c01442a1883200a214fc48700510a762418028853712040144287882200a2055c5cd015503fe24780fe850b113c23a40ab8b9602aa081c565020632920ccc4cd03310a0e31c8028848317dc0f98699058a068c05482411fa1058600681608503001c13fc73b009909d62fb8699041e23d401741fd833e07aa059c0d7040d01760fe81f703fe017403f858b016509ce6a1805084cf031c13340e181c2072a135c4a90051099607b81e88003067c00081c484c70fa402842619c4e07fa128d0690169091e02e8e6503fd0916346867d1d862adc309400d801a44fa121c00d1c59001e0068006825700340954027801a009a07bc00d01ed057e006815e80eb003403a4005801a0012120c00d07490176006805c847b00341974161801a058205ec00d0179075600681d4831300340c44239801a0dd211bc00d0d4508ce00682ca845700345384227801a398a112c00d1a1108860068e20843f00346c7421d801a37c210dc00d1a8908560068dda842700343054211801a356a0dfc00d037d083e00688e6841b0034542420b801a2b92104c00d164d081e0068a508403003450041ff801a2b320fec00d166107e600688e283ef003449441f5801a25020f9c00d11d907c60068a3483df003452e41eb801a26fa0f4c00d1415079e0068a1883c700344f441db801a29b20e9c00d152d073e00689d6839b003451441c7801a2a820e2c00d13a5070600689148377003448341b7801a25f20dac00d134506c6006895a835700344c641a3801a23ea090c00d135d02d6006893480ef00343ff4047801a1e5c8828006802300340088aed008e0034002800d04b20a5c03b80b516d200445768949019e380c13580290d06191c86c8107058612a47678ead02ea0e5a05ac447001a004457681a3008f0b0455a401183560b140068077129229e40238b511e86395c05a8b690022446c38b40b5801a01dc4a4804714f22d447a1867d0d3223d44e54047801a111c5b48047001a288403b894902d60b240da8121016906ae00681ab03622da20d5c00d156a01dc4a4816b03562d442fc8e08835700346ed81ab036b003403b8089129106c60068ab5088e068e0068011005201dc4a4827316a101de006807715da06d40d14077801a272c00681b1036a2ad4479819b00ee159464141b1801a06d40d8411d891a00440a8811d00fa15a20dac00d036a0b0457641b5801a1b6488d85f70d3240da0d8cab514420b544e541ab808e28820d1c00d156a376c7428e650e5e16f451081630d161a1415d82d10b96228a0d0c9e70051067620580288333097405f4197849209344f24139817e023c56982b3011e07e409c400d8e661124006418b8ac221ea0abc2b90926055a0aec15d005105a623b802882cf3f04014413381ba4372098c0a31e890346186805081231234048844d07b101ae3998312800f00140358945019e001c574816701a206048698e65026216e45c981070052404407140d1800a01ac4a2800715d2059c00880290b723992035c06b000e008a035c0d100d501fe70d90f4800f001c1608132800f0b04003406b80524444369818a800f2ac40358b65000e05a40148945088e0662035cab104b216ec0cb80d100fe25140359161169906661398b4c832f00a455885bb0e6a1b5c0c5c00910ee2d32068c0d115d2121c36c8ab104b216ec89288f30e5e16f4732868b0d0a058c14d88a3040e0aec50e40d1832e062c068413382662ac20c5c00500122d34069818b090e045c3e040d1800a2d9402580d0832f12ac0034169858212ac00389ec82673e9c479406b966616ec099806b0706206424b910e80d716ec7ab830500d624e2099c5bb166616f43248029021204cc0378009143904ce09981691191061e58c802881a32d342558187128a05a4068819701c606045c98868832f0b040c54187969a061c55881938b760c620c3c4ab030d062e76d8ab0830f00640c581871439062e39d82c505820b2c0e68a73051a00044e2418785822ba436c90e9005103be0778c128307004401441278b6e1ce2001c003024d05fe001910082f3000c68c417780063af20bac0031dbd01fe001807e82e7000c1a1416f8006064a0b6c003154505760018ed682b7000c8c1415980063e1a0abc0031b7d05460018954829b000c0e94149800618d20a3c0030c79051600181868287000c7464141800629aa09fc0030cbd04ee00190228273000c679413780063522092c00307cd046e0018a308233000c16f410b8006189207ac00318e903b60018e1c81c3000c73c40d9800638ea063c0031c61030e00185d0817f000c2d040b58b1616dc5108aed0167247c13540ad8006166c781402184ba008203cc00901d9019e242802880b70144299805100761464801819b0aba133c07383e502361a0c36b85dd00b63054584845680b7000c1f283050aba26ac3928fdd11c200a42438b8b1f523cbc10e403b8076) (ReplayFast.packedGroup 6 0xac0028edb0b7a073c074820d0d4202ba07ec01501bd032e16f8cdc81770b7c6ee40779bba02ec0f3406b84360fec66440298052021a026c29b00d60134003406b84ae0a6c2dc80e700d601dc8b081f680ef01ac18a829b0b7212ac6c8871d034e1afc0078011070e27f42ba8f7480d7095c14d85b90956039c2e785cb016a045403b82090e5e04b46c8871d1cce1bc40078225033606a435f80cb002215bc26283871e1a08ec0f2830b139a08ba026c5b91b22066c39786f10b96004c008804d04120e1c7aa81a0809b095c1ff8d410341003e0108013000e039c035829b0b7216f402686a10d0a07dc10482011c12003c0e9406b81ce013c006821d11e10136073872f0e2e396c369804d03e63da40f4404d809a17042e5863715021cec1c18497056203f42f981c68043004c00380e703fe008410584890536083c08a85b907fe426a010c1ff01ce070400980070b960fb401081e3034e01bc035829d0b7214440c28ef1046501ae073820f022a0c54377905d21a900860098007004216ec13f820c804307fc07381c10026001c00490670229004e073801300d607040ff820b004216f480181090d0a078c08f8f61041900862dc85bb053a0082084c71d20061afc0cd90f11c020612035c01301ce0194097810900d606ec16281a2821303a416281da80d704bc0738013021201940b581310b720a7409a810f00d6073a087c5c104963f44087869f092e12ca09ac1bf07da082406a805c826305ac08485bd0d42084c169412f81ce004c084812f02620a742dc8d910336070c7bb83050436039c83482f9048d04c60738013021204bc098824b03ce37440f4413193c6368a097c5c103ea07dc0f983ed03da092c2dc826b021f176c2b587148213019400984cf01ce002416e8109011f453449f808f05923e52084c0e70026002416e84cf0b9e17040dd80e9021205ac143826b017e176c16682550a9e05940c540138912019400980218b96133c07380f30382083c0ff820d00420b3c45581e28043008439d849b03e208cc0e481aa80270194244829b021e16e407385bd0d0a004c08f812b837603540e3411f899e04e4202893e802716e438b86d30b7a1a142678e6704de09540cd81390386004c0e3410f80ca122414d85b90b7a1a1474280e703e607a40e78f4300d504261638515017d03f62f98465021202d2073c491053e16e42de87170d421b4c073800501da39b408a40ed9e2e0012073c48d053e16e42e5800b0b9e082c0748e8505a2079a072c201036a261c0e940bb9fa2082a055cd6f187e03f4695408780060b04011407d800606c416081e3049a094c162828d179e389a035c2c5038900a62ae800b80d60b0400182b502a2006403e81e500160e0c01480e50b72021c16280bb0baa03b408f81ed015502ee05d82328157071405581da80fb002c1c18003010e08cc15a81510032043c09e400b80fa000c01480e50b72021c15a8151058a006429b85bd0e6a1a143718467020e04bc15781cb04aa167400585550baa03b44988233027a0bd4881407d80060ad40a88019058201f426d80e71cf613b2073c003004502ee3c9813c80fb0ad40a88029000603942dc87350dc6119c0838a55092e01f4160801903f6079404382c5017617042ed854d023e039c09d411f8b721cbc11980070986071405e868703e102ee06185d504b501f60438003056a054400c85eb0aa2176c15385c1017e0564498813500fa02ec0a940e587fe0992043c0030582008c00182b502a20064162915918f900a61628003056a054400c8087005244b431b85710096454417d8eb3166e24c2055c1f101ca081a049c2330a3607aa043c2b50922045c0ce82d5025e161c1648a74805308cc224808c80070b1412e85370052159c04384930156045c15582a91ea6000c0538092815700a409b85d7056a124c043812b02a63a3c00482b50926021c0a98a830ace04c40228e4b1bc239dc1eb8c951a9d024e01883c880530024160802902560974134806b822e0a7c17b4029894e0024014817b05820a4c00280290bbe123415a8177025612fc1fc806b0672024c0558ae31a7100a6160825d0a6e04ac0048269022e0a7c014811f055a0e5a134c00704c316dc0a485b7070e09841058115062a3d5a130c3870b6e3dd42bb8e2684bb04ac14080108293052413042318a4e07aa0d6c3870b6e44443978e570de214ec708858f03ca09a40cd887a82570b04162812a83433ecc119412b851a04aa0a4c1ff049a06d2095c12b056a159403d8231056a15940d08673018a0b6c0a88011047e029c2db82611c4e0e1c4f7820a825706bc0d682b5034215940a886730022031416d82ff099a04ac12e81488257066c2db828d0256364410381f103b60fb41c3824d1be6029c6ec42ff833619cc00885b704660b1428d812a84bf15b47da823283430ad414f872b0bae0a7c08b82b5023e0684014859b05fe097a18bc51b0465097e2b2825f1f2a12bc278411f822e0a7c16b4091a182159415b8091067a0b0425382e7030624ec161811f1f72038c66f8d1508be05d46884313838a01bc103430f8a4e001a017c02f03f10b9e22382e7089e0842173c0c91742113c16182b902fa179c14882e6819f033c0fb42e781320b9a186c08d00e226f4470817105be413a183c2e91a490c0e5f982e91951))) (q (q (ReplayFast.packedGroup 6 0x8c76d80010011008e0018011004608cc2b28f611f65008e0c1838700063d54380880e8043000c00788f3033608c400385651f66024a00ac38719b627f2007c00d0006003c76d80010311003e0088a690005003600a800d000616ec397868b0126000c14b85610ae244c40f28128801b177c00a800d040a000401b800f02d9003600a8003001a008c048400d8bc200542b08003052e00342b882c30c6e05bc804400d802a0adc2b0800300020b0c11981db0b5a07ac0ea85b305e21a24006807b0489005600a802100060b9c71f867b004608cc8608bdb0d16060c001890300e9008e1738183052e15c426a82c31f4207940ba855a8043079c0fe88f30005005601180650007000c005800303a606dc18b81cf036e067c12480150ae2087c7e9807303ca0834078858b1c1d00560db830f039e06dc10a85bd0d0a442c2c782490e3a067c33782170e020044266801507460fb429d882101d1005610a81cf036e067c1248015060a073c0db819f04921ac438e85bd047a00840dd866f0d42032410680e7042e3f44275806d02c617340aa402181520b0c0e64015842a004439a871d1c1e1b042fd8f730751000e0148003002a00a400181b7043e040c0384015804e08ca001c2c100020b1400180110b6e00540c185bd0d0a00e40b08021070600ec01e80d710ea07c201ecf2b034500ee00185b70e3a1c0413a82371eae3d5405a8d91060a0c54119819b21d6001a010c5b70006060c0b085bd0d0a1cd43238021041e08dc1358d9103360a1c0b482cd0566172c713823f055608a2010c003056600ec01081c103e2095c143826b04da05a4166819b0b96041c15590631a69008679581a31a660a1c135802080773cac0f74015800600442db801500760e1c16280388077000c2db82dd05660984003872b058a00e42ea85b700061c7438082b30076385c083803d1c2207440f28233029a0aba01ec31b04bd00ee02782510229005600180110b6e0b1400a8565000e229c01cc0090165005616282b3002204fc00a82b31dba15ac0d64015802a081a014c0290b7200e439d85bd0d0a047c8604039805200040e391110da603b2016c5b9062a14447ab882d046500a60148281043d00a62b08029036e00b41648038805b00a40db8561005a00e631b8316805b00a40c180e903a60fb40db84cf0072006c1508141005a073401d820d051a07b41268be7014e2f3a01dc4cf0ac2178406c829f053a0ac40958a8103da03cc11981bd172d00e67ca90028053133c04740198052000c00c402b99f215dc6764021820e0b32009d0eb0465002e00980290032002c043856300fa00140108001058a03dc226820701a6034447840218002004c014801900fa001407b80d3054a060a009c2c5058200ac0098039038a068c0ed81f10042162c0444039858200ac000803903e607a40f381e30426405201cc2c10056004c12b802103820904160801304ae00842dc85b704d60bdc00881b900ea08ca010c02b000203dc06a916121a616e42db828704d60bdc0b48011020e0b2c69a806f00b9004e16080010072095c00981c1022a45842dc85b700ce008400840138056000400981f3044a079c4478f2a8027095c00080f70026458405481f8802716e42db80670022004c86f800680730b040158001046e068c0ed81f102d600e42dc85b700ce00441898013017a0d3a01cc001058207c401581db034605ac0e2823700fd00ae0c185b90056071474281f08057060c2dc800100563a140f48225054900ae0c185b9000204544d08004802b122c0264009841203540fb40018896012c22580150522112c00284490002111c6ba821b07f600240ca8c5905d2020a004c09d0892025422580050002111c6ba821b07f6344c5f380151b0203e469e8ae3087610f46b2814b02ce37dc6f7815f019e117c1718f568003112c0008449001200e406d842f088e0f9457f8019005600ea01cc07900033c7422384490072112c216801508120fec10d803f1b3e00f46368233001203843618001044e01aa01ec44b089200fc1fd821b17ce00f201fc44b002a0a4201cc0db01ba10bc10c402b802a1024527810b04cd0096634845f18dd005622580df081200540128325065600ec26680f5081d00960128447002a00fc06f84090056172c2248431016e133401c402b81be1024015801502fe13ca01fc0df005610240bf8b10804b00ac204801502fe037c20490dd01b6086200ac0df08120cdc09980df002a037c19b802507ca00fa012c2bf004900fe01f802b019200442db823c807f00ac008844701be0cdc00f8005081235d421883fb0b960a7416c8039099a293c27880e521020e8413c81050a0500e600885b70619009606f802b015e111c00280250072011401f80dd030208e407e807707c603fc14a822b00ae30ba03bc239066e070c00885b70b7a1a8403b4025815e037c19b8447081211246ba90dd030208e40128109052a02846c0402581be02bc19b8409088e437411c81811aea112400283fb0212361c61b802505da0202057c0df081202bc05c90dd01620e2c58340b981be02bc6ba844701fa060411c80b8821308e40c0800510da033c131815e817300141fd821b175e33dc067887302bd02be06f8409015e02e4636818d015f037c01580af162239ec2c940af858a032422380110b6e) (ReplayFast.packedGroup 6 0x2405283fb07820ef40a5805901850026011801509ce00b40018049004e046c489814509d2009400b823502460024063801302b601b401b822d012e01c40864009802e023411a8413086a10cc0568f95001201ac14782e90066377a016c023050e01a2013c2f500620a1c0a04003802e000c162805a804b005400b80010076009403081af16b602b4003802d004e0f942678559066a3662016c357099a0502013c02300762d6c00a81af002e029c11a800100ba10e413b800b066a046200ad003002a00ec04c80370aca2d6c162890e802b400c00a80370aca2d6c11482c5040500560119003002e000401082c504f600544bd800c802b30e4002809d005a2bd2006c0210002003401a80151c4d0066010803f01c6009c00c8c0503c2339a014c023004209ec61c803b014600a40298c28805f028c04c814a805b02542e585cd1f15001601f80e3000a019c4308ced005a077c673402d9a3a33b428081d919d10066010802c801b05c40068047135a16dc502400d82e2022c0698a03024e00f2003c27b004500160108005001a038c1258205007600fc5cc8ced03ba0142002c00d008e00140b8819f04de1a0c36b84210b120772002c005004200fc071800d040a013402280170046011c0458631020203ac003805500720b8418380191aee064421a82f306b2013c0cc802e801b015c037800d107a16dc742406f88e2146c077400d81de00348018026801b081400181b28017002c00640658246019484c406d80020bcc02484bd066a429a035c2eb0011014e2938052806701ac4ac824b006500ae02880ef005501a613b80be801b003463082e91bf101060348040802b0054184406b802a065a02dc01500b501a600a8f8280cf0054180400391fa000a032c2850005018600a822280bf3ccc001405d9942000a02cc0151ca1015e00a861e80a7005441c4051802a30aa027c0151295013600a8d02809717740014047802a0452022c01511a900fe00a8180807b00544c5403b802a094a01cc015051500d600a8984806700544c4402f802a25b2016c0151f2630aa014c2bb01320552012c0c1002b000c2f28035005a009400a855d02ba16e40f640158582000c0178001002a02144b84015800600040178a9f005a00d42f282b908520084027880f11e616f435f870103361a54014899d135a443c24b80150a7a254200ac003005e00b401a85e5057210a4000899d171644347cd829f09820c1400a402980060004017802d006a179415c842911e6066c54f8025015200a44fd851b171e2c92014c001005e2a7c0108029009d00960018023005a00d42f282b9085200bc0008021009e0a244af8a47004a28942dd8028804b00b401a8021004a15947cf4025800600bc0008023005a00d42f282b908520a244af80250a362962016c003010a000c0168035005e0004010804f00460a24019895f11b23cac34186f708a2032a016c02d000500d601a8527005e00040894035800611440178001019a26a2017c003005e16e42dd803901a600ec06482ef05720a7c08b8035029d00ee01780390b760004160887e8073162c2c48f0a805f000c39c80d3005b02140b8402980d2284488740278a4e3dba012c00300460a24000805f0006008c14480528047393c001400980460144004402398ce318c22f8c228043113c0014019980a0b8407d401788a2000a009c04902fd00462dc807100220d1c05d89ba802322c406688de801f02ac17082e31881003617082e318c9002e17582e500a23172004c025184d001e069808b002d001604280038002000c0038005094e31c2002c0070bbe000c0028059001500160048211000e060c002800d030616e40c981bb03ae0832006c1c7022a1fec05a4009800e177c0028003026e002400682650006177c09b8009030616e400781cf1d0a0832007c0d31c92060a006c17d0019001e002800701a6000c0938739002216e41414007800a013c07b81e9000e084405a80031db6434c0e3824f020e0b140f780d70b72061a003c003018a001c0018019038e16ec76d88f30e5e03240cd81a70d1601840f4400d8bbe04dc7d2815705720472004c147008d000e01080010006001c293800f0241000e00080030012003410440098aca004c75b80090002000c2dd84ab0e5e1a2c011856b207a09ac30982dd03ca231a011c00907da159400980031dc21c3c15b82970afa08fc5ad806504063d84114402180060004010800d03d100860018001001a03da009c001000616ec0a48013000616ec14b80090e2e395c761819b00420fb438e86bf01ee07a401b8023002227f41c38305183601b467282208047004c00180650441004e01180030b76002438b8e571d86066c12c8e6700420fb438e87010d7e004c0088065000e069401685cb0b9a158454c82248047000c2dd80090e2e395c761819b00420fb438e87010d7e04540118011002727f41c38305062a3d5400980068047045400185bb00121c5c72b8ec300420194003802d034e15840f140218006008400681148043000c12c85bb001216f43508021001e02d473388f5005d008613580e70012000c12c85bb0b7a1a8438e86bf1cce0324010810705ae0e0c60d806d2126052a010c8370005003e001800d8b7621a40024009801e003400880210306002400388a7048500262ef8003057a)) (q (ReplayFast.packedGroup 4 0xc00b80090672353c002800d088a09ac0328a15094236a4010850b001e00fc00c800707820432007c0050a160004001801700120ce46a7826b00ca28542508da9005e30e4199400d8006000400b80091a9e285425083391b52166c2cf8287054605e403280430017001c24980290665001e00080170006002450a84a11b520014010803f00320c0c18840038046001400b80010042012c138800b014202941fd80a70136000c139800f023605140168065000e167c13d8179001a05cc0d9814b040a1c6c028400f8b36001e0118005000e002c0018021002e026c05383fb014a012c050800104e209f422285d90a1a00340b981b3040a017c38d802a801b001400b804b0016028405282730006008405383fb187205c4028800f026e0102005c023000a005c010800b012a02747b3809f00c608d400e801b003e0054006859b000e0b1413e84450bb209ac286812309be052c02c811100210036011802d002e00140058235002a018c00d809f1ece027404a8021058a09dc13d8123017e05e40a5843300b20044088805c800b008c00b804b05fa09dc0a140038012000c0128015002e000401083fb0136454c14c8563031e133402e82c504d6080c2dc80310796422424980050019002600a80170042012c27384e90236244c01682c50246) (q (ReplayFast.packedGroup 1 0xe4011800304f60002001c27d0045000600680030002005c0048d4f142a128419c8da9000a11141358065000e167409280430bb2143400540078002) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29359 : (runProg 6 (evenMask 217) (s29359,get4 s29359 0) p29359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h56 h64 h72 h76 h84 h90 h95 h107 h108 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4583,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5266,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u57 Z2091 57),Z6726,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3352⟩,⟨⟨Z290,(R Z4819 u76 76),Z290,Z290⟩,⟨(R u95 Z1378 95),Z5514,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2377 126),Z6893,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3568⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4969,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),Z5667,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z7089,Z2652,Z2652⟩,Z3801⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5117 u84 84),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1867 u116 116),Z6046,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2939 57),(R Z7448 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4701,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,Z5308,Z1113,Z1113⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6767,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4847 u76 76),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R Z1472 u30 30),Z5549,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6927,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3619⟩,⟨⟨(R Z650 u69 69),Z4997,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1743,Z5703,Z1743,Z1743⟩,⟨(R u52 Z2676 52),(R Z7192 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3859⟩,⟨⟨Z877,(R Z5142 u84 84),Z877,Z877⟩,⟨Z1925,Z6247,Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7540,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,Z4321⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4751 u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1183,Z5449,Z1183,Z1183⟩,⟨(R u107 Z2230 107),Z6799,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3452⟩,⟨⟨(R u65 Z428 65),(R Z4883 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5593,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2507,Z6986,Z2507,Z2507⟩,Z3677⟩,⟨⟨Z684,Z5040,Z684,Z684⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨(R Z2744 u54 54),Z7267,(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z940,(R Z5178 u84 84),Z940,Z940⟩,⟨Z1963,Z6390,Z1963,Z1963⟩,⟨(R u126 Z3202 126),Z7612,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4403⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4774 u76 76),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 Z1277 121),Z5482,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2316 u46 46),Z6858,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3519⟩,⟨⟨(R Z488 u76 76),(R Z4916 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1642 95),Z5632,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2560,Z7061,Z2560,Z2560⟩,Z3738⟩,⟨⟨(R u7 Z723 7),(R Z5094 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z5833,Z1822,Z1822⟩,⟨(R u126 Z2807 126),Z7347,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4067⟩,⟨⟨(R u52 Z986 52),Z5240,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1997 7),(R Z6546 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7718,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩,Z4505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4635,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z5273,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6737,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3359⟩,⟨⟨(R Z298 u69 69),(R Z4826 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1427,Z5522,Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z6898,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3574⟩,⟨⟨Z609,Z4979,Z609,Z609⟩,⟨Z1717,Z5681,Z1717,Z1717⟩,⟨(R (R Z2661 u116 116) u123 123),Z7107,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3809⟩,⟨⟨(R u65 Z840 65),(R Z5122 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2943 57),Z7468,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4199⟩⟩,⟨⟨⟨Z35,(R Z4734 u76 76),Z35,Z35⟩,⟨Z1124,Z5429,Z1124,Z1124⟩,⟨Z2171,Z6779,Z2171,Z2171⟩,Z3422⟩,⟨⟨(R u72 Z386 72),(R Z4857 u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u95 Z1485 95),Z5562,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6936 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3644⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨Z1750,Z5725,Z1750,Z1750⟩,⟨(R u52 Z2680 52),Z7197,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3864⟩,⟨⟨(R u26 Z884 26),(R Z5151 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6310 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z7556,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4331⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4756 u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1195 56),Z5456,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6812,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3458⟩,⟨⟨Z440,(R Z4892 u76 76),Z440,Z440⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨(R u57 Z2521 57),(R Z6996 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3691⟩,⟨⟨Z696,Z5052,Z696,Z696⟩,⟨(R Z1787 u43 43),Z5774,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2755,Z7293,Z2755,Z2755⟩,(R Z3999 u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5185 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1974,Z6450,Z1974,Z1974⟩,⟨(R u126 Z3206 126),(R Z7645 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4780 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5488,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2323,Z6869,Z2323,Z2323⟩,Z3527⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4930,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1659,Z5641,Z1659,Z1659⟩,⟨Z2605,Z7069,Z2605,Z2605⟩,Z3752⟩,⟨⟨Z771,(R Z5098 u84 84),Z771,Z771⟩,⟨(R u52 Z1830 52),Z5848,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2821 u120 120),Z7383,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4091⟩,⟨⟨Z1032,Z5245,Z1032,Z1032⟩,⟨Z2041,Z6634,Z2041,Z2041⟩,⟨Z3317,(R Z7743 u28 28),Z3317,Z3317⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4655,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5288,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6743,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3376⟩,⟨⟨(R u7 Z316 7),(R Z4836 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5527,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6911,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3594⟩,⟨⟨Z625,Z4985,Z625,Z625⟩,⟨Z1725,Z5687,Z1725,Z1725⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z7131 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3829⟩,⟨⟨(R u65 Z849 65),(R Z5130 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,Z6082,Z1905,Z1905⟩,⟨(R u57 Z2947 57),Z7478,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4739 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z5437,Z1128,Z1128⟩,⟨Z2187,Z6785,Z2187,Z2187⟩,Z3433⟩,⟨⟨(R u1 Z398 1),(R Z4863 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),Z5575,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6941,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5016,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1755,Z5736,Z1755,Z1755⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z7217 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3874⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5165 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6354,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7582,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4761 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u72 Z1222 72),Z5462,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6833,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3475⟩,⟨⟨Z453,(R Z4906 u84 84),Z453,Z453⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5610,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2541 121),Z7024,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨Z702,(R Z5063 u84 84),Z702,Z702⟩,⟨(R u107 Z1793 107),Z5784,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2764,Z7301,Z2764,Z2764⟩,(R Z4019 u76 76)⟩,⟨⟨Z971,Z5218,Z971,Z971⟩,⟨(R u7 Z1984 7),Z6506,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7667,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,Z4447⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4802 u76 76),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1341,Z5495,Z1341,Z1341⟩,⟨Z2334,Z6884,Z2334,Z2334⟩,Z3533⟩,⟨⟨(R Z518 u43 43),Z4953,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1674 1),Z5656,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,Z7074,Z2611,Z2611⟩,Z3757⟩,⟨⟨(R Z780 u8 8),(R Z5105 u84 84),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1845,(R Z5915 u28 28),Z1845,Z1845⟩,⟨(R u127 Z2862 127),Z7412,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4115⟩,⟨⟨Z1047,Z5251,Z1047,Z1047⟩,⟨(R Z2052 u8 8),Z6713,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3323,(R Z7753 u28 28),Z3323,Z3323⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4842 u76 76),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1464,Z5543,Z1464,Z1464⟩,⟨Z2403,Z6920,Z2403,Z2403⟩,Z3615⟩,⟨⟨Z644,Z4992,Z644,Z644⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7147,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3835⟩,⟨⟨(R u65 Z856 65),(R Z5134 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6127,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2953 121),Z7506,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4745 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),Z5444,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6793,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3443⟩,⟨⟨(R u65 Z421 65),(R Z4877 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1542 126),Z5588,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2491 108),(R Z6961 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3671⟩,⟨⟨Z679,Z5030,Z679,Z679⟩,⟨Z1759,Z5761,Z1759,Z1759⟩,⟨Z2735,(R Z7249 u28 28),Z2735,Z2735⟩,Z3878⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5170 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R Z6363 u28 28),Z1957,Z1957⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4379⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4766 u76 76) u84 84),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5468,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6843 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3503⟩,⟨⟨Z462,(R Z4911 u84 84),Z462,Z462⟩,⟨(R u95 Z1637 95),Z5625,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2548 121),Z7047,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u7 Z710 7),(R Z5068 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5823,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2770 u125 125),Z7326,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u52 Z977 52),Z5235,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1992 7),Z6530,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7691 u28 28),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩,Z4475⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z4811 u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨(R Z2344 u125 125),Z6888,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3547⟩,⟨⟨Z547,Z4960,Z547,Z547⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2623 52),Z7081,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3763⟩,⟨⟨(R u72 Z798 72),(R Z5110 u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨(R u108 Z1853 108),Z6010,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2888 56),Z7438,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4139 u84 84)⟩,⟨⟨Z1058,Z5256,Z1058,Z1058⟩,⟨(R u72 Z2074 72),Z6720,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3333,Z7798,Z3333,Z3333⟩,Z4567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4623,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5269,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2093 57),Z6732,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3353⟩,⟨⟨Z291,(R Z4820 u76 76),Z291,Z291⟩,⟨(R u95 Z1379 95),Z5515,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2380 126),Z6894,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3569⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4971,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1706,Z5668,Z1706,Z1706⟩,⟨Z2655,Z7096,Z2655,Z2655⟩,Z3805⟩,⟨⟨Z811,(R Z5119 u84 84),Z811,Z811⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7450 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5419,Z1115,Z1115⟩,⟨(R (R Z2161 u46 46) u58 58),Z6772,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4849 u76 76),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R u95 Z1475 95),Z5559,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u107 Z2428 107),Z6931,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3620⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4998,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1744,Z5710,Z1744,Z1744⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7194,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3860⟩,⟨⟨(R u26 Z879 26),(R Z5146 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1928,Z6271,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7546,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4323⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4753 u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,Z5450,Z1184,Z1184⟩,⟨(R u107 Z2233 107),Z6800,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3454⟩,⟨⟨(R u65 Z430 65),(R Z4887 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5594,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u57 Z2509 57),(R Z6993 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3679⟩,⟨⟨Z686,Z5042,Z686,Z686⟩,⟨Z1764,Z5769,Z1764,Z1764⟩,⟨Z2745,Z7272,Z2745,Z2745⟩,(R Z3983 u76 76)⟩,⟨⟨Z943,(R Z5179 u84 84),Z943,Z943⟩,⟨Z1971,(R Z6410 u28 28),Z1971,Z1971⟩,⟨(R u126 Z3203 126),Z7618,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4407⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4776 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1279 121),Z5483,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),Z6863,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3521⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4919 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1643,Z5634,Z1643,Z1643⟩,⟨(R u52 Z2576 52),Z7062,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3739⟩,⟨⟨Z758,(R Z5095 u84 84),Z758,Z758⟩,⟨(R u52 Z1824 52),Z5839,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2815 126),(R Z7356 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4071⟩,⟨⟨(R u52 Z989 52),Z5241,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2030,(R Z6547 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3302 126),Z7720,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4507⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4641,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1082,Z5275,Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z6738 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372⟩,⟨⟨(R u7 Z308 7),(R Z4828 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5524,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z6900,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩,⟨⟨Z620,Z4981,Z620,Z620⟩,⟨Z1718,Z5682,Z1718,Z1718⟩,⟨(R (R Z2663 u116 116) u123 123),Z7112,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R Z5123 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z6063 u28 28),Z1894,Z1894⟩,⟨(R u57 Z2944 57),Z7469,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4736 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,Z5431,Z1125,Z1125⟩,⟨(R u108 Z2173 108),Z6780,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3425⟩,⟨⟨Z387,(R Z4860 u76 76),Z387,Z387⟩,⟨(R u95 Z1487 95),Z5564,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2454,Z6938,Z2454,Z2454⟩,Z3645⟩,⟨⟨Z657,Z5013,Z657,Z657⟩,⟨Z1752,Z5726,Z1752,Z1752⟩,⟨(R u52 Z2681 52),Z7207,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3866⟩,⟨⟨Z887,(R Z5152 u84 84),Z887,Z887⟩,⟨(R Z1946 u46 46),(R Z6311 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3022 57),(R Z7568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4339⟩⟩,⟨⟨⟨Z87,(R (R Z4757 u76 76) u84 84),Z87,Z87⟩,⟨(R u56 Z1197 56),Z5457,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6823,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3469⟩,⟨⟨(R u26 Z446 26),(R Z4896 u76 76),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5602,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R u57 Z2524 57),Z7010,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3692⟩,⟨⟨Z699,(R Z5060 u84 84),Z699,Z699⟩,⟨Z1788,Z5775,Z1788,Z1788⟩,⟨Z2757,Z7295,Z2757,Z2757⟩,(R Z4003 u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5188 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1975,Z6471,Z1975,Z1975⟩,⟨(R u126 Z3207 126),(R Z7646 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5489,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2328,Z6871,Z2328,Z2328⟩,Z3528⟩,⟨⟨Z493,Z4931,Z493,Z493⟩,⟨(R u1 Z1663 1),Z5645,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u116 116),Z7070,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3753⟩,⟨⟨Z774,(R Z5100 u84 84),Z774,Z774⟩,⟨Z1831,Z5855,Z1831,Z1831⟩,⟨Z2825,Z7398,Z2825,Z2825⟩,Z4095⟩,⟨⟨Z1038,Z5247,Z1038,Z1038⟩,⟨(R u56 Z2042 56),Z6654,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3318,(R Z7747 u28 28),Z3318,Z3318⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4659,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5290,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6751,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3378⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4838 u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5528,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2394 126),Z6912,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3595⟩,⟨⟨Z631,Z4986,Z631,Z631⟩,⟨Z1726,Z5688,Z1726,Z1726⟩,⟨(R u52 Z2669 52),(R Z7132 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3830⟩,⟨⟨(R u65 Z851 65),(R Z5131 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z6111,Z1914,Z1914⟩,⟨(R (R u57 Z2948 57) u58 58),Z7490,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4741 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5439,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6786,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3437⟩,⟨⟨(R u1 Z405 1),(R Z4864 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1535 126),Z5579,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6951,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5017,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7221,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3875⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5166 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1951,Z6358,Z1951,Z1951⟩,⟨(R u108 Z3116 108),(R Z7589 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4355⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5465,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2279 108),(R Z6840 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3489⟩,⟨⟨(R u26 Z456 26),(R Z4907 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5611,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z7026,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨Z703,(R Z5065 u84 84),Z703,Z703⟩,⟨Z1794,Z5817,Z1794,Z1794⟩,⟨(R Z2766 u125 125),Z7302,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4023 u76 76)⟩,⟨⟨Z973,Z5220,Z973,Z973⟩,⟨(R u7 Z1986 7),Z6510,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3245 127),Z7673,(R u127 Z3245 127),(R u127 Z3245 127)⟩,Z4451⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4805 u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5497,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2336,Z6885,Z2336,Z2336⟩,Z3534⟩,⟨⟨(R Z519 u43 43),Z4954,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1689 65),Z5657,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),Z7075,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3759⟩,⟨⟨(R Z782 u8 8),(R Z5107 u84 84),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u108 Z1846 108),Z5974,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z7413 u28 28),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,(R Z4123 u84 84)⟩,⟨⟨Z1049,Z5252,Z1049,Z1049⟩,⟨Z2067,Z6715,Z2067,Z2067⟩,⟨Z3325,(R Z7754 u28 28),Z3325,Z3325⟩,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4679,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5299,Z1105,Z1105⟩,⟨Z2136,Z6758,Z2136,Z2136⟩,Z3385⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4843 u76 76),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5544,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2405,(R Z6922 u28 28),Z2405,Z2405⟩,Z3616⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4994,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1736,Z5694,Z1736,Z1736⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7158,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3837⟩,⟨⟨Z864,(R Z5136 u84 84),Z864,Z864⟩,⟨(R Z1922 u69 69),(R Z6130 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2961 121),(R Z7512 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4746 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z5446,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6795,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3445⟩,⟨⟨(R u65 Z422 65),(R Z4878 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),Z5590,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2497 108),Z6965,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3672⟩,⟨⟨Z680,Z5031,Z680,Z680⟩,⟨Z1760,Z5762,Z1760,Z1760⟩,⟨(R Z2740 u54 54),(R Z7251 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3879⟩,⟨⟨Z917,(R Z5172 u84 84),Z917,Z917⟩,⟨Z1960,Z6370,Z1960,Z1960⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4383⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4771 u76 76),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 Z1248 57),Z5469,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z6847 u28 28),Z2295,Z2295⟩,Z3505⟩,⟨⟨Z473,(R Z4913 u84 84),Z473,Z473⟩,⟨(R u95 Z1638 95),Z5626,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 Z2550 121),Z7048,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩,⟨⟨(R u7 Z714 7),(R Z5071 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z5824,Z1818,Z1818⟩,⟨(R Z2771 u125 125),Z7332,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u52 Z980 52),Z5236,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1993 7),Z6531,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7706,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,Z4483⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4813 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u95 Z1372 95),Z5509,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2345 u125 125),Z6889,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3563⟩,⟨⟨Z548,Z4964,Z548,Z548⟩,⟨(R u65 Z1698 65),Z5664,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z7083,Z2632,Z2632⟩,Z3778⟩,⟨⟨(R u72 Z799 72),(R Z5111 u84 84),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨(R u108 Z1855 108),Z6030,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 (R u52 Z2897 52) 56),(R Z7445 u28 28),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R Z4147 u84 84)⟩,⟨⟨Z1067,Z5258,Z1067,Z1067⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6721 u28 28),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3335,Z7803,Z3335,Z3335⟩,Z4571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4627,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z6733,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3355⟩,⟨⟨Z292,(R Z4821 u76 76),Z292,Z292⟩,⟨Z1381,Z5519,Z1381,Z1381⟩,⟨(R u126 Z2382 126),Z6895,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3570⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4972,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨Z2658,(R Z7097 u28 28),Z2658,Z2658⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5120 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,Z6055,Z1874,Z1874⟩,⟨(R u57 Z2941 57),Z7461,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,Z5421,Z1119,Z1119⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6773,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z4851 u76 76),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R u95 Z1476 95),Z5560,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u127 Z2430 127),Z6932,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3632⟩,⟨⟨Z652,Z5000,Z652,Z652⟩,⟨Z1746,Z5712,Z1746,Z1746⟩,⟨(R u56 (R u52 Z2678 52) 56),Z7195,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3861⟩,⟨⟨(R u26 Z881 26),(R Z5149 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1931,Z6275,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7552,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4325⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4754 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1189 56),Z5452,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6807,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3455⟩,⟨⟨(R u65 Z431 65),(R Z4889 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5596,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u57 Z2512 57),(R Z6994 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨Z687,Z5045,Z687,Z687⟩,⟨Z1768,Z5770,Z1768,Z1768⟩,⟨Z2748,Z7278,Z2748,Z2748⟩,(R Z3991 u76 76)⟩,⟨⟨Z958,(R Z5181 u84 84),Z958,Z958⟩,⟨Z1972,(R Z6411 u28 28),Z1972,Z1972⟩,⟨(R u126 Z3204 126),Z7620,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4777 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1280 121),Z5484,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u46 46),Z6864,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3522⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4924,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1650,Z5636,Z1650,Z1650⟩,⟨(R (R Z2585 u54 54) u58 58),Z7063,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3741⟩,⟨⟨Z761,(R Z5096 u84 84),Z761,Z761⟩,⟨Z1825,Z5841,Z1825,Z1825⟩,⟨(R u126 Z2816 126),(R Z7357 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4079⟩,⟨⟨Z1023,Z5242,Z1023,Z1023⟩,⟨Z2032,(R Z6550 u28 28),Z2032,Z2032⟩,⟨(R u126 Z3303 126),(R Z7741 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4643,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z5285,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨(R u7 Z314 7),(R Z4830 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5525,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6905,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3591⟩,⟨⟨Z621,Z4983,Z621,Z621⟩,⟨Z1723,Z5683,Z1723,Z1723⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7118 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3824⟩,⟨⟨(R u65 Z845 65),(R Z5125 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z6078,Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z7474,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4737 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,Z5432,Z1126,Z1126⟩,⟨(R u108 Z2175 108),Z6782,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3427⟩,⟨⟨(R u1 Z389 1),(R Z4861 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,Z5567,Z1490,Z1490⟩,⟨Z2463,Z6939,Z2463,Z2463⟩,Z3647⟩,⟨⟨Z663,Z5014,Z663,Z663⟩,⟨Z1753,Z5728,Z1753,Z1753⟩,⟨(R u52 Z2682 52),Z7209,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3868⟩,⟨⟨Z897,(R Z5153 u84 84),Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),Z6327,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7572,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4758 u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1200 56),Z5458,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6829 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3471⟩,⟨⟨(R u26 Z450 26),(R Z4899 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5606,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2535 121),Z7016,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨Z700,(R Z5061 u84 84),Z700,Z700⟩,⟨(R Z1790 u43 43),Z5777,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2758,(R Z7297 u28 28),Z2758,Z2758⟩,(R Z4007 u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5210,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1976,(R Z6494 u28 28),Z1976,Z1976⟩,⟨(R u126 Z3208 126),(R Z7651 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4439⟩⟩,⟨⟨⟨Z247,(R Z4800 u76 76),Z247,Z247⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5492,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2330,Z6873,Z2330,Z2330⟩,Z3530⟩,⟨⟨Z514,Z4935,Z514,Z514⟩,⟨(R u1 Z1666 1),Z5648,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u116 116),Z7071,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3754⟩,⟨⟨Z777,(R Z5102 u84 84),Z777,Z777⟩,⟨(R u52 Z1834 52),Z5858,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 Z2826 56),(R Z7401 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4103⟩,⟨⟨Z1044,Z5248,Z1044,Z1044⟩,⟨(R u56 Z2044 56),Z6655,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3321,(R Z7748 u28 28),Z3321,Z3321⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5292,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6753,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3380⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R Z4839 u76 76),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5530,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2396,Z6918,Z2396,Z2396⟩,Z3596⟩,⟨⟨Z632,Z4989,Z632,Z632⟩,⟨Z1729,Z5689,Z1729,Z1729⟩,⟨(R u52 Z2670 52),(R Z7134 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3832⟩,⟨⟨(R u65 Z853 65),(R Z5132 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6114,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2951 121),(R Z7491 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4743 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z5441,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6787,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3439⟩,⟨⟨(R u65 Z415 65),(R Z4866 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1536 126),Z5582,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6953,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5019,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨(R u52 Z2686 52),Z7232,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3876⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5167 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1952,Z6359,Z1952,Z1952⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7590 u28 28),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩,Z4363⟩⟩,⟨⟨⟨Z141,(R (R Z4763 u76 76) u84 84),Z141,Z141⟩,⟨Z1235,Z5466,Z1235,Z1235⟩,⟨(R u108 Z2280 108),(R Z6841 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3498⟩,⟨⟨(R u26 Z459 26),(R Z4908 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u95 Z1633 95),Z5612,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u121 Z2544 121),Z7042,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3712⟩,⟨⟨Z704,(R Z5066 u84 84),Z704,Z704⟩,⟨(R u107 Z1799 107),Z5819,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2767 u125 125),Z7320,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4027 u76 76)⟩,⟨⟨(R u52 Z974 52),Z5223,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1987 7),Z6511,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7675,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩,Z4455⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4807 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5499,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2339,Z6886,Z2339,Z2339⟩,Z3545⟩,⟨⟨(R u107 Z535 107),Z4956,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1692 65),Z5658,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7076,Z2613,Z2613⟩,Z3760⟩,⟨⟨(R Z783 u8 8),(R Z5108 u84 84),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1848,Z5986,Z1848,Z1848⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7417,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,(R Z4131 u84 84)⟩,⟨⟨Z1054,Z5253,Z1054,Z1054⟩,⟨(R u72 Z2069 72),Z6716,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3326,(R Z7756 u28 28),Z3326,Z3326⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4687,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,Z5301,Z1107,Z1107⟩,⟨Z2145,Z6759,Z2145,Z2145⟩,Z3386⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4844 u76 76),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5546,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2423 u43 43),Z6925,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3617⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4995,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1740,Z5696,Z1740,Z1740⟩,⟨(R u52 Z2674 52),Z7176,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3840⟩,⟨⟨(R u26 Z869 26),(R Z5138 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6131 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2962 121),Z7516,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4315⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4747 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),Z5447,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3446⟩,⟨⟨(R u65 Z424 65),(R Z4879 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1547 u90 90),Z5591,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u108 Z2498 108),(R Z6972 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3674⟩,⟨⟨Z681,Z5034,Z681,Z681⟩,⟨Z1761,Z5764,Z1761,Z1761⟩,⟨(R Z2741 u54 54),(R Z7252 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3881⟩,⟨⟨Z926,(R Z5173 u84 84),Z926,Z926⟩,⟨Z1961,Z6374,Z1961,Z1961⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z7596 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,Z4391⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4772 u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2308,Z6856,Z2308,Z2308⟩,Z3506⟩,⟨⟨Z484,(R Z4914 u84 84),Z484,Z484⟩,⟨(R u95 Z1639 95),Z5628,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u121 Z2551 121),Z7054,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3735⟩,⟨⟨(R u7 Z716 7),(R Z5090 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z5826,Z1819,Z1819⟩,⟨(R u126 Z2803 126),(R Z7333 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4055⟩,⟨⟨Z982,Z5237,Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z6538 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7712,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩,Z4491⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4814 u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u95 Z1373 95),Z5511,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2346 u125 125),Z6890,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3564⟩,⟨⟨Z551,Z4966,Z551,Z551⟩,⟨(R u65 Z1701 65),Z5665,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z7084,Z2633,Z2633⟩,Z3780⟩,⟨⟨Z800,(R Z5113 u84 84),Z800,Z800⟩,⟨(R u108 Z1859 108),Z6031,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7446 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4151 u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5262,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2083,Z6723,Z2083,Z2083⟩,Z3337,Z4575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4631,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,Z5271,Z1077,Z1077⟩,⟨(R u57 Z2102 57),Z6735,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3357⟩,⟨⟨Z293,(R Z4824 u76 76),Z293,Z293⟩,⟨(R Z1391 u123 123),Z5521,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2384 126),Z6896,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3572⟩,⟨⟨Z599,Z4977,Z599,Z599⟩,⟨Z1713,Z5680,Z1713,Z1713⟩,⟨(R (R Z2660 u116 116) u123 123),Z7101,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3808⟩,⟨⟨(R u1 Z823 1),(R Z5121 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z6058,Z1879,Z1879⟩,⟨(R u57 Z2942 57),Z7463,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4195⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4733 u76 76) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1123,Z5423,Z1123,Z1123⟩,⟨(R u108 Z2164 108),Z6774,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3417⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4853 u76 76),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R u95 Z1484 95),Z5561,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6934,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3642⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨Z1749,Z5715,Z1749,Z1749⟩,⟨(R u56 (R u52 Z2679 52) 56),Z7196,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3863⟩,⟨⟨(R u26 Z882 26),(R Z5150 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1937,Z6294,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7554,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4755 u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z5454,Z1193,Z1193⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3456⟩,⟨⟨Z436,(R Z4890 u76 76),Z436,Z436⟩,⟨(R u95 (R (R Z1600 u79 79) u87 87) 95),Z5598,(R u95 (R (R Z1600 u79 79) u87 87) 95),(R u95 (R (R Z1600 u79 79) u87 87) 95)⟩,⟨(R u57 Z2518 57),(R Z6995 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨Z695,Z5049,Z695,Z695⟩,⟨Z1771,Z5772,Z1771,Z1771⟩,⟨Z2749,Z7280,Z2749,Z2749⟩,(R Z3995 u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5183 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1973,Z6427,Z1973,Z1973⟩,⟨(R u126 Z3205 126),Z7637,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4421⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1282 u90 90),Z5486,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2320 u46 46),Z6866,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3524⟩,⟨⟨(R Z491 u90 90),Z4927,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1658,Z5639,Z1658,Z1658⟩,⟨Z2596,Z7068,Z2596,Z2596⟩,Z3750⟩,⟨⟨Z770,(R Z5097 u84 84),Z770,Z770⟩,⟨(R u52 Z1828 52),Z5845,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2818 126),Z7377,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4083⟩,⟨⟨Z1025,Z5243,Z1025,Z1025⟩,⟨(R u56 Z2036 56),(R Z6551 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3306 126),(R Z7742 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1097 u30 30),Z5286,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2119 121),Z6742,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨(R u7 Z315 7),(R Z4832 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5526,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2391 126),Z6909,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3593⟩,⟨⟨Z623,Z4984,Z623,Z623⟩,⟨Z1724,Z5685,Z1724,Z1724⟩,⟨(R Z2665 u123 123),Z7122,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3827⟩,⟨⟨(R u65 Z847 65),(R Z5128 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z6079,Z1903,Z1903⟩,⟨(R u57 Z2946 57),Z7476,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4738 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z5435,Z1127,Z1127⟩,⟨(R u108 Z2177 108),(R Z6783 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3428⟩,⟨⟨(R u1 Z392 1),(R Z4862 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1498 u125 125),Z5570,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6940,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R Z673 u30 30),Z5015,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1754,Z5730,Z1754,Z1754⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7216,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3873⟩,⟨⟨Z909,(R Z5155 u84 84),Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z6331,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4760 u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u8 8),Z5460,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6832,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3472⟩,⟨⟨(R u26 Z452 26),(R Z4904 u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5609,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2538 121),Z7022,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩,⟨⟨Z701,(R Z5062 u84 84),Z701,Z701⟩,⟨(R Z1791 u43 43),Z5781,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2761,Z7300,Z2761,Z2761⟩,(R Z4011 u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5211,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1981 7),(R Z6495 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3209 126),Z7661,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4443⟩⟩,⟨⟨⟨Z267,(R Z4801 u76 76),Z267,Z267⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5494,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6875,Z2332,Z2332⟩,Z3531⟩,⟨⟨(R Z515 u43 43),Z4952,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1672 1),Z5653,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2610 u116 116),(R Z7072 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3756⟩,⟨⟨(R Z779 u8 8),(R Z5103 u84 84),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R u52 Z1837 52),Z5864,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2851 u63 63),Z7403,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4107⟩,⟨⟨Z1046,Z5250,Z1046,Z1046⟩,⟨(R u56 Z2047 56),Z6686,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3322,(R Z7749 u28 28),Z3322,Z3322⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4667,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5294,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z6754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z4841 u76 76),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨Z2401,Z6919,Z2401,Z2401⟩,Z3613⟩,⟨⟨Z635,Z4991,Z635,Z635⟩,⟨Z1730,Z5691,Z1730,Z1730⟩,⟨(R u56 (R u52 Z2671 52) 56),Z7146,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5133 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6119,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2952 121),Z7495,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4744 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),Z5443,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6788,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3441⟩,⟨⟨(R u65 Z418 65),(R Z4876 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),Z5587,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2487 108),Z6960,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3665⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5029,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1758,Z5748,Z1758,Z1758⟩,⟨Z2719,Z7242,Z2719,Z2719⟩,Z3877⟩,⟨⟨(R Z915 u90 90),(R Z5168 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1956,(R Z6362 u28 28),Z1956,Z1956⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4371⟩⟩,⟨⟨⟨Z161,(R (R Z4764 u76 76) u84 84),Z161,Z161⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5467,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 Z2285 108),(R Z6842 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3501⟩,⟨⟨(R u26 Z460 26),(R Z4909 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u95 Z1635 95),Z5615,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u121 Z2547 121),(R Z7043 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R Z5067 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1805 107),Z5821,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2769 u125 125),(R Z7322 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4035 u76 76)⟩,⟨⟨Z976,Z5233,Z976,Z976⟩,⟨(R u7 Z1990 7),Z6514,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u95 Z3247 95) 127),Z7677,(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩,Z4463⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z4809 u76 76),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u95 Z1368 95),Z5501,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2342 u125 125),Z6887,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3546⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z4958,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1694 65),Z5659,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2620 52),Z7077,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3762⟩,⟨⟨(R Z784 u8 8),(R Z5109 u84 84),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u108 Z1849 108),(R Z5990 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7428,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R Z4135 u84 84)⟩,⟨⟨Z1056,Z5254,Z1056,Z1056⟩,⟨(R u72 Z2071 72),Z6718,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3331,(R Z7760 u28 28),Z3331,Z3331⟩,Z4565⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4695,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6764,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4845 u76 76),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5547,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6926,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3618⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4996,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1741,Z5700,Z1741,Z1741⟩,⟨(R u52 Z2675 52),Z7182,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3854⟩,⟨⟨(R u26 Z875 26),(R Z5140 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1924,(R Z6194 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z7526 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z5448,Z1182,Z1182⟩,⟨(R u107 Z2226 107),Z6798,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3451⟩,⟨⟨(R u65 Z427 65),(R Z4881 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1580 95),Z5592,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2504,Z6976,Z2504,Z2504⟩,Z3675⟩,⟨⟨Z683,Z5036,Z683,Z683⟩,⟨Z1762,Z5766,Z1762,Z1762⟩,⟨(R Z2743 u54 54),Z7266,(R Z2743 u54 54),(R Z2743 u54 54)⟩,(R Z3975 u76 76)⟩,⟨⟨Z938,(R Z5176 u84 84),Z938,Z938⟩,⟨Z1962,Z6382,Z1962,Z1962⟩,⟨(R u126 Z3201 126),Z7606,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4399⟩⟩,⟨⟨⟨Z165,(R Z4773 u76 76),Z165,Z165⟩,⟨(R u121 Z1276 121),Z5481,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6857,Z2310,Z2310⟩,Z3517⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4915 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1640 95),Z5630,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2556,(R Z7058 u28 28),Z2556,Z2556⟩,Z3737⟩,⟨⟨(R u7 Z720 7),(R Z5092 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1821 52),Z5830,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 Z2806 126),Z7337,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4063⟩,⟨⟨(R u52 Z983 52),Z5239,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1996 7),(R Z6542 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7713,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩,Z4499⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4816 u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1375,Z5513,Z1375,Z1375⟩,⟨(R Z2347 u125 125),(R Z6891 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3566⟩,⟨⟨Z557,Z4967,Z557,Z557⟩,⟨(R u65 Z1703 65),Z5666,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z7085 u28 28),Z2651,Z2651⟩,Z3782⟩,⟨⟨(R u72 Z804 72),(R Z5115 u84 84),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨(R u108 Z1862 108),Z6039,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2938 57),(R Z7447 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4159 u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5264,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),Z6725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351,Z4581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29359 ok29359)
