import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s37179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900883859898412) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 7379562420672666271798) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1103496271203270726) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 7453250302382673575962) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 110511187370117) (lf 1026940571136852058) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243495) (lf 9150539929242110165056) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 792708307113869320) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 909828290939273254) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 9150503878454858579992) (lf 1712273) (lf 1712273)) (node (lf 136351858475160) (lf 9372062994310682837068) (lf 136351858475160) (lf 136351858475160)) (node (lf 14966907031) (lf 909828289194442764) (lf 14966907031) (lf 14966907031)) (node (lf 17249018049) (lf 891817185730150462) (lf 17249018049) (lf 17249018049))) (node (node (lf 6241345549) (lf 1026937269984591912) (lf 6241345549) (lf 6241345549)) (node (lf 13624729795) (lf 134701986775088) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 111063023648842) (lf 15101321435) (lf 15101321435)) (lf 3244363))) (node (node (node (lf 1597573) (lf 1116992772206690358) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 9371846809433940754486) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 738671711876317192) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973761226) (lf 6272640672762163413028) (lf 15973761226) (lf 15973761226))) (node (node (lf 42334217707533) (lf 1117019160485757030) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605737) (lf 9372062987713613070400) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502259728) (lf 882780299661443080) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114800375) (lf 1071947978161979430) (lf 17114800375) (lf 17114800375))) (node (node (lf 83572884127876) (lf 9150620972045170425880) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228309023) (lf 8412724223781565628506) (lf 4228309023) (lf 4228309023)) (node (lf 53332287234073) (lf 792716007721795606) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 8191291228506517274698) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 1117019159478976552) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 1103472078994309146) (lf 117111478853827) (lf 117111478853827)) (node (lf 436900847076180048) (lf 999907978860281926) (lf 436900847076180048) (lf 436900847076180048)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 954873081225707592) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 8486484158687564480566) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 6272586614173472079880) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958095) (lf 792723700276658212) (lf 1958095) (lf 1958095))) (node (node (lf 647199) (lf 6715389545532692463640) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 8486484168583169130568) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 855765302456598540) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284664) (lf 7305793455477668479024) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671562903) (lf 954863182198259752) (lf 10671562903) (lf 10671562903)) (node (lf 9371810785588483047582) (lf 9150621013826612281444) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245001371) (lf 792723704303190052) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 123158188507280) (lf 7527172396562072010796) (lf 123158188507280) (lf 123158188507280)) (node (lf 8412634141899923931268) (lf 134702523793446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 7453232285785140805654) (lf 15369789635) (lf 15369789635)) (lf 1008889888475185176))) (node (node (node (lf 319495) (lf 1035940073541779532) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 8265042170506912530496) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 6272640657369000624136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248936145) (lf 7674755351953225105444) (lf 17248936145) (lf 17248936145))) (node (node (lf 7600842271574581133446) (lf 8043645190834743672856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 8486457149184428113996) (lf 105015642742935) (lf 105015642742935)) (node (lf 414379549934633028) (lf 7010456379322219577356) (lf 414379549934633028) (lf 414379549934633028)) (node (lf 141304358887615) (lf 107764488273988) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416393365) (lf 954873077803057192) (lf 12416393365) (lf 12416393365)) (node (lf 12953559225) (lf 134699301928968) (lf 12953559225) (lf 12953559225)) (node (lf 761941) (lf 936839991890935846) (lf 761941) (lf 761941)) (lf 3178801)) (node (node (lf 8338730055520019054755) (lf 9150539918246993887276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 134701986283568) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 909809594007109654) (lf 1892455) (lf 1892455)) (lf 119856096297000)))) (node (node (node (node (lf 548869) (lf 1116987274916986924) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 8265006136212335362102) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 134703731114058) (lf 14027399365) (lf 14027399365)) (node (lf 2040039) (lf 909828290133966874) (lf 2040039) (lf 2040039))) (node (node (lf 900803497552822404) (lf 1026943869403299936) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 8486484164185122619456) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 909828288926007304) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 8412670144302153367576) (lf 10134659219) (lf 10134659219)) (node (lf 507946) (lf 9150566961834990714964) (lf 507946) (lf 507946)) (node (lf 122059885166742) (lf 7453340366678639755276) (lf 122059885166742) (lf 122059885166742)) (node (lf 3187075) (lf 936853182003937342) (lf 3187075) (lf 3187075))) (node (node (lf 753676) (lf 1008926169741606952) (lf 753676) (lf 753676)) (node (lf 15235375299) (lf 134703463170118) (lf 15235375299) (lf 15235375299)) (node (lf 17114603743) (lf 909831588266197054) (lf 17114603743) (lf 17114603743)) (lf 3211601))) (node (node (node (lf 1204363) (lf 900825487919087680) (lf 1204363) (lf 1204363)) (node (lf 22542538801160) (lf 8412634131997808754742) (lf 22542538801160) (lf 22542538801160)) (node (lf 14698520779) (lf 855765302188163080) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 7674593222366639472676) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112711552868493) (lf 1144050654123114616) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 8412634141893413404744) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573321) (lf 909801897425715208) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089207) (lf 7453340383171314171946) (lf 2089207) (lf 2089207))) (node (node (lf 116558232961156) (lf 864785690750451752) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672799) (lf 8486529214475047567450) (lf 69823216672799) (lf 69823216672799)) (node (lf 12691900407449987383320) (lf 936831195797913622) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293453)) (node (node (lf 14966579351) (lf 7527091331768779194412) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 1103475378200330276) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 999913476418420816) (lf 123710025212113) (lf 123710025212113)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 1008916276754251848) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 8486511180285328752694) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301387) (lf 8191047997842755108872) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718415) (lf 909828290805055524) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302673) (lf 8043555118842196099096) (lf 1302673) (lf 1302673)) (node (lf 64874877337622) (lf 8486511190180933402696) (lf 64874877337622) (lf 64874877337622)) (node (lf 5704933395) (lf 936830095749414924) (lf 5704933395) (lf 5704933395)) (node (lf 2105565) (lf 909823887658270768) (lf 2105565) (lf 2105565))) (node (node (lf 6715326495144419672198) (lf 1035927976698888232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532542) (lf 1103458883646619656) (lf 532542) (lf 532542)) (node (lf 999920078253801626) (lf 891802896105521188) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309861)) (node (node (lf 2617548835) (lf 8412616112101741101100) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1103492970520854566) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 792716003695263766) (lf 1859779) (lf 1859779)) (lf 1116976279800709144))) (node (node (node (lf 1368199) (lf 1144026464867303500) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 9371846814931498893376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (node (lf 2105521) (lf 8191291207615796346916) (lf 2105521) (lf 2105521))) (node (node (lf 5435957261) (lf 9371810764144247308312) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8412697194487219961932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50583441154116) (lf 7453223273088327909388) (lf 50583441154116) (lf 50583441154116)) (node (lf 140203773386943) (lf 936859785516154954) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 1035937872303685672) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 1103473177566429196) (lf 17248559289) (lf 17248559289)) (node (lf 14832853197) (lf 882798995385647146) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 6778331173) (lf 8486484153190006341676) (lf 6778331173) (lf 6778331173)) (node (lf 48933166964805) (lf 134703329247300) (lf 48933166964805) (lf 48933166964805)) (node (lf 531485236082032678) (lf 6272631660065350516762) (lf 531485236082032678) (lf 531485236082032678)) (lf 125353654517800)))) (node (node (node (node (lf 286739) (lf 954863185621057590) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 9371810780636921724982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936859236700815496) (lf 134706147213400) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1876169) (lf 7453340374375221149722) (lf 1876169) (lf 1876169))) (node (node (lf 221195) (lf 1117015861950873696) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 8486511185782886891584) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 7305766411889671651336) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 7674728331454972461094) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 8486484142194890063896) (lf 10403111059) (lf 10403111059)) (node (lf 12886450348) (lf 9150593983432754987092) (lf 12886450348) (lf 12886450348)) (node (lf 1108007568218308758) (lf 909804096448970764) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293443) (lf 936856480538820676) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 1144034160575987752) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 134705073782878) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070927) (lf 909834886801080388) (lf 14967070927) (lf 14967070927)) (lf 3227993))) (node (node (node (lf 1597587) (lf 981890281211904064) (lf 1597587) (lf 1597587)) (node (lf 3020251171) (lf 8043735279319965663286) (lf 3020251171) (lf 3020251171)) (node (lf 8043708269824413548682) (lf 936830095480979464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 7010528450110397169700) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 918817891967893528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 8043735289215570313288) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432137) (lf 8781650052977196253192) (lf 14027432137) (lf 14027432137)) (node (lf 2023607) (lf 909820589123387434) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 981879282806915112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117039) (lf 9371981937213971415130) (lf 140200686117039) (lf 140200686117039)) (node (lf 423388948615282714) (lf 792718206745051162) (lf 423388948615282714) (lf 423388948615282714)) (lf 3244303)) (node (node (lf 15101075615) (lf 9150404810258172526636) (lf 15101075615) (lf 15101075615)) (node (lf 125908377215173) (lf 1103489671851704356) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305041) (lf 6051225692985136201750) (lf 15101305041) (lf 15101305041)) (lf 9060024331))) (node (node (node (lf 13221601413) (lf 1117002667811340360) (lf 13221601413) (lf 13221601413)) (node (lf 486415151055273996) (lf 9150611981338590085174) (lf 486415151055273996) (lf 486415151055273996)) (node (lf 121509793849485) (lf 828752500516749320) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7453340379872779288612) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 9150359763266782461976) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 9150611991234194735176) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 5682272791614206427148) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 891817192172601406) (lf 1810621) (lf 1810621))) (node (node (lf 5905784840) (lf 954868679756480552) (lf 5905784840) (lf 5905784840)) (node (lf 12953575613) (lf 1103473177297993736) (lf 12953575613) (lf 12953575613)) (node (lf 6510321755) (lf 999889287162609700) (lf 6510321755) (lf 6510321755)) (lf 3260711)) (node (node (lf 11476967587) (lf 7822338316140471222316) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 134702523826218) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59380406698020) (lf 855766398478565398) (lf 59380406698020) (lf 59380406698020)) (lf 100059182333963))) (node (node (node (lf 40133852274697) (lf 1026937272601968724) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 8412634137495366893632) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8191102041038283653128) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 765703202024013862) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 8265042148516679974936) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 8412724216084984234060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 7674611223571009454092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153061708313116862) (lf 114361558040656) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6107160603) (lf 981896874993221672) (lf 6107160603) (lf 6107160603)) (node (lf 4765294659) (lf 1103492968776024076) (lf 4765294659) (lf 4765294659)) (node (lf 1008927827197329612) (lf 882802293920530480) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3162439)) (node (node (lf 125905692565667) (lf 8486511174787770613804) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 16443179096) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 7453223280784909303834) (lf 16040911015) (lf 16040911015)) (lf 136348770959400)))) (node (node (node (node (lf 1106053) (lf 1008906381418037302) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 8265042165009354391606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 7453115184498247565320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 7674755346455666966554) (lf 16040878283) (lf 16040878283))) (node (node (lf 1269899) (lf 1035953267681312868) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 9150611986836148224064) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 8191210127429340741640) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 7674755353052736733222) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 9371954879332323426328) (lf 14161240211) (lf 14161240211)) (node (lf 4362592287) (lf 9371972926716181774420) (lf 4362592287) (lf 4362592287)) (node (lf 66526426865737) (lf 693636815919464470) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 8191264204709729747014) (lf 3211529) (lf 3211529))) (node (node (lf 1302683) (lf 1144037459110920232) (lf 1302683) (lf 1302683)) (node (lf 97926090784102505085681668) (lf 134702523662358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 1071964473386713156) (lf 17114587295) (lf 17114587295)) (lf 3277151))) (node (node (node (lf 872488965) (lf 1116998269764829248) (lf 872488965) (lf 872488965)) (node (lf 11745452195) (lf 9150539923744552026166) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 7453160220494521352200) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740299874350) (lf 7231916400593078714404) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 253969) (lf 1026904284635398168) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 9150539933640156676168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206729) (lf 747678911399510028) (lf 15101206729) (lf 15101206729)) (node (lf 8121139288) (lf 936849889374634032) (lf 8121139288) (lf 8121139288))) (node (node (lf 10256632915856606773254) (lf 1144008871808172072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 9371972933313251541088) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610379350171) (lf 909811797056897050) (lf 122610379350171) (lf 122610379350171)) (lf 3162391)) (node (node (lf 15101075601) (lf 8043645201829859950636) (lf 15101075601) (lf 15101075601)) (node (lf 125907840311429) (lf 134701180977188) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 693636811892932630) (lf 6913040483) (lf 6913040483)) (lf 819738704125280280))) (node (node (node (lf 7231862348606289805445) (lf 954875280517398604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 9372062982216054931510) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 7453223270889304653832) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 882795692824231972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 9150404799263056248856) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 9372062992111659581512) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 6051225687487578062860) (lf 1728659) (lf 1728659)) (node (lf 69826908110942) (lf 1071961177267748926) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10268893321) (lf 1035933474257109032) (lf 10268893321) (lf 10268893321)) (node (lf 12953575601) (lf 1103489669972656136) (lf 12953575601) (lf 12953575601)) (node (lf 6510321749) (lf 855775198598119462) (lf 6510321749) (lf 6510321749)) (lf 3195179)) (node (node (lf 12013854883) (lf 8043735273822407524396) (lf 12013854883) (lf 12013854883)) (node (lf 13490512067) (lf 1103489672657010736) (lf 13490512067) (lf 13490512067)) (node (lf 15369789637) (lf 7453376400973216923670) (lf 15369789637) (lf 15369789637)) (lf 116553870016519))) (node (node (node (lf 79791760533807327459983364) (lf 1117009265149542484) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 8043735284817523802176) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 7231916385199915925512) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 792724799788285990) (lf 2007267) (lf 2007267))) (node (node (lf 1187977) (lf 7822338305145354944536) (lf 1187977) (lf 1187977)) (node (lf 136902151184537) (lf 9150611993433217990732) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967005383) (lf 7674638245168773726220) (lf 14967005383) (lf 14967005383)) (node (lf 17249067233) (lf 7305793463174249873470) (lf 17249067233) (lf 17249067233))) (node (node (lf 981871590588432522) (lf 1117004865827602472) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 1103512759985618956) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 96766956077104) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 1026915284114751620) (lf 9371972904725949218860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 1103490773510832196) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 747682206444732442) (lf 131407143526599) (lf 131407143526599)) (lf 900814488306286603))))) (node (node (node (node (node (lf 90117) (lf 1026915282100977708) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 7527136373262611120182) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399367) (lf 134703462678598) (lf 14027399367) (lf 14027399367)) (node (lf 1892581) (lf 7453277323980437848090) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 1117012563415990362) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 9371900858127027437632) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 855785093397463048) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 936849888703545382) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 9371864807339775852568) (lf 14027202705) (lf 14027202705)) (node (lf 1116998273120780440) (lf 8265123246295321624660) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577716375) (lf 936849886958714892) (lf 16577716375) (lf 16577716375)) (node (lf 2105569) (lf 7674755366246876266558) (lf 2105569) (lf 2105569))) (node (node (lf 213004) (lf 1035944469373550632) (lf 213004) (lf 213004)) (node (lf 14161600707) (lf 16443179156) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 114361558532176) (lf 123710025195727) (lf 123710025195727)) (lf 3293515))) (node (node (node (lf 1204359) (lf 1116992772475125814) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 7822338321638029361206) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 747678911131074568) (lf 13893214411) (lf 13893214411)) (node (lf 15973761194) (lf 828753601907441700) (lf 15973761194) (lf 15973761194))) (node (node (lf 42334217674757) (lf 1117019160754192486) (lf 42334217674757) (lf 42334217674757)) (node (lf 91880723694654925561987088) (lf 7822338331533634011208) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858317001) (lf 7674737322161552801800) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040055) (lf 7453277332776530870314) (lf 2040055) (lf 2040055))) (node (node (lf 954846693886673028) (lf 9371981900930087698456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341879) (lf 8486511200076538052698) (lf 8523341879) (lf 8523341879)) (node (lf 66526963769369) (lf 101165137297430) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 1071971067906162768) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 1144040757645852712) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 134702523695130) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332622934104) (lf 936859783100235850) (lf 53332622934104) (lf 53332622934104)) (lf 3260783))) (node (node (node (lf 4630814725) (lf 954873081494143048) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 9150566945342316298294) (lf 24741897609229) (lf 24741897609229)) (node (lf 3984911093423145517068) (lf 7453178234893030866952) (lf 3984911093423145517068) (lf 3984911093423145517068)) (node (lf 1958063) (lf 855785095276511268) (lf 1958063) (lf 1958063))) (node (node (lf 81605370723245044590002182) (lf 7379472332187444281368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 9150566955237920948296) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 882786900220870668) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 7674728336952530599984) (lf 893021) (lf 893021))) (node (node (lf 12282175639) (lf 981884780365135912) (lf 12282175639) (lf 12282175639)) (node (lf 1144019320927797406) (lf 9371981942711529554020) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 120410684874907) (lf 101166076821540) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 1008911880251703440) (lf 7822320301741961707564) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 8412670170696942895236) (lf 1103486373450989606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 7453250300183650320406) (lf 15369789603) (lf 15369789603)) (lf 1026904286984699928))) (node (node (node (lf 581639) (lf 1117004865827602439) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 8412616123096857378880) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989720716) (lf 828753600028393480) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17248936113) (lf 8191264186018032074788) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187857) (lf 8265006119719660945432) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 9150539935839179931724) (lf 135802505322663) (lf 135802505322663)) (node (lf 50583441154130) (lf 7453178237092054122508) (lf 50583441154130) (lf 50583441154130)) (node (lf 140204310388959) (lf 936857586492899398) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094446217) (lf 981894675969933352) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559217) (lf 1103512759717183496) (lf 12953559217) (lf 12953559217)) (node (lf 761933) (lf 91269397938214) (lf 761933) (lf 761933)) (lf 3211569)) (node (node (lf 1351717) (lf 9371900847131911159852) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1103503966308384816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 936831191771381782) (lf 61029808136231) (lf 61029808136231)) (lf 123154362794024)))) (node (node (node (node (lf 155659) (lf 864791193341919286) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 8412580088802280210486) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 134704133767248) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892553) (lf 936849887898239002) (lf 1892553) (lf 1892553))) (node (node (lf 900803498022609030) (lf 1026943869671735392) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819243183) (lf 9150566950839874437184) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 936849886690279432) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 7453340380972290916390) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 9150539907251877609496) (lf 10403094675) (lf 10403094675)) (node (lf 507930) (lf 9371927890719907987540) (lf 507930) (lf 507930)) (node (lf 135254830104726) (lf 7453367388276404027404) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195139) (lf 999903577189843006) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1026940568519524392) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 134703731605578) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321375) (lf 936853186030469182) (lf 15101321375) (lf 15101321375)) (lf 3244369))) (node (node (node (lf 1335435) (lf 918839886428602432) (lf 1335435) (lf 1335435)) (node (lf 26391030824968) (lf 8486421108292781178934) (lf 26391030824968) (lf 26391030824968)) (node (lf 13893198019) (lf 882786899952435208) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 747687704002871332) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 774702701744554008) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 8486421118188385828936) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448521) (lf 936823495189987336) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 855777393594843178) (lf 17114783927) (lf 17114783927))) (node (node (lf 116558434312324) (lf 900814488306286632) (lf 116558434312324) (lf 116558434312324)) (node (lf 106115691372719) (lf 9150612001129799385178) (lf 106115691372719) (lf 106115691372719)) (node (lf 1794139) (lf 82473304915990) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 14966841503) (lf 7822239236948668891180) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 1103478676735262756) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321437) (lf 1071971070456479824) (lf 15101321437) (lf 15101321437)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1008916277022687304) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 9150593966940080570422) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 6125057697579801018376) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 936849888569327652) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433745) (lf 8264916047727113371672) (lf 1433745) (lf 1433745)) (node (lf 105015777091763) (lf 9150593976835685220424) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586579) (lf 81373256417292) (lf 6107586579) (lf 6107586579)) (node (lf 2105533) (lf 936845485422542896) (lf 2105533) (lf 2105533))) (node (node (lf 1253401) (lf 1116992771199516712) (lf 1253401) (lf 1253401)) (node (lf 532528) (lf 134700107628552) (lf 532528) (lf 532528)) (node (lf 990912328639266970) (lf 909817294615035940) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162407)) (node (node (lf 2885984291) (lf 8486403088396713525292) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 1103496269055787046) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859747) (lf 909828289865531414) (lf 1859747) (lf 1859747)) (lf 1143997877296545816))) (node (node (node (lf 1630343) (lf 981901276328181844) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 7822338327135587500096) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376005711) (lf 7453232278088559411208) (lf 6376005711) (lf 6376005711)) (node (lf 1712305) (lf 6494019617145101828134) (lf 1712305) (lf 1712305))) (node (node (lf 3288473609) (lf 7527172385566955733016) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 8486484170782192386124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 828753600296828940) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061708850118878) (lf 111063023157322) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6107160603) (lf 1117002666804314152) (lf 6107160603) (lf 6107160603)) (node (lf 17248559281) (lf 1103478675124649996) (lf 17248559281) (lf 17248559281)) (node (lf 15101305045) (lf 909820593149919274) (lf 15101305045) (lf 15101305045)) (lf 3178821)) (node (node (lf 6778363941) (lf 9150566939844758159404) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 134703463465030) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007367) (lf 6493992588950267789338) (lf 15504007367) (lf 15504007367)) (lf 126452897726504)))) (node (node (node (node (lf 548883) (lf 954863185889493046) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 7527172402059630149686) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 666609719791681544) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 855768597501820954) (lf 16711983305) (lf 16711983305))) (node (node (lf 352267) (lf 1117015862219309152) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 9150593972437638709312) (lf 16040452267) (lf 16040452267)) (node (lf 44535523156041) (lf 7453340364479616499720) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 882796792335859750) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 9150566928849641881624) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9371954912317672259668) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 8191264172823892541452) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 999906875724726340) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 1026943867054456872) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 134706147524718) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587355) (lf 936856484565352516) (lf 17114587355) (lf 17114587355)) (lf 3277145))) (node (node (node (lf 1597603) (lf 1008911878976176192) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 8265096208204882935862) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 81372987981832) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 7453250307880231714852) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891648401546) (lf 954846689523728408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460909) (lf 8265096218100487585864) (lf 12953460909) (lf 12953460909)) (node (lf 114912724066449) (lf 675621317361451020) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 999892582073565226) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 1026915279751708712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117023) (lf 9372063002007264231514) (lf 140200686117023) (lf 140200686117023)) (node (lf 423388948615217178) (lf 101165405732890) (lf 423388948615217178) (lf 423388948615217178)) (lf 3260687)) (node (node (lf 12953264273) (lf 9371765739143089799212) (lf 12953264273) (lf 12953264273)) (node (lf 117111478853765) (lf 1103490771363348516) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821457) (lf 6272586621870053474326) (lf 17248821457) (lf 17248821457)) (lf 136348770959367))) (node (node (node (lf 11074183301) (lf 1117002668079775816) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 9371972910223507357750) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 7010501413119470108680) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 855774095059959844) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695883) (lf 7084369463003828371480) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 9371972920119112007752) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 7231799293808627335180) (lf 14295916691) (lf 14295916691)) (node (lf 140753864720572) (lf 909831590682116158) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10268893333) (lf 981890277923356712) (lf 10268893333) (lf 10268893333)) (node (lf 106115691389105) (lf 1103478674856214536) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869909) (lf 1071946881200668708) (lf 6241869909) (lf 6241869909)) (lf 3309863)) (node (node (lf 12013838499) (lf 8265060173910305767468) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 1103492970789290026) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 55531914428452) (lf 7453367393773962166294) (lf 55531914428452) (lf 55531914428452)) (lf 100064886702120))) (node (node (node (lf 40134926016521) (lf 1035944471588290644) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 8486421113790339317824) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 6494019600652427411464) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 828759099599880230) (lf 811091) (lf 811091))) (node (node (lf 1187981) (lf 8486403077401597247512) (lf 1187981) (lf 1187981)) (node (lf 106115288719513) (lf 9150593979034708475980) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098995421161226388) (lf 828759097855049740) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148553160883421374) (lf 1071971072872398928) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6107127827) (lf 1008918473160097832) (lf 6107127827) (lf 6107127827)) (node (lf 5033730115) (lf 1103496267310956556) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 891809493175287856) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 125905692565637) (lf 9150593961442522431532) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 134705074077790) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 6272640667264605274138) (lf 16577781959) (lf 16577781959)) (lf 139646432772107)))) (node (node (node (node (lf 1138821) (lf 1026920779659116598) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 8412616117599299239990) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175202411205714526218) (lf 7674476113383164837896) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 909811793030365210) (lf 16040878251) (lf 16040878251))) (node (node (lf 1400971) (lf 1117018060974129252) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 9371972915721065496640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 7305793433487435923464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 909818390100131878) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 8486529178191163850776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 9150621005030519259220) (lf 8523358271) (lf 8523358271)) (node (lf 48933972287513) (lf 738672812193251350) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 936857580050448454) (lf 3227913) (lf 3227913))) (node (node (lf 1302679) (lf 1035953265466703912) (lf 1302679) (lf 1302679)) (node (lf 97926681079912863791333380) (lf 1103492969447112726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918371161129118) (lf 909835986312708166) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 1116998270033264704) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 9371900852629469298742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162629) (lf 675614716802023432) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538181550126) (lf 7305703376888051138596) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385041) (lf 1035911484024356888) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 9371900862525073948744) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 765693309909024780) (lf 123709085524113) (lf 123709085524113)) (node (lf 991320) (lf 101166881636400) (lf 991320) (lf 991320))) (node (node (lf 100615582834835) (lf 864791188308672552) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019871287656622) (lf 9150621011627589025888) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 121510733439179) (lf 936833394821169178) (lf 121510733439179) (lf 121510733439179)) (lf 3211543)) (node (node (lf 105563720712336) (lf 8412580083304722071596) (lf 105563720712336) (lf 105563720712336)) (node (lf 125908377182341) (lf 1103503965503078436) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806307) (lf 6272631657866327261206) (lf 6778806307) (lf 6778806307)) (lf 900803497418096664))) (node (node (node (lf 1105927) (lf 981896878281670732) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 7527172407557188288576) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769924) (lf 7674584199774221926408) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105583) (lf 7674737337554715590692) (lf 2105583) (lf 2105583))) (node (node (lf 1433759) (lf 9371765728147973521432) (lf 1433759) (lf 1433759)) (node (lf 135802102669463) (lf 8043735291414593568844) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 6125012663782550487052) (lf 14698569923) (lf 14698569923)) (node (lf 69826908110910) (lf 891820490707484740) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 12416393367) (lf 1116998268757737512) (lf 12416393367) (lf 12416393367)) (node (lf 141300197744817) (lf 1103490769484300296) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321741) (lf 882796796362391590) (lf 6510321741) (lf 6510321741)) (lf 3244331)) (node (node (lf 15235080355) (lf 8265096202707324796972) (lf 15235080355) (lf 15235080355)) (node (lf 13893181639) (lf 1103490772168654896) (lf 13893181639) (lf 13893181639)) (node (lf 15369789605) (lf 7674737329858134196246) (lf 15369789605) (lf 15369789605)) (lf 116557292929064))) (node (node (node (lf 79791760605864921497911300) (lf 1144030862645379156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 8265096213702441074752) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 7305703361494888349704) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 855785095410728998) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 8265060162915189489688) (lf 11879456905) (lf 11879456905)) (node (lf 105565532897432) (lf 9371972922318135263308) (lf 105565532897432) (lf 105565532897432)) (node (lf 14967005335) (lf 855785093665898508) (lf 14967005335) (lf 14967005335)) (node (lf 17249067201) (lf 7674728344649111994430) (lf 17249067201) (lf 17249067201))) (node (node (lf 119857371897994) (lf 1144026463994478632) (lf 119857371897994) (lf 119857371897994)) (node (lf 13624713411) (lf 134700241944598) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357932669026334) (lf 104465953882174) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3342663)) (node (node (lf 125355399856260) (lf 9150620983040286703660) (lf 125355399856260) (lf 125355399856260)) (node (lf 396360752573235268) (lf 1103496271069052996) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 127008828350631) (lf 6494019610548032061466) (lf 127008828350631) (lf 127008828350631)) (lf 918828891312324652))))) (node (node (node (node (node (lf 155653) (lf 1026915282369413164) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 7822284278442500816950) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614601) (lf 1103503967784779846) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711999717) (lf 792718202718519322) (lf 16711999717) (lf 16711999717))) (node (node (lf 7379382255801213173892) (lf 1117012563684425818) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 8265123235300205346880) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 882806691161735176) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 101166210547750) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 8043735262827291246616) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 8412697198885266473044) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577519767) (lf 101164465717260) (lf 16577519767) (lf 16577519767)) (node (lf 2105537) (lf 909831584239665214) (lf 2105537) (lf 2105537))) (node (node (lf 753690) (lf 1117009263874179112) (lf 753690) (lf 753690)) (node (lf 15235342531) (lf 134702926299198) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862875) (lf 12349243480) (lf 140202833862875) (lf 140202833862875)) (lf 3342667))) (node (node (node (lf 1335431) (lf 1144014370239397942) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 8043699250522946633782) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 792714907404861448) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973564586) (lf 7231871364596804927524) (lf 15973564586) (lf 15973564586))) (node (node (lf 5167751181) (lf 1144040758518464614) (lf 5167751181) (lf 5167751181)) (node (lf 11215908654132681343016) (lf 8043699260418551283784) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085573325) (lf 891787498916200456) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 792726998811541546) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558434312338) (lf 9372062965723380514840) (lf 116558434312338) (lf 116558434312338)) (node (lf 8523341871) (lf 9150593986731289870426) (lf 8523341871) (lf 8523341871)) (node (lf 66526426767385) (lf 855766402505097238) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 1071978764487606360) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 1144050653250650152) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1103492969715548186) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332622934096) (lf 111060607238218) (lf 53332622934096) (lf 53332622934096)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 981894678989979720) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 9371927874227233570870) (lf 59926403964941) (lf 59926403964941)) (node (lf 3984911095072614285324) (lf 7674539163777948139528) (lf 3984911095072614285324) (lf 3984911095072614285324)) (node (lf 17114718439) (lf 882806693040783396) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187979) (lf 7527046284777389129752) (lf 1187979) (lf 1187979)) (node (lf 64875347238950) (lf 9371927884122838220872) (lf 64875347238950) (lf 64875347238950)) (node (lf 6107603027) (lf 891794099475628044) (lf 6107603027) (lf 6107603027)) (node (lf 884828) (lf 882802289893998640) (lf 884828) (lf 884828))) (node (node (lf 12282159251) (lf 1008906378532012072) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 9372063007504822370404) (lf 1581121) (lf 1581121)) (node (lf 999920078253867210) (lf 855774099086491684) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195173)) (node (node (lf 123158188458128) (lf 8043681230626878980140) (lf 123158188458128) (lf 123158188458128)) (node (lf 8412670172895966150788) (lf 1103489671985922086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892579) (lf 765694405930991638) (lf 1892579) (lf 1892579)) (lf 1035911486239457304))) (node (node (node (lf 1122439) (lf 1117004866834595916) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 8486403099391829803072) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 16040730801) (lf 8781559996377811468324) (lf 16040730801) (lf 16040730801))) (node (node (lf 1140957193) (lf 8412580072309605793816) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 9371900864724097204300) (lf 135802505322647) (lf 135802505322647)) (node (lf 48384216547396) (lf 828752500785184780) (lf 48384216547396) (lf 48384216547396)) (node (lf 140204310388927) (lf 108863999901766) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416393353) (lf 1008916274136809512) (lf 12416393353) (lf 12416393353)) (node (lf 12953526449) (lf 134700107661324) (lf 12953526449) (lf 12953526449)) (node (lf 15101305051) (lf 999890386674237478) (lf 15101305051) (lf 15101305051)) (lf 3244337)) (node (node (lf 3020234789) (lf 8265123224305089069100) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 1103512762401538096) (lf 1646665) (lf 1646665)) (node (lf 531485236082262054) (lf 999881586957287446) (lf 531485236082262054) (lf 531485236082262054)) (lf 123154631229480)))) (node (node (node (node (lf 286731) (lf 900819985864507399) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 8486367065097252634678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 1103512764549021776) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 101165405241370) (lf 16711999689) (lf 16711999689))) (node (node (lf 1138699) (lf 1035951068658057312) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 9371927879724791709760) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 101164197281800) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 855775194571587622) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 9371900836136794882072) (lf 12013707411) (lf 12013707411)) (node (lf 344090) (lf 8412724220483030745172) (lf 344090) (lf 344090)) (node (lf 135254024700054) (lf 7453376395475658784780) (lf 135254024700054) (lf 135254024700054)) (node (lf 3227907) (lf 7674737355146901635140) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 1035947767908483112) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 134704134258768) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 104463537471550) (lf 140202833862863) (lf 140202833862863)) (lf 3342673))) (node (node (node (lf 1597579) (lf 954868679756480519) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9150503894947532996662) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 891794099207192584) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 6494019616045590200356) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 864774695634141208) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 9150503904843137646664) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 999873890375893000) (lf 15101206735) (lf 15101206735)) (node (lf 2023655) (lf 891806190613872682) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 918828887084204072) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 9371972930014716657754) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909840411) (lf 738675011216506906) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 12953313433) (lf 8043600165833586163756) (lf 12953313433) (lf 12953313433)) (node (lf 125907840344261) (lf 134702523777060) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 122055723565144) (lf 141302345490641) (lf 141302345490641)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 1026930675263766600) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 9371954895824997842998) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 6272631650169745866760) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 101166076330020) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695889) (lf 8412490000317058220056) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 9371954905720602493000) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 999880490532716556) (lf 1745107) (lf 1745107)) (node (lf 2007261) (lf 999895880608448560) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 1144014369366392872) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691421881) (lf 1103464381204840456) (lf 106115691421881) (lf 106115691421881)) (node (lf 999919527894007962) (lf 936838892379308068) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559)) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 134701315194918) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 101165136805910) (lf 1876069) (lf 1876069)) (lf 94567328481320))) (node (node (node (lf 1122313) (lf 1008922873824018516) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 8043699256020504772672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747535) (lf 7674593206973476683784) (lf 7449747535) (lf 7449747535)) (node (lf 140753461969072) (lf 828755801064947750) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 5435957257) (lf 7822320290746845429784) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 9150566957436944203852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 7453232280287582666764) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153061708850118846) (lf 999910180299456586) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 221203) (lf 1144024264971190312) (lf 221203) (lf 221203)) (node (lf 9445602264933595545776) (lf 134702523580428) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305037) (lf 93468421193770) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 6778298373) (lf 9371927868729675431980) (lf 6778298373) (lf 6778298373)) (node (lf 48933703852103) (lf 134703731900490) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007335) (lf 828752501724708890) (lf 15504007335) (lf 15504007335)) (lf 126453166161960)))) (node (node (node (node (lf 548899) (lf 981884783653765174) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 7822320307239519846454) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 828739306377019400) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040009) (lf 7453367395972985421850) (lf 2040009) (lf 2040009))) (node (node (lf 614411) (lf 1144037459715145824) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 9371954901322555981888) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 7674701293364533772296) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 7674737338654227218470) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 9371927857734559154200) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 8486529211176512684116) (lf 4362592311) (lf 4362592311)) (node (lf 66526963769429) (lf 8781559983183671934988) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 1071964470836396100) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1035951066443415592) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715013) (lf 1103472078725873686) (lf 55530236715013) (lf 55530236715013)) (node (lf 14967070879) (lf 107762072354884) (lf 14967070879) (lf 14967070879)) (lf 3342681))) (node (node (node (lf 7158066364012550996100) (lf 1026926277485690944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 8412670160794827784246) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 999880490264281096) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 828759099465662500) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891447050372) (lf 981868287690604568) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 8412670170690432434248) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 693635715870965772) (lf 15101206733) (lf 15101206733)) (node (lf 8121139288) (lf 855785096081817648) (lf 8121139288) (lf 8121139288))) (node (node (lf 10256632912558071889926) (lf 1035922479140667432) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200551833775) (lf 8486529217773582450784) (lf 140200551833775) (lf 140200551833775)) (node (lf 414381199000682522) (lf 855768601528352794) (lf 414381199000682522) (lf 414381199000682522)) (lf 3293455)) (node (node (lf 15100747921) (lf 7379562415175108132908) (lf 15100747921) (lf 15100747921)) (node (lf 125908377247941) (lf 1103492970386636836) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 828747003898052630) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 83571943735320))) (node (node (node (lf 13221666949) (lf 1144024265575612488) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511147) (lf 9150620988537844842550) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 7231862342004387381256) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 7305793448880598712356) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302663) (lf 7527091320773662916632) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 9150620998433449492552) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794259) (lf 7453160222693544607756) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 936853188446388286) (lf 2089087) (lf 2089087))) (node (node (lf 84122774184073) (lf 1008911876090232872) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575609) (lf 134702523547656) (lf 12953575609) (lf 12953575609)) (node (lf 6241869901) (lf 792724803814817830) (lf 6241869901) (lf 6241869901)) (lf 3326247)) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 134702523875376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 486444291670442020) (lf 7674728322658879438870) (lf 486444291670442020) (lf 486444291670442020)) (lf 109960223064104))) (node (node (node (lf 40134926082057) (lf 1035944471856726100) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 9150503900445091135552) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 7453250292487068925960) (lf 6375989319) (lf 6375989319)) (node (lf 7919648850) (lf 7305703377987562766374) (lf 7919648850) (lf 7919648850))) (node (node (lf 11879456909) (lf 9150485864056349065240) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 9371954907919625748556) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002017000365523092) (lf 7010555458514021908492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067257) (lf 122058139484248) (lf 17249067257) (lf 17249067257))) (node (node (lf 120407194820755) (lf 1026932871938015272) (lf 120407194820755) (lf 120407194820755)) (node (lf 5570601027) (lf 134699570364428) (lf 5570601027) (lf 5570601027)) (node (lf 69825498701915) (lf 909823891684802608) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 94569074278532) (lf 9371954890327439704108) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 1103492972131467326) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 828753601236353050) (lf 16577781927) (lf 16577781927)) (lf 819749699509993516)))) (node (node (node (node (lf 1204357) (lf 1026920779927552054) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8486403093894271664182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500821782538) (lf 675621317093015560) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040681643) (lf 8191264180520473935898) (lf 16040681643) (lf 16040681643))) (node (node (lf 1663115) (lf 1117018061242564708) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 9150620994035402981440) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 7453367386077380771848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 936839987864404006) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 9150611964845915668504) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956087) (lf 9371981933915436531796) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865689) (lf 747680011448008726) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 999907975236354118) (lf 3260681) (lf 3260681))) (node (node (lf 1564831) (lf 1117018059967332392) (lf 1564831) (lf 1564831)) (node (lf 97926681115943860034904068) (lf 1103496267982045206) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1843297) (lf 936857584076980294) (lf 1843297) (lf 1843297)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 1144019867797536832) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 8265123229802647207990) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8191029983444245594120) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 7453277329477995986980) (lf 1958119) (lf 1958119))) (node (node (lf 647185) (lf 1116976278524985368) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 8265123239698251857992) (lf 12282388627) (lf 12282388627)) (node (lf 14027399313) (lf 792714907673296908) (lf 14027399313) (lf 14027399313)) (node (lf 16712130745) (lf 7453340386469849055280) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893331) (lf 900819985864507432) (lf 10268893331) (lf 10268893331)) (node (lf 1144019871287656606) (lf 9371981940512506298464) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 122610245066955) (lf 84672328171546) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 123155906756752) (lf 8486367059599694495788) (lf 123155906756752) (lf 123155906756752)) (node (lf 8412670172896167502018) (lf 1103512761596231716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 7453223278585886048278) (lf 15504023779) (lf 15504023779)) (lf 954846692946640920))) (node (node (node (lf 73735) (lf 1008918476045942860) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 7822320312737077985344) (lf 103915460059277) (lf 103915460059277)) (node (lf 936861435992506508) (lf 738665111585325064) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958097) (lf 891802892078989348) (lf 1958097) (lf 1958097))) (node (node (lf 1695903) (lf 7379562404179991855128) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 8265096220299510841420) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569875) (lf 6493947545257412608012) (lf 14698569875) (lf 14698569875)) (node (lf 69826907979838) (lf 909834889216999492) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 101715094462601) (lf 1144019866924613672) (lf 101715094462601) (lf 101715094462601)) (node (lf 17248559295) (lf 1103492968507588616) (lf 17248559295) (lf 17248559295)) (node (lf 794717) (lf 891803995617148966) (lf 794717) (lf 794717)) (lf 3309867)) (node (node (lf 12013887651) (lf 8412670155297269645356) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 1103492971191943216) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 891795195497594902) (lf 15369543845) (lf 15369543845)) (lf 116553870016523))) (node (node (node (lf 79791760605869319544422404) (lf 1144030862913814612) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243499) (lf 8412670166292385923136) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 7453277314084833198088) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 882806693175001126) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 8412634115505134338072) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261814) (lf 9150621000632472748108) (lf 136352328261814) (lf 136352328261814)) (node (lf 14161600663) (lf 882806691430170636) (lf 14161600663) (lf 14161600663)) (node (lf 2105593) (lf 882809986475393086) (lf 2105593) (lf 2105593))) (node (node (lf 119857170497674) (lf 981901273039798312) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161584323) (lf 134701181468708) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357932668928030) (lf 107764488765508) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162443)) (node (node (lf 1026915284114751620) (lf 9371981911925203976236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 134703328460868) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 828755800259641370) (lf 131407143297191) (lf 131407143297191)) (lf 954857688331354156))))) (node (node (node (node (node (lf 286725) (lf 1035922481624170540) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 8043645207327418089526) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512009) (lf 1103496271471706186) (lf 13490512009) (lf 13490512009)) (node (lf 15504023753) (lf 855785094605422618) (lf 15504023753) (lf 15504023753))) (node (node (lf 900799099506311300) (lf 1144034161448697946) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 8412697187890150195264) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 891813890416492552) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 999900283486847014) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 8265096191712208519192) (lf 1812127763) (lf 1812127763)) (node (lf 4228210715) (lf 8486484175180238897236) (lf 4228210715) (lf 4228210715)) (node (lf 135254830104774) (lf 7231979437793722482700) (lf 135254830104774) (lf 135254830104774)) (node (lf 17248821441) (lf 8191264200311683235902) (lf 17248821441) (lf 17248821441))) (node (node (lf 6174228492) (lf 1144030862041055272) (lf 6174228492) (lf 6174228492)) (node (lf 14161633475) (lf 134703328952388) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 891817189756682302) (lf 15101321423) (lf 15101321423)) (lf 3178833))) (node (node (node (lf 1597575) (lf 900825487650652224) (lf 1597575) (lf 1597575)) (node (lf 26391030841380) (lf 8265060179407863906358) (lf 26391030841380) (lf 26391030841380)) (node (lf 13758980291) (lf 101165002981384) (lf 13758980291) (lf 13758980291)) (node (lf 15168258218) (lf 7305658340891777351716) (lf 15168258218) (lf 15168258218))) (node (node (lf 81000834017446539126980612) (lf 1144050653854679160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 8265060189303468556360) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 7674755336560062316552) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 909828291207708714) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 819749693805658152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341855) (lf 9371954915616207143002) (lf 8523341855) (lf 8523341855)) (node (lf 12691792317210304249880) (lf 909809598033641494) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244301)) (node (node (lf 12819095703) (lf 7379517379178834346028) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 1103473179177041956) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332488683600) (lf 114359142121552) (lf 53332488683600) (lf 53332488683600)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 981894679258415176) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 8412724203990356328502) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 693629115311538184) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 891813892295540772) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 7822194189957278826520) (lf 1187975) (lf 1187975)) (node (lf 64875347238934) (lf 8412724213885960978504) (lf 64875347238934) (lf 64875347238934)) (node (lf 5704933443) (lf 909808497985142796) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 891809489148756016) (lf 2105589) (lf 2105589))) (node (node (lf 12282224791) (lf 1026920777309929512) (lf 12282224791) (lf 12282224791)) (node (lf 4362584112) (lf 9372063008604333998182) (lf 4362584112) (lf 4362584112)) (node (lf 999920078253867162) (lf 882795696850763812) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227941)) (node (node (lf 1335331) (lf 8265042159511796252716) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 1103490771497566246) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 7453277321781414592534) (lf 15504007331) (lf 15504007331)) (lf 1116976279532273688))) (node (node (node (lf 1237127) (lf 1117004867103031372) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 9150485886046581620800) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465227) (lf 7231871349203642138632) (lf 5436465227) (lf 5436465227)) (node (lf 2105553) (lf 936838888352776228) (lf 2105553) (lf 2105553))) (node (node (lf 3288473613) (lf 9150449835259330035736) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 8265123241897275113548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50583239802948) (lf 7010501415318493364236) (lf 50583239802948) (lf 50583239802948)) (node (lf 140204310257855) (lf 999907981276201030) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 828746454143238280) (lf 1026930672914726952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197695665) (lf 1103472078054785036) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853205) (lf 855777397621375018) (lf 14832853205) (lf 14832853205)) (lf 3309873)) (node (node (lf 55528357437477) (lf 8412697176895033917484) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 134702926594110) (lf 44535120453701) (lf 44535120453701)) (node (lf 531481387455791142) (lf 6125057707475405668378) (lf 531481387455791142) (lf 531481387455791142)) (lf 125353386082344)))) (node (node (node (node (lf 548875) (lf 900819990092513334) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 9150449851752004452406) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399305) (lf 134705073340504) (lf 14027399305) (lf 14027399305)) (node (lf 2040037) (lf 999900282681540634) (lf 2040037) (lf 2040037))) (node (node (lf 106507) (lf 1035951068926492768) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8412724209487914467392) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 7231979435594699227144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007269) (lf 7305793449980110340134) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 8412697165899917639704) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 8486511196778003169364) (lf 12953559213) (lf 12953559213)) (node (lf 135254830006422) (lf 7674755338759085572108) (lf 135254830006422) (lf 135254830006422)) (node (lf 3252619) (lf 891820484265033796) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1117012562409111592) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 16442884184) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862815) (lf 891820488291565636) (lf 140202833862815) (lf 140202833862815)) (lf 3178841))) (node (node (node (lf 1335443) (lf 954868683447631936) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 9371864823832450269238) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 909808497716707336) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 828755800930730020) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 900803493189976088) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460911) (lf 9371864833728054919240) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556937) (lf 1071931485487562760) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 7674755355251759988778) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 954857684640038952) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117047) (lf 9150621008329054142554) (lf 140200686117047) (lf 140200686117047)) (node (lf 423388948615282762) (lf 747682210471264282) (lf 423388948615282762) (lf 423388948615282762)) (lf 3211535)) (node (node (lf 15100797081) (lf 8412535047308448284716) (lf 15100797081) (lf 15100797081)) (node (lf 112713432342661) (lf 1103486373316771876) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321425) (lf 130851816718424) (lf 15101321425) (lf 15101321425)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1035937874518523976) (lf 11074117765) (lf 11074117765)) (node (lf 486415151055323172) (lf 8486529194683838267446) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 999900283352629284) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 8486276976612030644248) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 8486529204579442917448) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586323) (lf 1071938084570775564) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 882809992917844030) (lf 2007229) (lf 2007229))) (node (node (lf 5905784854) (lf 900825483422728232) (lf 5905784854) (lf 5905784854)) (node (lf 106115691421873) (lf 1103472077786349576) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810525) (lf 90169886310436) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 11208532131) (lf 9371846803936382615596) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1103503965637296166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59380406698052) (lf 7453340372176197894166) (lf 59380406698052) (lf 59380406698052)) (lf 100064618266664))) (node (node (node (lf 22541666230281) (lf 1008922874092453972) (lf 22541666230281) (lf 22541666230281)) (node (lf 846773498580074636) (lf 8265060184905422045248) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 747672310840082440) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 7453250308979743342630) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 8043681219631762702360) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 9371927886321861476428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 7453250294686092181516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153061708849987774) (lf 1071967774337515594) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 745499) (lf 954875276826345512) (lf 745499) (lf 745499)) (node (lf 1597507) (lf 1103490769752735756) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 101166882127920) (lf 14832804045) (lf 14832804045)) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 8412724198492798189612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 134704134553680) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 7010501423015074758682) (lf 16040911047) (lf 16040911047)) (lf 136348502523944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381149601846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 8043681236124437119030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 7231754255613330292744) (lf 50032947060803) (lf 50032947060803)) (node (lf 136354878750920) (lf 7453376403172240179226) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1155211) (lf 1144037459983581280) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8486529200181396406336) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 855758701897170952) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 891803991590617126) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 9150593950447406153752) (lf 12013756563) (lf 12013756563)) (node (lf 4362592303) (lf 9150611997831264501844) (lf 4362592303) (lf 4362592303)) (node (lf 53332287332377) (lf 999876089399148556) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7674755370644922777670) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 1117015860944044072) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1103478675795738646) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587343) (lf 999906879348654148) (lf 17114587343) (lf 17114587343)) (lf 3244383))) (node (node (node (lf 1089541) (lf 1035933476472012864) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 8486457137089800208438) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1071938084302340104) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648378493358686254) (lf 7010555471708161441828) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 139275) (lf 1008889885857480728) (lf 139275) (lf 139275)) (node (lf 12953460881) (lf 8486457146985404858440) (lf 12953460881) (lf 12953460881)) (node (lf 14027432081) (lf 738671712144752652) (lf 14027432081) (lf 14027432081)) (node (lf 991350) (lf 909828291610361904) (lf 991350) (lf 991350))) (node (node (lf 10256632915856673923078) (lf 1116987273641295912) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200551833759) (lf 9150612004428334268512) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350219) (lf 882790199292624922) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 15101075609) (lf 7822284272944942678060) (lf 15101075609) (lf 15101075609)) (node (lf 117111747289221) (lf 1103496268921569316) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 7453178242589612261398) (lf 1859683) (lf 1859683)) (lf 774702708119928856))) (node (node (node (lf 13221798021) (lf 1144024265844047944) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 9371981917422762115126) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 7305649318299359805448) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773452495) (lf 7674728330355460833316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 8412535036313332006936) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 9371981927318366765128) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 7674521151578461880332) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 104465953390654) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462613) (lf 1026926274868150312) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744825) (lf 1103486371437723656) (lf 141300197744825) (lf 141300197744825)) (node (lf 761947) (lf 101166211039270) (lf 761947) (lf 761947)) (lf 3162411)) (node (node (lf 11476983971) (lf 9371864818334892130348) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 1103486374122078256) (lf 113812943986883) (lf 113812943986883)) (node (lf 59380406452260) (lf 882787996242837526) (lf 59380406452260) (lf 59380406452260)) (lf 109955994943499))) (node (node (node (lf 79790579942186610048679940) (lf 1117009264881107028) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 9371864829330008408128) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 828759097586614280) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 7453277330577507614758) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 9371846792941266337816) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297241) (lf 8486529206778466173004) (lf 136901614297241) (lf 136901614297241)) (node (lf 1098999269653250196) (lf 7453277316283856453644) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105599) (lf 130854232637528) (lf 2105599) (lf 2105599))) (node (node (lf 86871821664394) (lf 1035940071326973992) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033746499) (lf 1103503963892465676) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701903) (lf 936845489449074736) (lf 69825498701903) (lf 69825498701903)) (lf 3260743)) (node (node (lf 125355869642914) (lf 9150611975841031946284) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 134702925807678) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 7453232287984164061210) (lf 15503777959) (lf 15503777959)) (lf 900814488306286599)))) (node (node (node (node (lf 1335429) (lf 1035927978913873974) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 9150485880549023481910) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500754599946) (lf 693635715602530312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 8781559990880253329434) (lf 15235375275) (lf 15235375275))) (node (node (lf 1155085) (lf 1144039659006836836) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 9371981922920320254016) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502292496) (lf 7674728314962298044424) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 999890383050309670) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 9371972893730832941080) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956063) (lf 9372062998708729348180) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526963769417) (lf 765694409957523478) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 936859779073704010) (lf 3293449) (lf 3293449))) (node (node (lf 1826975) (lf 1144039658134208552) (lf 1826975) (lf 1826975)) (node (lf 112713432342723) (lf 1103503964563554326) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018385) (lf 108861583982662) (lf 53332690018385) (lf 53332690018385)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 918844284206678088) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 8412697182392592056374) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 6051225685288554807304) (lf 59928820162573) (lf 59928820162573)) (node (lf 2089199) (lf 7674638258362913259556) (lf 2089199) (lf 2089199))) (node (node (lf 253963) (lf 1143997876691861528) (lf 253963) (lf 253963)) (node (lf 100067571941522) (lf 8412697192288196706376) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101206673) (lf 101165003014156) (lf 15101206673) (lf 15101206673)) (node (lf 17249018041) (lf 855780692129726512) (lf 17249018041) (lf 17249018041))) (node (node (lf 100615985504407) (lf 918834384642424872) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019871287591070) (lf 9372063005305799114848) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245066907) (lf 747687708029403172) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 123158188507288) (lf 9150449846254446313516) (lf 123158188507288) (lf 123158188507288)) (node (lf 7822338331541218279556) (lf 1103478676869480486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876195) (lf 828753600967917590) (lf 1876195) (lf 1876195)) (lf 981868290979348504))) (node (node (node (lf 188423) (lf 1026932874555457612) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 8043681241621995257920) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989769868) (lf 8191093033839028895752) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1958065) (lf 8191246171619522560036) (lf 1958065) (lf 1958065))) (node (node (lf 1695919) (lf 7822284261949826400280) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 8412670172889455689804) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 828747003226963980) (lf 1744981) (lf 1744981)) (node (lf 69826371108926) (lf 936856486981271620) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 10268876937) (lf 918844280247222312) (lf 10268876937) (lf 10268876937)) (node (lf 106115557171377) (lf 1103496267042521096) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241820749) (lf 909818394126663718) (lf 6241820749) (lf 6241820749)) (lf 3326251)) (node (node (lf 15235113123) (lf 8486457131592242069548) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 1103496269726875696) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 7674755344256643710998) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 116557561364520))) (node (node (node (lf 79791760605869320014209030) (lf 1008926172627337306) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468971) (lf 8486457142587358347328) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 7674638242969750470664) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 891813892429758502) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 8486421091800106762264) (lf 1450129) (lf 1450129)) (node (lf 1116998273120780440) (lf 9371981929517390020684) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577716423) (lf 891813890684928012) (lf 16577716423) (lf 16577716423)) (node (lf 17249018081) (lf 7674737351848366751806) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590588432522) (lf 1008922871206674472) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 134701315686438) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382577569822) (lf 108864000393286) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195211)) (node (node (lf 125355869642884) (lf 9372062976718496792620) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512069) (lf 1103503967650562116) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 7010528444612839030810) (lf 135805189808295) (lf 135805189808295)) (lf 981879286095626284))))))
set_option maxRecDepth 524288 in
private def p37179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29a857c149003a4112856c15501051dd6049900e8e63030c39887ab0eea420a842cff90e2d1cb606190850e5942ae02e80950e26421a83ac05d20e942a61bb841e841f083c06150a784f63f62852c7730eff1ebc3bf50a381360a1c07050a180ba030c39687ad0e2e01ec00381fea13f0ad4070509d81fe06f23b8c7710f5a1e1c250509b80d20a24070509987ea126a84ac18f0122425284bc2c31fc5425608390938586403a848c039014d423e0ad81ba8e6b030c39a879b0f4e18ea846c2890cd9422e819875aa0eb088c83a508788ce01741bb9086a1130174843c3ef079d41d683a8fd8a0fb41f406150858f5a1e1c24e508380ba0fbc1e94fdd9fba030a840c4b701c141fe07b826ea0fb1cc4819807a8e6f1cdc061507b8dae15fa387c05d0e1d41e639680c2a0ef08f415341ff83fe083283acf7905551d4e10587530f361d0409c5057a0ae1d4a839c05d044200ec03b501ba0661d92809c6d70c753f8e02e90130f361d4c1058011000e3f8a809c05d0e3e1d0480d420fa026083a7fac23d05711c2e00b80c31fea1c2a3aec79b0eb941c61aa8304a0df3dfc178506d80a63d72835c1d104d541a6084903e8ef71da43bd474b8e96030a833c04f04b641960e881f48e5f1cbc0615063856609aa803c1cf200d41860b08304a0bf40cc3934131820e04c27e6c0691f994176145833ea0b70a841a550598f1a1da439550578f361ca282ac19f0381414e07a826105713fa604b80f504c23fa2825c09920953f361448fcc9fd708cc7f5875aa0a315cc2854f778e6a030a3abc7571eee0a8a816c1cd205a3f62827c4b50cd941360d18342a097042c0be504986460c2a823c0f31fa5411607c81590105410e24080e0a08312342cd503f80ce069c1698148a06b059481a4fc982ca3f2281ec7ad0ead40ee0788082a073019407e840f011540de3d5874ea06b0d5407c81baa0671eac38d413380be04ca807c05f201d40c606e8342a0331d6480c82a69ed7011c7b547258f5e1c92817cfd7054d407e0498061039a407c816c23320571d34814c7af0eb1404e809874ea017018480f474b8e5a1eb43914715848e0a9a389c77b01861c5439b47098e961d4c38487130e2e1de480550278e62030a387c0c30e5a1cc4384870f0e2e1dd4805d00b00f540963d58774a0471d4c3cd8778a0431d9c153501f839a083280ec37707a9406e03b800502613d360248f4ca0331ebc3b15017813a405623d80e0a0234044061473d8f561cf2809c7ab0e6140463998f670261403e06187310e1e1cf409c500d81861cd415487678e261d9a805c009079d3f4e04b8fd28e731eb439c4fef80be3fba804c14b01053f5603b80c31faa1c5a803c29500d20b4410a500587fa0f02801c15d0a193f7e7ef874aa00306340984fff852a0bb27fec7ad0e953fee03280829ff31eb43b84ff781861cc4387877507993fd63d7872e9fe70d6419f4fdd9fba1cd27f8c0c905713fbe0838fed81861cc47f5c70f0e7a04ca7f4c04f01593f9e08481489fcb058c041473f8e7e1e943a84fe3826201dc7f0c7391fbf1eb438b4fdd84163f6e389875283ff1d4c06187130e6907de0fb801f03fd05ee04c817a82ff02640bf4fd9839a082a0bfc11102fd3f5e06187611fab1eb43964fd3809a02b27e8c0c901960d0a7e7c069052a3f360e78214811301940444fcb804200cc0fa440b8096102a7e4c0f901053f1e04c817e9f8b0f242864fc3891216d219ec6950d6d0cee19e80db06753f0606e833e9f7f154c7ce4fbd8dee19143764fbb8d220eac2b784ee9f731a443604fb783b2076c3454fb58aba168a7d9c14305d93ec634b86b49f5f05bc0c24fad8d2a1b727d5c29d068d3ea608081c09f4f1a94346870105ea1b0235cc6950d713e967af80349f47074402781f89f431a7436e4f9f8d321ada7cec4c509c53e6e10282c49f3312dc3364f978d421bb27cac05303f13e4e07f82b89f230adc15780e09f1f0a4411d4f8d8ad210a422d4f8b8d3a0c741624f89803a00c41df4f8783a2096411d4f858a0213e408d4f8380ca03ec0414f81821a04827a0c3811e813dfe0a9810902413df6090802f03f53dee1538f798e963dde3d687609eeb0324066859b0d5214327b9c6fb1ee30c3c3694f6f819a03740de4f639ec614327b6c06b0d5a0f8a7b5c06501f2057c042400180120014000846907da0f340998f698eee3d9e3d2873e9ecb01ac24185f387c617ac2f9868a9ec7067c354859a9ec3034c06c80349ebf074c0ea868a8a131ab4284806b09060f8a7aec16102413d6e07c819b02b206ea7acc48d01c13d5e2b6845e9eab19fc342850a9ea703e4032816501053d460a9810902453d3e2b68462838b031c06a81c0837f071406481be9e9b019420780869e971a3435086c09e93036c0e04f4780ca03ec0434f4580ca10340434f4389361dc43d687869e83027424184308a1f143c34085088b5b16cc2d886d28b5316b42d486d29e7f067c0dd81bd0e0e16ac3694f3d8a1614243568f3a9e6b02741bd8f349e7711f403583fd06f20f8a205c06501fa102c0434f39833e16bc79bc47f0b353cd6223847b08613cce34c85230d713cc60eb823a9e5f19ec796c56d0da512ee2a88530895312a425d80e082f304640bc4f2b8a3e1aea794c6990d71134e26884d300693c9e0eb828f0439) (ReplayFast.packedGroup 6 0x1d3c70082ef19de1d4c38a8ea6a0db04042604715a1b241b40738ffd0ec209d438a50d984ea0b0410581c920db38cc7e48d6a8ea73aa40c782c105ce370c083875318ea088c16080e704ea063c083875321e231d2822c7511ece04e23a9c27521761d4c719474f9d1609d41778fd9058207343a7904519c60904119875b206e082c10f82231be2382485d8c42a08b073413a90d90eb640dc105821f04460c1c6498e51009241127e4c10920d91d3e74581cd04ea0bbc7ec82c11f9238446718db704821d3c1198c430eb6088c87ed037214d3f260e6827521b21d6c81b820b04460c1c7e48c92a1b308cc18382411a110bbe1778ea2a157042475ec15702413a8e7518ebd060e380a177c2ef1d163f648558e0121b231d287cc0f701594366075822304ea436487e8275044603ac87c90d8a1f7013c85750f997a6066c6b590f5809a43ea86ccea9031e0b046e18fe3029635ac87a82bd216f1ac417850ab9d160bbc7ec81cd04ea0b048558c930446429c3a69029046608f48238d88a1570b0485550b5809e02b2855d0ab04460c1c62150ad8e7a04e2855c1cd04ea429c3a6902904660c1c11e90471a710bbe0228fd91ea64114173c2e70d060bba811d023079d3a2e6fb90f91d1542a60838138a02711e4809475784e61d5a3a5c08f0e9507fe03081fe841f018410745f380d617ca84cc46f215541d613a90748e13018c38445098a12142a7b2c3811ec942560769098a1230254854507b88f241ea844c28121294076238901c9efb014c7be507980d642da80fc06b21691ebe23490888f5b023c84847ab84f6407a3d4c05303e901ee02e807a80ef017403b407d80ba01f203cc05d00f101fe02e807e8417018410540a7811e029a119c09304650f4603183d0879f018c1e7441b812a106a1e6c06307990f5603183d487a7018c1e9421180c20842106c061041904e602f8138826b017c09a413780be04da20cc0950831107604a841c883f025420f47a780ce42b23d2c15b21b11c363d5870c8f231eac3c847478f561d1a3cfc7ad20f11e763d6879e8efb1eb43be47698ed21ea23cdc7690f391e563b487948f1b1da43c6476f8ed21dba3ccc79b0f4d1d263cd87488f271e943cc476d8f4a1e4a3a2c7af0ed91c463d78744802f1c4400b470d8e1a005a853c061214d4006083805f2001442607880451ff541160329044a06b067481a4fb98d463ee27c7c09b1f1d3e060298f809f0f026c7c34431813a10c205ac097016902c604b80b0842b01a410a421d80d2087210cc0690431085e0348216843701a410d423b813608ea798c09b1e6113c634884f087c701ac1f1414980ce0522042c0650109022e032808a815f025c05740ad812e02b2059c0970165177e34785de89ef1a4427b44f38d2213ca277c69109dd13d634884f4810f019404346c18d1a1b020bcc09902f105de04c817682fb02640be506982ae41a27a3c0491e8d3d3607e8f4c9e4f01a479351078df21b4a880c29920853f667ec910122091d5e3ab8232a20b3f9c6c45101a2023f62881c0670336056c0a45101a2023f9c6b551019fce0c1c69c4fe78336019c0a98fe6a1ff172401a50fd82b63a9a38dc71b0f561d9415550fb81e6025c05681bb215e43de1878266a1e719e431350af81e6025c05780ad037a06ec13287071e5940ee033819b02b20522816c06703360564857475984661d643d7876305460d140dd4ce9848208fc6744feb808a019c81d4fd99fd63f647458ebd1c223aa47e4cfc91a1240b4728804921cf3d4c769502d84ea02440e6824104661d643d7876301ce3f9610f82a69f9301940228fc91da53f667ec90f71c053f6613b8fe501063f647008dc3031e041c16187531c660124873475380c2072410f87529fb31d3c1838db68e9f0b0c0e6809300c209dc1838ce3048208cc3ad87ab0e9e3f6410f902d009237c2041c0651abe03e4023815f01053f967f2804521cf3d4c7534fe5860e3f92804c04501e201948044fe5808a03c470480651fca34e2816c0651f923822098c18f00c20b0c0984feba05a439c7458ebd1c223aa46498dcf1fd605347824feb820e06340e6809104ea01846c480f31fa608f47f550e7a1f640b487390f2a1eb013409050f3850201848798c431c0638041118093039a3f643a787ab1a721d6c823823d046540b687a902d21ce43ee73783071bed439e16190e71b6d40b687a902d21ea43cc87cc3071cdd43ce87990f7860e3a8a879c3070502063c6e18c75044643ca87ace8b1d7a38447548c931a1209d404881cd044603ac1209019046540b66fb8c431c06338c70080610502088c0478241205943ce07590f19fc643be0a68eb0a1db166c875c4d50a9543a637b86f0a1cf0b0c1838dc2a1cb1b24368836ca1c73adc1118c88a1c33a041618dca8f0b1da43c24f8380923e0a856c0472159437e01883c4a1bb02640d290b2a1b7185417e50d980d2066c16b8148a1af073c86ac29721a701a42f88216a1a3066c07050cf82aa1432866c1cf03f5432e09d811a8e670f7428640c381861ccc3d287990af1431e03290c6a193166c0d4850ca18f012404350c581e606ea861c47f0cd943060228f52a17f140417850bd8e66030a81dc15d207542ee0248f52a173066c28550b7880e021a85ac10308fa0382859c103216311fc070474b8e96)) (q (ReplayFast.packedGroup 6 0x40d480c5145834e0a2c1a982d3067144fe31f862499d3011c6744d9b84f607340498061204e40dc6cd4c93857240a411e82329887324c89f8c42a2871d6c39e8136a2830d94704513f8e9e34e2873c28d0571324e8738307192544f60a981baa1cf0c1c6c4804721cd434603390d0a203063c0c68dce9d17020c8808e8aa22b16e42ea51019abe03fc1ac819d037605847404f5981be130275bc0ff0b5a1302751c5af038139de0d583389c7b15bc3694e03851606ac85942ef83560bba6e3c5c50c4d35d62668fba99ef0dc41e640b18c820382041c08301623ada63ec1a700ce4402058c08301623a9a3acc37d07850bbe14c8f5885ab16fc31340b181061d64704408385de02c40418e771c0633dc81a8c7d01ca00e46ba90691b8e063416a8ea3029a3b2216ac16117ba088471e805305a943c666a9069198d33be2b784f08107020c05882ef19de380467181cd0482039c81a8c4304464452677c08301620bbc3ac8cef206a31d487890ef1b8641a46b550f1a06a31d4111835501ce43c46e182d302b60bea878c03900ee39be38b8df78e72448a041cdf7010639ba058c2ef016243c289dc03303f53a8e0838ea2a1e32f748788d74a26311f426051298cce1b4a058c2ef01622f4c6b590f1833a43c288fc35501e6067484750e384ca1b4a86cc0f708ae02ba058c0f301610d5e1ab86d2a18300cc1e050098f3e1cdc38b877b21c502c686c90c1226202c480447ab87f201fa058c14b21b243040588c43223e05846f887ab009e44a2898c2230eb2310a871c07b00120f32804d00905dd43660418df699d3058c7fd4c39a2620ce23acc08305de02c43ac8223039a09cc86c874f21c60d54674816120d20bec1198c3905821d6c0c68107215943666c09035185d33a61208ce9217630623acc75921b144de0a581baa1b3438c80cc74f1b011d66079819d06aa1d64689c16103751d6611190d902ca30ba3abc02503e902c6058875701060bbc3ac80cb020203ac0e68d13226e3402689d13b01d60734139835520d244dc0ce80610126343c66a818d067e0ce416090a71fb63ddc235846d2032344a89dc1cd198e03ac89bc2412229444603b80391a0143ee0e68ffd1b37082c635c2c106711d66058875701d6020c0e6827305de366c3ac814b02c23404120803918d51d660ce81cd0eb243ec680906919aa34460a68d10a1f707340ce87591a020d548348cd52222444a80cc6e91a29366e0588757010640640a587ab0482331a3d5c1cd04e61eac11985e10eb640cc6cd501985de0674058875701060734663875981d609cc04982410eb102c63ab808305de02c489b814b033a03ac5f6901921f6392289acf5f03f944b6819807aa16b05346d250af89163a661bc83e28163067407581cd04e642bc89690b5016244d4823823d1d3208cc1a2875b206601fc895c0f317da3bac89583f91dd144d685780b11b01442e07583f9221502c6896804f01e603ac0e6827302c244ec3a68fdb20521c7c119807f226a08f46d283f9016211546d1513b81e60734139900b0bc2366c38b903d225208ca6cdc0eb00fe44d46d283f907e2368c79d8d9aa25b447c724911f02c2352a857c19d21b242bc896513581d601dc01e8d90a15f013c5f690aea25b4364724911f81d609cc11f8ceca013067489a4c598d1a0bfa3abc08305de3164804814b0eae039c60c8d01039a09cc1aa90bb19d208cc3ad903722591d5e0a581cd04e6024c88f8c1904821d5a88fc14b01f2447c89cc0491ff543f687e875aa01331641779009191244de079819d029644d61aa81baa2670cec19c86a922630a64375512d8416444616082fa8eaf08cc3ab875b068a40dc10582c105f6322262cc2ef18b2039c888912d183144be1b883cea25b039c81a8d00a223444462c5129847a02b2888c2ef222244a2895c5ad038144a65ae819d185e43c4644512786aa0bea888c2ef033a03bc071804522223dac0af80af206a06f42578ee8a2431aa43754c5981063164890512582120522890c1cd04e6448460c824104661d6c39e903704160b046178fe71872448e0c68107026544863a7911f2176360288fc1cd19d2445262cc08305de31640e68093033a03cc823823d0eae0d140dd815f02c2322288ec1f5223707543135019839a09cc11f901898b3020c8888c588dc30a64370833ea22f0de41ff83c2a16b013c0798265015931660799117047a08fc85a8c58a2331ba414c8340a22f073488ac2732031444e853873f200144468608d809bb3374c6ef8f3b1bb11af61ff85f285ab3df47c081210bb6043c34582d50d7a0c0287ac34506713a66139809305461d5c3b28007206601da6e0c379078533b60e5803b18d708cc8458076810709cc17790f519da0904073808318d63a046e081611abd37061aa8ced007201740ce80931abe41a46e082fb031a0b0474d814d20021cec7b387250e3a42f40538079092606ec0808e98a21f09cc0e59019a03208ca1bec37f06fa1a2a886c1910f3d3f8603b8fe1200143d687a8e80a21711b424e4f4b8dea3d2a87ac2ef033a2f246af90f182c243d286cc35501e641be0ce81ba9fb31be435485890dd53a8e03b87170e7204ca177c2ef1d451d4e35280531f0241ba3a7c0f90e2b057c0238ffa85df3a2c3a782ef043e088c7198ea7217631d2177cfd91d16) (q (ReplayFast.packedGroup 6 0x52c6718d011c12411c0268263037e04ac34885ac99c736042d9cd0919c616cc69c4d099a2a16cc6888cd520d20c1c68445b384f60734823823d04c608cc70085b29a2b349c663911f1b11343e6878ee91a2a377c0a68f1e9a2b386488f8d149b6f00ec03d4c938b9643fa252c4a508d611d478b44a59e4211a478c43cb9d1601f40a58083079645046f880ff01b606740cd819f1c2236dc70e8e1f04f6073403080930326324a1e5c0830cd6020c03e8e8b01fe052c252814b1b9e03fc13d81cd00c2024c6f880db0316067c1838f0307963c1a704c0ff009a02bc095856f0d220daa693d0b51a4d36261838d889be303fc0dd4c6b81b606ea62cc6ab0dd51d4e2c485b4894b0d6483743cb88d6324a16dc2cf05b60e0e1c283830d150e763bd83cc864315b422d407d81060c8403e839d18ea03b43358eae82630b0c098873f04150e7603e839d010501f61908083188603b4880832118860394076808300fa19ac68742618f2615f203ec321188603b405d80e31d16020c1e58c59094a0a2c1ac819d208e1d4c87d826304c2392438b803b225601f262cc221208e09843358e60894b0f2c1908c4301da3a2c05d8083039a411c11e826304661d6c39e9037214e0b047f384a50b66438476945b386ca05840df8c590b59129678181311bbd0f2e1908c4301da3a2c0418df1079608843358eb6879703b46358ee900da06741ac828b012e038c0dd81c10b6216cc0b38e51094a02cc13183ca98d731ac332862498d7447c0ce83590516377c63591129be30c846218df101050dae1b583630da5380616090fc9be303b43358d149ad711f41f14d15860e3c0a689c40f011533a626684ee87972fb4369432181060c841e58ce91d4d343614580ff1a2933a66b5835301fe1d4e0ce8d1287970c8475383211d160f2c0418ce9044238cc6b5875306ca05848308f8105f61a941784ce99c023aa40c78281212e370c3a9cd6b02ae03fc1b2819b03751ca60e490731fbe082a249c74f1ad50f2e190808318ea0e767538ce91ad50c867458083039a09ec621832105160e741e58e0906a6338c01c80ff057219ac11e8e150466422c03c43cb873a0a2c1e582211be238241a9905287970e74704828b04f60d4c8298df120e60f2c38b818b21f50f2e145827b0126018483987170f3e43ec70f81ab1c390e76145839d03160644249822107962fb47248eed01fe0d6415c825f0cd21b4c2d581c087970d4c1ce818d092608841e5828b01fe0ae411e8ced039a09ec119875b206e40cc6868d2687970f2c3a944938e52124c1ce818b051609ec1ac8e168e53124c1ce87290ea53ade7f48e608e53062c145827b20e61c5c1ac90fa89270e740c6818b051609ec1a990fb0e2e41cc03b803921e20f2e1a9828b20a6447c6de439d84f60734030839d0796088424980ff0e5139961ff83e28e530a2c04987291eee1d74119823d1a2b0d6415c47298cd6197c774846d1ddd124e07f83530516024c15c823d04661d6c814875d20661cbc39484651a2a00e43d680790866124c1f28353033a06ec0b08d4b1716368c12f8eb69a2b19ac32f8d0f08da34521e5c39d07960a2c13d8359033a385e87d871722210f2e0e6827b079608cc11e828b06a6451415c80c921f60ce438b82c100ee444c01c8cd4873b09ec1ce8717039a40f4119823d1c2e360407a8fd29ca3019c0d380e09c2f0e7438b827b039a40f4119823d01ea0a2c1a982b8873b0a2c839839d06a61d4e7f48e48873b03d413d81cd0126018482982b9047a19ac32f82331cc240d4732432198863a2c13d81cd01061d4c7088e17073a062c0cb81931c3a36dc07f8e510e2e40f4119831906420c9c11e8e090cd20d940ad82b911a623a414682db0dd9394607f8ce3007201e4704836502b6385470dc5af03850e76621875301063a2c70b839d1c21385670c83f91c350e7672882211be2338c01c827b039a3f2403c87170e3240f43a28233047a029469c80530f5207dc01785cd0bba04a470a84df07393f267288e09044237c469c827b039a3f246db82c3228608cc11e81f70bba38541fb8e1a9ca3338c13d81cd0796425c1198db7048637c47048fc91a71385e7088e17211e441438b90731ca144167fe8321214d385e708908f04f6425c6db827b012601847f48df120e61c5c3cf8e17220319ac70c435f86be1b4a70bc46908d6385c2808e1ca11f0884728cfe91be1376635486f90b121bba6e5c3f900f23226390878d09411d4e6218e8b1912088404183071ca23b4c1b28d8902c241843a982fa9a1b372c66a816100720bec03c82c11bc208441fc83f107ee17846ec4ced833633b2685c1a9029133b61b2908e9913020c7458c4319da32241838d09007201dc38b8ffd214e0b0488243cb84f6024c030875b205240cc81b872f00ee01fc8058465007a00e41f283cb0bc2342c74c8d0c9913020c7458c4319da0c1c13d8c89025a36248808e5122361ea2880c27b20e61c5c7fe90a720161a7c1634dcf86ca0c1c7694ced9b9e09ec8808fe305863b4c1608ced1b12058417d4ced99da373e1838dce99db09ec7f182c306ca3b4a644c23d04c233b47284c438106322462150198ca61baa70fc47908d6387c3328e1899d303ec6744c8981fe40646445035a05211b43974c8999120d4c0ce8d13185d324e649872ea033) (ReplayFast.packedGroup 6 0x36c462687d384461f4a6b3c09b1acd33d6121823f19e93e761b083690da520661b0836906aa0d94068802b042a08f404e80970036026c0fa88191f3a0c1c16a87e919cd206640c881d235315743624f9d847a006c01581f5013636c43f4868f0da538de66e81f519b1337604b8099048608fc66e4ce799ce090471b47e983ca07ac3f44e31813a025c25a845e9bd3027404c85850a9136ee2ac86c490bf027404d862d10bd36c67188dbb058638823dfc5171f391af60158029057e0be440587bf0052006c09080d3005a1a3426686a320a61af42864d1f813a02642b38db08f7f0be43df88130ac2033c062809d037a06140b78c7510291efe01482f90036048406280cf1bd206f440580d10056085417c87bf018a006c7fd8d1f06aa376268fc80b01a2033c04d8099068646a468f8d24a35302648da82c3235246ea8dacc29029a36328d4c16f1a5d347e68f83071a311efe04c87bf02de34646978deb85860c2a6f4c2f92352033c0628de78aca06f2419c80b104620cc0b78885013a02648da84d51152153419191bc99b3025c04d809919b237a41208dea9b63133c2a54833861620cc41180d1005602646d882150fe207944124db1847a006c01581f49067208c404830b064622a48db91c29063025c04d826c904b379c1618db0901703440678029029220c4405882510660d0c8da91cb05f247228e5c82501a2033c418880b10660d0c8da919b239322148e3c16f0615471601c8076a37b15cc7d04eb78dfa467a405c0cf018a0c4c75b880b1bb2070275bc8311d6e1c0437d91bc9d6f033c014814910620c4c8d2882306463adc45451c3861e025c00d809b00563dcc8e0ce0104d946f641183231151469617c919e9063033c0148831234a0c4c0a4809d013620948de91bf8cbe18928dec15b21c920968d291a3101746f4412831b101546f618a8323107946ee4438323102946e600d802b03f546de3689063812e026c831485f85aa217a8dac09d013213542c9854ca36302743ff8c751001469606880cf10660d0c8d1c09d013644fa419cfe70052440c6bd4831a35204b47f38833102a20c48d183130d320b1a8d1c0cf005246a440a90350292468c19188871bb246948d891b3813646b61838d6ca34706dc8d28d8c906320548d088309067033c7f3903501a202648da83391066202c0b791a31bb2209418d8d34906746cc8db8315064646b441951b782de026469a51b5819e00a40a481b71fce40d47cf91a3a34646ce0b791b1813234f28d7c029003604a240ec09d013618b440e51ad9bb220f28d5c5750a6146a604e809921d5469e01c807920be1eb240ec2d510394696435851510fd468e4098515103120ce4198515105e0c54409483390660c5440c51a1862a0d228cfc6a30d81467631f866ca3371a8c8ccc7010d81465e14781d7042d4656144918aa32726044b7839112c1464624485f2a31f07740ef868aa31b024c1398f76a317073c10b518988de0ddc1ea90a5083d39961bc8e64a30f03fc1b282b8a30b11cc1bb85e307a9460e2f183d2a30315a4781517f812a11c43cf517d81d603b471f457d8b3e15f28bdc1a302ed45e634d86daa2ef03fc8bac19d01c145ce07f9171833e03828b7cee107ea3bc28b6c28704a645ae0e8823aa2d303e489c5167809202128b2c4d709fe0e14345515b80ce456a8b1c0570eb1457e21b843519850c0e18186a3033a457a8b0cccb029a32ca8afc1c30dfe457617d86c0a2b701ac287515989161baa8abc10101e633226ebc3f907ea375a8aac053024d454e1458338a2a30a2c15c514f81360a44070514d820e32d28a5c0cb06713fb602f8feca293015c2ee81faa28f015c01a51438df21baa8a0c589067544ae158830f015209aa88fc273039608fc119511b81be033410b801f010d0f1e24183c6a227068c1488338a223081473d510f8b721742882c7010da544062b586d2825715ac27741258256007409250ff899e3eea87ec4cf09dd0f1e1c083e2877b0ef401083c6a1f71bf436950f180a2113c1bd83bea1df159c26784f0a1c3133c27a50b58c621b62858c3b509e9427e0a1908f8d621442845c6b105d541a61d89053899a13ca826c3b109ed40ee18e82c6a06b13342785021876a177a80ec10b02ed3fa62148c749f931ac40a182ea9e8b16fc3104f218ad210a42a24f1f8d62050c2854f1985220cfa78bc7050da53c1e2e185c100693c0e26a85469ddf0244049830c9ddb0ab484f4ea78aa63a9a769c64b01c13ade3548eaf8c7e1bb2754c47f097e0382753c4c50a693a8e148904c9d1701843bc90251fb6409c006820c9cc3025c07980e09c6700740fa4e1f8ad2152a70ec051015d386602981fa9c2f04047514cf981da03940758cf89c2b0f3c842807a9c23067c08090b09c13017c80e8f690271380634781fa9b9f17143104dc3807a0fac1e7908500f136266c48ec707ee3b026c4c3eb07e23b126c0c045015d34e6088903a9a2b008c7e34d118b2213542a2453f834204440bb41798a7e05e2687c6a90dd9342607d8ced80963d12671c157029131d626a85650b021512621c10b0b6706640bb449381d2010421e80a6810740843a0407d847e443a037c08300fa01bc75380ff092633b46e14493892643bc63a43cb81fe33b2037c07d01063a2c1e58c4300de03b40728d0f0b66)))) (q (q (ReplayFast.packedGroup 6 0x19ac30781fb1c81473e83191cd81aa031c0e151cb8d4647023e1c7b500d2006401281fb0f8607a471551c9804600648e0812723861f043de85130c2a1eea8e1c06900ce34740348065029a308a8e0c06b00ce46ee266850c90db46ec306886d0f821ef428987ba90db21b428d8517109121b64368521108146ee3dc91bb237e145c4398205102146fe40b8205111946ee3f185170fb546de0938c32a0c7418c8d951b58c121ee2831c2f921bd1ee63da90630f7146ce8ad91b181b203540358067233e1bd42cd86a3235f1354286512d82960354063919b038541168228210a23b008c00c8126a1bf035406381bc9933019c0328c3d05863262854c31d1f41418e10287c49f7b094c15c480383ca07a44014e358446088471a4f9d8faa3dc64078205109d3d8600a83d49cd7006401281fa9c6f1b3c8e04e318e3a1ddc1f783cd001201e2384c709041938be1b883e9079938b60e48e2185060832707c49b1c0f44b43c54dff808a03c40424dfd9ec20f8a6fdc48b07c537ce2fb918a9bdf1bdc80c4de9889e37561bd84309b6b1aac3764db39f6e08523c1c41b0c6e1e643c14db1831a42a26b3c05f032a3dda683c0f3015933d62a08f4099cf09ec1084ce1832604e2210c5690842344266fc0f1010d336e66d875499bb08cc3af8cdb8ed218da20bc4170c6d222e1dd80530bbd12a62da915b095117e62c48fd91bb21be43ef888b0b6a3f9c16f84cd0d22141c2778f3b0bf21a2a66cc1eb03ca1f9a66bc069042e00ac0704cd38c8a1a9c3754cd1899a3186358868a8fe318ac3f84c4d8e0e3dc2449c047011113961c984e510f319cc2ea48258d62142a409c4d50a8a0f1c28847f18722173a3f4c19d229d1ede21484608f6716fc11a86228d7b18bc05284448a5f1ac42834415806a134c278811d0375090e2a885750a5d08c600e90de845f0c741a441fd80a202d20b9c09d0136371a051c7e1011902862b985a4811b1af40468707233e023440982430d7a2024400809d012e026c04c8867014a0b5405088251109028644e886701a2033c04b802d0036347c2b28de910f20f141a188a9072e0c8c683408d84861fa435e87b70fe2219c68f888510121ecc04e8097011a006c04d802b01320b5444e81fd03d637b46728e491c5e05c40b980a3014208bc1188414904b05bc66f47f19a3e2214404809d012e006c04d802b0ade0b54312889d08be19940fe816f03d633623dbc2430fd21edc404881310160344067809d012e006c04d802b0132224c22f8569110a05bc16a91a3113a07e41a182150fe2079c4128db098830c4c44fc6a71f79224e04e809b10bf197431247b78d7a090c3f487b70c221fc44338879101200b400d802b113a0f140fc839703ce39123dbc86710f2224c06980c5005a006c3db8852903b079c2eb4815902a335c21a8cd2902b10dc21c8dd49027090c41187e98d7a466a3dbc4c1077e125c1c78ede84871af43db87e90486204c2b0881c900315b471842439a3e20540b7809d012e006c04d80991bfa337c121911d1bd91fa635e87b710021fa468f889f10fe15ac620862f1c62217a620cd1f0ad61b147188c40913f025c04d80990aae05bc6fe8cdf048a1b12445c4cd0b121aa428547e98f6e200404e809b0fd221bc2b082d5100e222a3f4c7b70d7a1fa442e8699013a025c04d80990c4a189c31886850b6e152c44f80a519be18fc0b791bb0db6221a42ec09d01360b5404b802d003631823f4c7b7100221742b685650d321af404e80970036026c01582d50c4e16dc0fc889f014a1fa4672489f90b219d4262885a90bb1a6404e809b10de21742b4887f098a189c2db867490bb1af442e80a510de027404b802d0036026c16a888b078a0e5c67e48338c5e217a40ec81d0d8920063fe855d0f6e1af440088078c5a1b12400c09d01360b542ce80d3019e02644388d1f234622042cd889f02de15d470747ff8c621b6a3fec55d0feb14543e6c4e30ce21ad23dbc7f50f9a1ff42b08699189a20040db87b68fa715946f447cd8d7a03440158d1f0ffe08543e687f510160344067809d013602640b78db51bea081416188071c0e0d0c32286248d7b1af441987d319a11ede3db87fd0a3a138c79984c5236133463f08f9f0fe931ce2b086c498c3118422f84af0785313628a86b4900b027404d862b05aa2012620c5630aae216a40cc0970036026c01581fb04d91f9604b809b04d51f8618790628e671ab439947df8ad640d220bc7991eed105620a84170e151f4e35e8833101620646208cd1189a006c1b283551ea61f4c0b787e10ace15948d787df0fca359c28a91b2989b00ac11e801b03ea3184068802b042a08f4062801b013638846398e2d0446336c6264c7381a2461a630c0d10056085411e809b19ba31cc6308225230e39aa639c0d10136461c6394cdd80363d4a66dc611010d3346668809b013a1892668cc4110160c2411e802b003607e418987e90036197c7a991b49883027404d91bf188120966688243104a37ba668ccd119b60b0c6704c41847a025c00d802b06aa31041838cf503ea339a620c23d003600ac71b481990161af400d802b06ca0d547a988190fa6337466c8e011f391f4e068802b042a026c04c8db31be637ec6ff8c4105861f4a40cc819036e0c02639c221043e31ca8dac0d10056085404d8e211c5a) (q (ReplayFast.packedGroup 6 0x1ac82b8ee49dcf09ec805405b80b6114c2d78ee68e5308843944ee780d6415c77350b18326425a7f7c4531b423fbc82bc1611a293fbe0358065190e32341f68c8a9b43016c2d7915a9ae740dc1064caf899a04aa653cca70872306a44ac2211c95016e229805b0931205e2b78ce880b7016c3dc88911eba0cf444a47e380d601a474b88171d29114e229806b00ca30b43f18d9d07f2367a638c23d068a0c423f1c06b08a636842d7805b08a601940358c2d00d2357433587e31ae5114e7f783eb00b60f9482b8c71195e114a3f1c2230fc531c61f583ef1b2642c46388d4ca16301a46b082210fc5415e7f783f107de36b42d78da69fdf016c0328c3520ae3fbc0328069184601ac033865d186e178c44686ad0c021a14286505780ca16bc7f7cc3307da30c27eec777204a3d9c813800b0265016e2ce805b0aba16927b8c6850cfe143278ac5411f8d3a861878f168b9f16e42e74e6b8502425a6ccc5dd1c3135c66b88221044a3a743358e789ae338ac73382230cd639026b4c6ad238132c62b79034995f009c00c86910d1e0f0c5c3445381b2031c260865d08a601a46ad8d990bc60a0c23b8433196232bc6c84cb180d2356c3358d71044603ac6cc82830866035c0128449089644a46618e6b047635a4120900b20ae1eb2229c44708a632c48944e6b81aa031c7354cb181aa031c6588e6b861e0702658c0d7004a08ec3124caf86ee1e0a64cc3eb1dbd126601180190251016e035806500b6126464383f91dc931c62ee8e6a89331264373c14b21bd126624c805b0dce0fe40358d9e989313342b790b0903f1a5436c47c384421ed2389c4290c411b9e24c83f90f72058435d87c68933125c3dc84990a3e144c290886510ee1f1c2b781612069126602d806500d6329224ac71307a9016e24c8497092a0fb41f786e70e0a196c37b805b0f86207c034806518dd207e26a852b00ca207c2a08caf189232a240fc0d701aa01ac0338065196214442f186b10d5a0d0464c881e98930ddc8c290a5083130f618d8fac8f87126424a83ed07de1b9c36487050dee196c02d8f0301aa035c034806700ca30ec63791af188e1ac48448341192d016e06c80d500d2019c032805b0b3631c461e8cb10506178c3e18c490122063420b46e787ce0fbc1f680650dce328268ac0230032048240dc37708311f3e0c68fee8f87035468a46e7804e00641f287c307861774301868f077e0fbc1f6849509321ee406c80d500d2019c032881b187631bc6468c5d0dce46bc2cd86b10ad21b4c7508c970586207c3e791dd043e197c6404ea181ae035475046e780ca01a463786e71e2a1ba48ee86bb11413c56034806518de07240338c3b00b6325c376819305860a0432f8c81043e1ec47ee47c387de0fb4032881b191a3d7478a46e780d20194637806718761aac37186a70dce47743e18c969ebb1aa48e04f1581b2035401180190b363d748774ea1869a0d0273ac1eb0c5a175a713c7eb190d385600a80071c292076316881c9bbb0fbc1fa8d8e90db30b41f38c2a8fd70fbc1fa8eda8fcf1c5c7fc83cc8f870b0c40f47b98fd61f9c3dc87bb0c1e37723dcce271f4e1f9c43686130c1a37743dc87c29bbb39d47138ddd10da01a400c8025225a07ec7508e2b06ca089473c4ea18442088c1b28e409ceb1fac8314e278fce47326eec7e710da1a8c0328023003247048db47eb8fce019443687eb00d60f9440d91b10d4647347138fa700d601a403383ef1bba3a5c1aa91b51e0201d416187ce9c4f009c00c8ca507ce328430791d6903701ac0328cad07de3c723f3c86d0fd6456c35191c123620bdc40d87db0c1e1f9c831806b00ca009c00c83e507260f0c65083ef1e1d2136839871704121e7a40dc06b00d20064012884d10360fbc74b860f044207ec72e481b80d2019400c802518de183c0fd8c5d0c12206a426c60f00d2006401281fb1d4238ac30a81e9109921b60e28701234a1a8c7d391c9239621b2712c609109d370e1b88dc290e7389c1128e74902f01ac034806507da0fe463447eb80d601a403291b322b61a8c8e782f70fd63dc478a881710e631b474a83f10c2a470442048738d4646bc37a86090cba3e5c18991c1102221cc34f82c4911301ac033850c902f1a8c03580670a1a1a8c7b88f150c1e1824712881711122232712c6a31ee218543048f150c1e144c407884f1113130c00c802503f6185426f8069004e00641e191bf0a2622240f483931c4946fe34f884d0b7219d27b8c6a30fc63dc4831c6150fa93dc628991c10fb53c567508f150c1246fc28991c110e53c562f08205237e144c8e088109d43182430a8f70903707a440d820511311fae8d991cf05ee052c8ad90630c2a1faa66cc21f044232023f5c06900ca0064012860f03f61fac6378e9d1c5619ac32e803b19b239e4750822501d609e48ec80768fd7006401286a30c1e07ec30480650fd63c5411091d29e2b019462e8e67044647423f5c06b0f9e1fac10491d50cba47743358f1523b63b1a8eec06b00ca32bc2f18ca4a3b7006401281fb00d603ac78a8e5d19b241cc8ecd01b054d3c563ea802700320fac2f18f1523af47041e151d581aa01ac0338de31e360b0c2f18f0922323c8a8d7c0d901aa01ac03391af0b35474e655806900ca31bc00c80250cd6183c64081fb043e31728e8c019004a) (ReplayFast.packedGroup 6 0x1b72259c2050bc90f5e1eb838a8947128c259533781f2022a99ac50b0a1a12242cd5333809a049a998c52115714cbe06e84c0a65b1a9c376532b8c620c4c7cb532989ae4a52993c4d707b20e2a992c4d70d154c8e24885730b414c8628e87cca16f050c85b531f803e00cc1df51ab898a46aa98cd31926194c7628a85190a3a23c298dc6990d2e28da98cc5170a362b2a98bcb130a3e2aea98aca4b0a26287a989cfe71e794c469888a7a868f0a841a353118a3e2972987ca330a322862986c91711ea144c48547bb80b61eea985c6950d321a5c52b5309899a4a52983c5c303c11ca61408728a60b1a3c8eb52b58dea4ad2981c1eb24554c062ae8184a5ff02940c352fd8d5e171c34552fb83d607a449b52f98aba155c59252f780ea054297ac4970b414bce0f58930a5e3159c26784ef21de4bbe1bd92ed80aa0f0257fc6950d2e2bfa975c5630aba2bca974c55d0ac62bc2973c55d0ac62bd2972c567099e4b8e02b805309e94b8658689db245a25fa96fcb0b0aaa2b9296ec1eb25954b6e2ab855d16054b668f28b1ca5af07ac0f48928a5ab085430044e18a260e4c27052d38aa6157c57752d180ae0f0a967c51515794b3669f8d530bc63522959c561256547862b091e0a57315b495c52cb83ca2602964c1e912714b1e34f8674a58b157458752c383d224ba960c4d50a5d4afe07f8c6b05714af60928b7ca57712c450f52b9896a16d295bc6ad07ba141a95ac6a10dd54ace3fa89f4a3c31fd459c4389806600841c4837b23c14ac62ef8611077d4abe02d880ea55b15842ae856315b94aae02780aea553158c57152a789aa423a952c1691e054a8e23d84870cd94a860f4910ea53f0a64336529d8d5a1a2a918d2310a1d4a6e6ba8616a53319a4137529781ba0d0294ac6a90d154a4e1879104a4a71bd4929529180b62152947c05b10a1209e02d8826a51b068c19f528b81fa021a944c0310042049a259c4b301c14a1e34686ff0da54a1626b8034a507050c2875281860a2eb293fc69d063a1b6a93eceed0cd949ee37d86eaa4f31ab428352778d5a180293ac6a30a0d49ce3538600a4e31a1433f850682ff06840bf4243898a090a937c4d90d1549b602b81faa4d703bc396516fa2de323287dc68d21f549a601081faa20b1a34882526780a609ba257c4af0b690ee61dc926583e6177a931c19901c149861599200a4bf015c137525d8806143a92dc31b06154966289851515a1495e02d8840a4ab036c0bb52538d421bba928c10b0251493e0e881faa49b0a4c336524b85fa2fc2707c0ed1c1d1e0e23987828d7b158c35e52498a461aea718c0ed1c61491e07782aa8afb11ac2be4e09832a3822098c281026142660769098a0eb03ac83a4de78332379a896c03f22591efe2a987be8f6f15a43db4cd18d2233428c1c477230545de1459176a48b11cc20f524388de424283dc19720f5488e0ec9222a417015c90551ff88ce47fa78ac1a51e2947c607a91f09ebb1f7c7ae485d8ada21728ccc2f9233117e635485f8a23306ac88c524181ee02ba70bc19f1c2d48fe07d90788f5b03943d6522f8df648ba8f9c5ed23e548f637f919e900b18bc402523b8dee334a66fc04519bd48e617c919a82f306940bc50d9809a43627cbc6f51f2d3cc61478f308e13178c3845237891a0a4c0705235839e0852919c5810b6948c62978fe6a45f0cbc6da522d83ce48ae316910ea4530a2410d5227805e00740fd52258212007401883c319620f02911c2cd043148860e78218a43f1a24176430386aa0c0a70ac0f701651c2670a8708a43b12340d586e90b35339e0e68ce6a4371aa426a85930a0d48662c98f02a42f014c09452158ad613c2909c557120948461cb839312bd483e0e48281041536060788d808247011c084815502454836368823704d9482e12992098bba07440fc5207899e151a80ec1a520394816074846d0e95480e2ab8faea4031c1433651ff86e610d420c51b78bde37ea2a1c1190a863f1a439c873044646da89ec19b01e644f262cc33f18b20ce28fec111207d47ee2e484270c41379e6f38fc6a3f300840904ce382120b3c67151f7834e0d028fac1cf043947ce33f86790d0a3edc1448216a3e3095c8f7c05101591c2e1f9843d008203a423483711c5e1dcc81287450f160e6428b849a820f0244083818d0e1547b61b8846909261c9c8f5d025079947a6025840d0109479e0de8c4d0375479634b86b68f831f0403580670a2a1f1c28785730f7138862f18e20a3c715bc27a51e183ea177a8efc6f70dd5477616091129bb7376c3dc51db8aba169a7aec06700d6143c06c80d521de3d742cd51d78dee1b4a8eac6810d120bc28e9c3610da547463bf841aa39f065409951cda1de0efa858c22304ea42c28e4c1931cd546fe22b9128a36f088471d51b580d600640128e0117651d5e00c8756a36703540118176a3630b0409b51a58d5a1442896c247014d415e2bc83678f361d0a1afc36706bd402e0e4820a9fdf309c6bf83ef1b053b6e7f78c8707ee3b6a7f7c3f107d2321202dc05b1bb715cc8ad4da181d6088c13a879f1fda1c5c00280769b330fbc77847e387f23b8a229c5e31c59016e7f7805b07e20fbc2298da120ae3bc23e1c1cd03fd016e2298fef00d6019c012805b0fc6402c1fb83f91e1a3b8c6ed8d99029a396c0b087c2a017))) (q (ReplayFast.packedGroup 6 0x12146ea545d83ae434aa2dd18f1f1d0a8e80d82a2a8b317b43455457844a01daa2ac03900f1514e00e9452a48f06940bb4fd784f23f5c923545380620f029b8c03300624dc2395c76f0e55514607c819b03853cde0d48f36a89f075c1478214a89b011c093544b966a2c5428a8b40a893003c00a81fea88f133428554458852387aa21c297043551062b39218a87f4a8c836543d8d6e19bc2e8543b8ac21f32a1cc0eb23b201eaa1bc467093950d635486eb0b2650ce2428430a85f1a24341850a919750bc4658515118d50c64f089f30a2e2342a17c5230a3a276aa16c323148d50ae95186410c4150a62178544a84f1364286542580ae4eea622c0eb01de311280ac1990132040480a4ff3833a3fca83ec05d20f9508e7db8218a84317dc732541f88ea38baa0ec4691c5d506e04d828f01c1506623783770799077e11d81df0c41505e0888f1486bb066c0ad81bc86a30d741a886d2a82b065409c540f81ee11ec22580af004210c2903c5bf0c453d7631f86229b0f159c9034d5981d601ea453c71d00f10da61b481c49043208411788a691370c54185486588ee0724811486182d241221b4c36910c21a8c42486a901b203549478d7522b621942cd855b21fa0ec443d889a90c30da435486ad1092036406a805b23ca213c6ba915b10c2166c2ad90fd0762226443dc62b0d891b9e2b784ee893304847ae436981b21aa406a915b0b36212424c86e722b615cc354806700ca008c00c887b0252059c1b0836890f735643de43698ae619fc33b83691ab221ec40f8631281e1b4a6acc5590a2a168a450c14b0379126624c86a30d621aa435688a11042229c06b80d500d601a41a183231ab2361c2f191788a231aa4035806709aa164c28848918ac213a2446c6870cfe0bb2424c88d1122016c30a8848a8230c54162488da822479444654138c7e3d12a08c05b0c162122a07c5370c4150362fe9382895f15b42574e3188d238c2923c279248d12962b984a4a5b7158496d512d81ce44b29eac56527a943f62b390fca6771a9437f933a909b01844265013850a404a808c05f20213f7602f8fdca047178c8118e20a0870fd401e80788ea31d4438e8077000e08323e7c0910f9d17e62b585f88cb31a9c32c86ec9da7040482146498c923b4aa05c58d1bdd50261469172a80f0ccc19880e0a80b15d47d0540380960222798c6231e621802a00c097013a11829ffc099013a152a9fec14527f714349fcd3a90a154fde0a282eca7eb050c78f93f38d12422a9f8c6810d06046a42dc5530abe216a9f7c6b10a194fb6343867f05d54fae26284e6a7d306ac19f531588f61302987d30f26294e9e9d38aa0a7cf39ec1108c82a76b170c9da53e58b7e177a992c6b126494f8e0ad850ea7c307d40e78fb2a7bf18c49eec31b0db54f6e92b805b0a2a21229ecc52315b94f5e32193c50cd94f562c08f0298a3177462853d38c7a188a937c6ad24dd4eee04e93baa7a315642d353cf82c60c129e6c0c501a20ae29e5c2e9216e0c129e4d38718c3135463053c7a1da15229e0c0df27814f16143828d0c454f0e143823aa65f03249974ff181b63fc28a8d39122a14f0606682b8834306840888148a77f032c06f84c10cd938ce0178e32a77b3a6c65482231d914eee1bd8034a7730dec9518430a76f10c4242850ea76b007c01992b0a76725fc1028b0ea7630acc13744a588e212929d7c38708614e7e245850ea61f4c3c28f939ea6e71b747d09372a75b46bc8ad53ab852a085a9d4c48907c540ee34e903aa74f0c5452c53a586360d229d1c5bf1e8a189c0e8938ca743016c63b87d4a73f285450c8515143d4e762f189a0a73725ac4cb849712f14e6635793870d154cc618d933092bb0de46fe494d929a0c544ae493b86460c6c49d4e35a71a3d1263bcc7718a238d4711539783ca089a9cac31b15014e4e0d5850ea723032c064833ea71f0b3c286538d8c4e190c11d538b938e14544e1538785764e1a9a8c06901ae4d429c4c9cd13e6144c4f0537d81ba0f8a63bd37d18ed4e1e15e8034a70b11fc2605383852e085a9c0d38111da148c55953818a3a1454478537f8db21b7c34d831b153936860308da0a633156c98c53318646283a98cc4970b4d4c3698c930d26622c429bec225043e318a9bbc6b109b20af434553758ae6207a98bd37726ea4c5a9bdc1431e3e143c26b83e29f671ac47d9537982860b9a98ad31514714c469888a671502144c5495311a622146428a8a60a6ef2b6458f8513167d4dd628c851515994dce34d8a5498ef39cc71a8c76a6e30afc1be536f80aa049a9b6c3231409423e0a3908ea6d72a2c2ba8a92a6d30434087868aa6cf067419f438b89ae0e2a9b2c31b06114d8e1028f8aa6c3265c1028b3aa6a3019c06a833f05cd4b7e2c581470a214b4e9a8881f25a64b7a9afc019004e019403583c508214d769ae85190a3a230a9aec9c30a4a231a9adc50d1a16141a9acc0cb01920d029abd30b0d694d3e1cb934ea6ab162491d52c383d64b0a3a9c6f90ea54d4e3bf8788a6a34d442a9855515c54d46584855f15d94d3e1c98aaca69b0e5c1c98aa4a69715cc36e5349874a13d29a3c0572269093e14e824ea68b15d4489534381de12729a0c6f70dd94cfe2cb86eaa67b1bdc6da52c983d64b22979c1e925e512ee33884baa6770bdc36053398d36) (q (ReplayFast.packedGroup 6 0x1c5c7fe86cf03c609b43478691170e2e2c1de861d17260ffc3058b892a422dfc110845296e71a3c3488be917da0dec1e2805517052da6159868d2a351d360928dca8e531a34159872902961d32394c68d05661ca43a6c30529b11ca638886cf0e46078c1368131056a0acc11e874d02c2054c39486910252006402a8b688e5319dc33e82eb289e2e645b68be717820394161872896d31b34363819d229e07042568b730b6a03948d3848517f51d363358b8c8e231c8c347868d047a0f94335865f0c2e17845b48b73181a1c445e585f718020fc4605471181ca0f9401d868f0d2208840e48e2d0e9a3ff439287110e2e1eb40f7907308660e440a583bd024a2e1a5b4c68d0d1e0f9430b865f0e460acc07683f907de2da45bc8fdf02960c145f84fdf8d1a1a3c30b9073179a17dc6014b7987f20fd41f2868f0d2208f438c87250f5a10cc1de8bfc96d317848da8b7916de052c2fb8b69044241cc7ef8e2ca967015c1e24c0781ca469a5fdcbfb0872301a940d3d30c2d46d6346830516d91c8e391825329651c8ea92825716ce1c8c07282b3236a052c11e91a708661a3c3488437087a2ed45d8837b078a01545be51b58d1a4a02391c25716ce039404786cf04da0174366868f0d1a1a4415a829d047a0f9430b866b0cbe534c5de83f507de11b45d88bb3236a0ef42fb843308be2e9c3d6848305061c8c851818b0f3d54a61b99528aa57474424e54c380a21a3c34894c2aa5310d409d91d1a3a21e22a92c29d29a5546602a8128a9870deca61425784ae52ce33c94378cbe188a5d1c04d025104ee21a943682631a3415994b320c252cc09d82b3056a1a3c9138bad007604c401180291dda11945d1814b03822fc42ce84ad16c62fba5d1c691024904c6a5986910262052c092413181ba52cc084810b17461a3c9138bad0276008c014802f055a45dc09854d98cd62fba098cb990cee19f41758be7042a2f0411081c90261533e3058216a4971a3492554b3804600a433b867b0566372ca59813d29b23bb26e5c68d2a312d8e0768dca8277007415a82b32a4a04ec91f813d299d04ee09d866b16bd04ee15982b5003a5494a93813b006200bc34786770cfa1a441568b632a5e0f0a5b1d52905660ad41568b59003a5494a93813b005e19dc33e865f16c611b4a95952f8c16085c176952d82c22d2aa95c01d2a4a549c09d8b4d0582052c082868f0d1a185c2f0952b16b60dc41e787771ece04d2a95c13b004600a433b867d0bee0bc41f09176aa530074018868f0d220f941e18b5907e62d82a93c68d05fa2d52a92cffb2a39548e82c849caa43465c8ca826caa3f0c14845551d8d1a0c145aa551b8d22052c0929519860a2e0aa8bc27f0c713f767f68fdd2a2b004c1e645b18b6241b2a89c1a50a7205ea469c31b11a5544607b84572709543e2cd93c701c1543608b8176aa1728ec18a8a82aa134b5c4ab55078c562702a82c0fb2a07012c043550181f6022aa7fc44d0a6e517a94ec01f00660f0a826c5610ac62b82435c16f24b5216e266929c90b315ac826455590b621ac2aa8858a9fb0ec467453c781a6033c04e8099278d53ee1978dd8a9f34094a0c54f7813a026c31354f58bc20f52a79c4d50a990afe0198031057d53c601884db1c3e491c2a254ef8aba29eaa76c6c3293553ae2ae8b26a9d315742ab8a84a9cf026c04e82d4a4cb0eec93254e584da03d405754e38b264482a70d19723e6188aa6fd05f0f59459e07c9166a9bb15cc79054db88461882a6cc50b09121432a66c6790d8e0f6ca664e378056026c00d80971c6e0232a6bc62b287944661aa9118a9ab03b40758bdea9a72edc3358baaa9a3140420854cda7ae038289dc05722760f0a96ed2dd0d1e1a44a66892ea5bb1a3c34892dca99f19dc33d850ca99b07a44ee5085a10a5062a4fc62d293d532e0d5914ea9930fdc1fc8bfaa98f09d410654c59ff21daa7a1cf432831530e22783c4a983115470e54bf87fe2fa2a5ec0ed208552c601694b0a977165c6f754b98d1a1a44347938903d6496658b9259166d52d628c94b4a96f2b1c92c8ab4a96b147c58650b98cee19ec0cf90b88953161c25454b38cee19ec0a0819f0a15222633b867b111152c6366868f0d22006c04e845f07893b4e3238ed2a95f0ef45ac4fd781de3f5aa56c6af05e152ae2e28622a95315bc88244b38d3e12caa53c5c50c9a188aa52c10b1e29528e70f94a1a03a1512a4fc1eb28790b7634586011f6e0b72a4ecc5b07e2396a860c01f21810b7614a82dd042951fea3f9034a93707a4a1e549987ea3b12a4bc56f076a13baa04c48d2811525635485990ddd524e24684851b9d524626a93aea91f01740758273217938660e78e188547515c11282a2a91b1334a45c6b102861432a44c6910ace1b4aa43d2b51c063e5aa42c6d104d53af626690351d7a13baa41c4cd1e3d52063ef856b28ff0154277547d86460c22a3dc14302cd4f4e2e293d29ef7091c0738f7aa8f3042c0878546864312d419054778c7a373a54fca9f06462832384c4770e1151d6072807aa8231a7c1029410897715d425d86d8a8e704042da547183d207944d754578076515aa37c03b00f151b61118750a8d7086c10b82d91f6d51a60178120a8cf00b41e05465a6d2048211cc6510472188a75ec10900aa3af2a31c055024151868c7823aa8bf) (ReplayFast.packedGroup 6 0x88caaf4e6ba00232e40c58e6b2b0703acaaf558181d655fe0838c12a003066c0839000aaef0e1c66050138bee085a800ccb3182655cc0ce8cc1033e33340cc8cb501b655fc10b82152aee17841608ccf20021d043cc9012aaff06746608199196a075cabec307197555ee23b8cceaaf3066c659557781b6434a9c9c1a7272555d63c98776aae7066c8b05571aaba32f2ab7c00f19760f542f09196aadb513c0498cbaaad70b0410a555581da41f2aa5c0ff1979420e2f09082a2d30a248ca821b2aaa32da816c0ff21a13e0e23383730835344e234878b204a38ba083d54b198a344c667956b1a26333c665810708d21974664410781f233b46618f831972344c667945d1c5e041c3bc8cb31fb640b40ac82c122d255b465b554b880e552aab6c1c90416087cab5c65f1979552e07c954aaad30a648db848b005a038231dcccf08da03bc2f0827101be0f7431d8cb300be064c8228cb9051e32ec8c695678f3218da822c19300be0b0c0059027201e40dc00882108017002c00690449ef303bc1388295052232e465d95412a8632dc7738f790f4118ee1ef863a847f09a411f82251255559665982e119810a9e139823f054d558e5b2846908d633146d18ccca1eb052465942a384e608fc87a82a29a7306540c88cb3196a34e4a0ed41d182555862018cc8aabf19ac65e555d8cd63322aadc4070bee446c1f1555982ee32d2aabc09304fa409aaaac221197e0b5c65c514786fa451aaa7c193197e0b5c65955498cbe333aa2ec27104e609d413c8cbb197251746675517843e072413a80ef091a121c6668cc7012a11a40318cdd28321de48128fdb204e082c0ca8191058232cc69c8cb4a83b337465e80ef044a00ec03d87171ff2507465c953d2a2d507666e8cbd01de089401d807b0e3e1d9c38b8ff9283a1784a679517999e121ca0c8cc6a99f32f411280ef04f2465c153823f197550768438cc7090e1d7c6674f5381f2455c6098cdd044a00ecaa64deb86a632fa083cf83197209d407c806319da332c6618371197e059485d8f53011632dc01b840f0392087c664846901de507408387791fb637ac1054f839a26333c14b85f1042e007ca8b4d138c62344c6598f83197a5524aa74f83aa9234246618477199638bc3bc8fdb01f23e0c0458ffb196e007caaa8289299d555665c82830bc607241088cbf05860d946609553833a37c2aa7c0f91ff603e48f48cc308ee01940248cb72a9e32e40458ccb07ca103c7178cc90ee6409407790290f16127425087230b3e33340cf84852836447c65d554f843e430c2f187791fb638b2689c0f902b2553c6898cc8aa9f05640cd954f197a37c4aa8c365197d553e667847701f205648f48cc306e233741e690250f16066c07784a10b3a06f2aa6c0ed00f5552e045954982ca32faaa3c7950a51545e7a98cbe9fcb03bc2504cdd87da332a3d0c23f1fc91da6aa08cb9039e03bc3d090250f3211dc031875f0bc2465c8c58cbb052a46346608193196608643b1c2d7197d1d7e1f7847707a50c7e1398093223e08fc3af90290ed21d8c3979517063e0aa22a1d235196d14ee13f8cdc817718746678ccd08f20a1c15c8253017632dc65c81c9050618dc3d090371c5a084411082c1182632fc0b282fa8177465c3358cc90bee02ea1c3c2d1197d02ee14391970c7a333c23685e1057209541c38b65198a19a4369853b0a8603742188433089a330c1b883e7079e1de481287990f1618dc05d849c8a87465c3408cc500c618f43048ccf08da178403495470a86330465a82850122063c31b8769197e1cdc18280ed02ca304aaa3d0a31e32524c6f747c381261f0aaa2d1131969550e10f8223196e304caa08f4d19915506a9e8c13217632faa9fc5e308ee409481b83cf002a3882a9ec0ef0506088ca9dc3ef0e1154e613a806103fe40bc0e381cd047a3e3c65d5537996654d62808cccaa6747f465f50979966458484b5531aa6233040c78193196a505c659553183162d943748351067d54be8118cbeaa4b089465b551b997e4e060ae935998264c761f88ccaa047440c0ad8111196a06440c78ccd19820d5418193590b1206fa3d1c477039a408c11183cb197918ee142846d07c614042f08ccd19961b5c0cb863b0afa1e4c3d150c38bc60dc423b83d48dc31b8417785b49e230ffc8db4cab8dee038432490c31bdd32866558ca107de3c42655c3e707d632aa986d30d27024c74292851f120d536646688fd8c5e23f2a18c62d0c56275a9d3ca831f7e2a328dac62b1189469e28e85231619433654c8a8f0a2a29f2839c31b130d2a7e18d8a9894af2a7c18a8a569fbf294c18a8a9a9c0f0c6c1918a0a9b970c6c54f4da389f213fc7db48db91b6234a606c5fd2885236e18a88e891a7234c46d4bfba6624e9a504c32314112fb626a850a972711ac5b148cb919650c25c5c5050d152de69c3908a96e7051c4124b698dee5252394d15f1b251c8e3918da308723322391c43d086a331a12bc0ed1c0e04ea098c2b304ae04c4a8e952d04ae2d54098c68d056604c40b2830482632e0c098869102be5132388c68f2199114e01083e284af095c159845316da2d94346906088a71ca407687110e4600ec5b480790e321c9411e91a7092610cc21b8b7305661a348308b690e2208f439480ed234e10dc2198723007601e438c87250926))))) (q (q (q (ReplayFast.packedGroup 6 0x4d43a08f6722c23f6c1fc871d17163e1465c4e21822a38847b3871d020e304c7c78cb90f0a32f42018cc922c22e2eac090432842330a3c2c02f1cd62e2c14487849f1f041c6098e211ece1c743a08fdb07ca37ac7c28f8f197a02f45c54f8f822a100c1ff9161200233227b0cf6100f53e1611187311ec3001c1054e21820e304c09ac115196604148b0813497170454659805f1bd604140188b8b05120a2c1438cb9198232ec0c98093215a409cac58cc908060f8c2f08ce10e7f1cfc6734b8b804600a473580ff01c11e1680f8ccf0bfa085a251cdeb020a00bc80782c104310b9614b85fd043a0b046d84115822232d41728115199e0a64149957d19811076ac5955c822b044465a82e5022a32f41458cc1050e55f208ac41d197232fc0898115005e0b5c8698218883b0b94065801d083a088caa18c1320f2331220ed5810946333423c841d2afd1b9620383e2883b10740308111196a02446f59027204a3ddc7ed86e5198a178c7b08e208dcb10740888cb5012237ac17280df022a044c0188b650afe17fe1f285f28aff428483e85e1007a5622251cf8f2b0255fc20e8061022232d40488deb204e1404662931d2a7d107617280df0196044465a8deb004600a405c8191031e333466082ef020e45dc14a8ccf182632f465c82230a02331498e870885cb044465a86e5198a0b940c8953485cb00a40118e6b083a03848ab857f199e40b465e846d05ca038c2518cc10bfe32e40888cb5012254e43728cc5083a044465a8091022637ac01885e107c63e141f28e650806101c6658ccd198633241e78c128dcb15fc66782e50052008c735841d01c217fc65c8deb01c6041c8ab8cdd0e12304a2bfce6b094633042bf8145068515fe01480231cd6107407080e3094633042ff8cb900c2044465a8091022a044c6f58b650daa1b94374868b199a064430c8cc708e214b485e87930afd0b960148023083a128c66085ff19720454089803116ca0b9466285f3080e304c111917719790b962518cc10bfe32e41729023199d0b960888113022a107401480231cd603845b285ff19722e2c07184a31982018465a80911bd60b9434591450dd233340c887370f0a424430c8cc6a28b39ac1a182d3197d0b9637282e50685408eaa18cbf228a32f220ec41d2b1633240839583182510762518cc1083a32fc1699022883b11942ff8cb900c2044465a80911bd63ddc39b87990f0a55d4667841d090655da20ec111196a02446f584650bfe32e403087370f0a55d46638ccf08ca02446f580610e6e1e147bb87991e8a10742968ccd091255de66285e30c6d10762328031003a107c20e837706e610cc6628cc307fe0f02abac465091612342438cc5199a331c848c52d2121128e2519575022232d4089811516ca140c345861b2af955d6251907b022232d40488deb031e17fc65c8061022604545c587370f0a2d946669575198e14b41838cbb0c361a2c20f83770a0a3312abaccb50c3a55f25c5cb652aea333423a8471198a331c30c8b8aaaeb2d942808cc52aea11bc66355758c32140c34554598dc61a2a83dc023005239ac071958b01c2120466444a3822232d42ff8cb9004600a47358ccf0946038cac580e1199211f423f847b198a3334663852d230a55d483d44a3999e044465a818f0bfe32e403080911bd651647c790bd204e1e4c812813d09463314861918319860f94a0193588947044465a818f0062008c0148e6b0a02333466586d720f615f4295852d1992331c6b584a31e815166356811502262d942e2868a9f1f044c088847908ee33347c28cc48bff1d8c7c745fb8bf617fc34550d396ca1ab4a2c4f8f805e08526f5cdeb04e200bc10a8deb1f1e333c14295769f1f37ac138802f21a537ae65c8275197a39ac01482711bd60a04660802301c209ec65d8283199e00bc5b28f8f0c360ac49bb83389bd732e413a8cbd050233041388e6b2b3637ac19f559b8506194c66755998dca186c34555978dd619fc3105595832e408c1698cc0aa670f942cf846b0f1a3f925c9c1950322065c6598cb519822e4c0a59532972700f42cf8b92879f01742cf846b2b161e7c3c39095079e10cc7a0852b018555e60ed81d70c4547462368491198e1c8c1e7837323a1407e236847708e633246628cc7013a407a8b4c46d050a409a841c0611976024c38b879f197e0f2e6608193079632ca398c2231ab10f3eac58491198e1c8c233849a85c30b8465c866b2a8632f2170c03d06e211dc1f485e1079e1dec390902500c619ac65e80eb044a01e465b9161200e0b5c660944f2046555c65d427f87de11dc13f8197032a330465982e10bc21cc2170c3ef08ee0b84398d58b1996167cabc42e18bc632e4170922884ff0fbcac5847700c609fc04990bd0f3e1cdc7b387170ef6420c39885e3197246549148cb7058200ec03d916919665454a0a4731812609fc23b80632b161cc2841c0632b161cdc3bd9082ab2709fc1195591a32e32e2ac7c5f7197156367ed8ce6aae70fe46655001a086330a735ce6b19924004235819f199940067358cc92b16400465c818b020e066c0cc819d182632cc65a914d1982024414082c32ae64042ac5c0ed2afd56267328cc2ab0f0f9c67b55798ee20f4a907c2c3241d39aeabf8e6b033a3302735d5792ae639aaac2c65d199d39ae8008cb91cd6) (ReplayFast.packedGroup 6 0x100c1e38d6b04fb0e14310413987e20fdc6628f3b198504d61f887092b2104668bd8cb4822b0a5c2f88cd6820b0de478840bd80ba3c9c8fa8cbb196e024c13e803b1fa902e63188295017a32ec05c8cc5020717dcabc8216817b11cc8cb8ff90bc217dc05e8cc481730a541bb8ff9207a11cc05c911f196e53d48c540b988e60ddc7fc8cbd29ea0e1c91440b7800600ac00d802d013a331c2378cc50bde100c6fe400f859a32fa005cda3042d000e5b28003198a1d4465a81170232002c23b847508de11a46678ccd198e33242a086190d161b8c79c400b804600a4735800b199a02e40818ccf091a03848ab81050172040c6678d730016333400780b71972000c66281151966017c6f580230052041ca048cdd182632f480481350ef21dec7ed87211f0a04bc03f41358006331466e8103199e002c6668105020e304c08a8cb31bd6017c05c800f1ae640242468751196a00c4a0c83cd198e0dc42a0843119861134a9841058206333c05b8cb9001633340118029020e502460982231979040e05c800b199a008c3a88cb5020632f486e8cc9016e32e46f58003198a178c66e91832ace1de2081c003198a02dc65c800b199a02e40118029020e3844609953d199102e605b8cb90006331408a8cb31bd604d405c82e3199e178c8228cc105160a4465e8cbb2a863de47738cc90eaa1dec8c290c3198e3cd466140b981be02dc65c800b199a000c66281151966041405c958b2b02332465e8103051a0a1c09c8ccf19761d042f1958c85c702dc65c8115196637ac08282990526330465d819305861dd209ac0b71972002c6668751196a04546598deb020a15046638095026a0b8c66782991982064c84942e38ea232d40058ccd0a82331c29580b71972000c66285e3231104d606f800b199a045465981050172562cac08cc9197a040c09c873b0efe04d205bc0b70ea232d408c811721a504d63a88cb50006331429585412486331a05bc0b7051232f4ac0811519660a546608193051e32ec04984a2816f1d4465a8119006200740118029005e2d9410a82170bda4e62007c023005239ac071958b01c211fc664400b805e002c65c80b7052a55ac0058cb9016e0a5408a8cb3032a000c6628751196a046408b8deb020a00bc5b294150e861dec09a900f012602540078cbb198e0f542f0821d0c3e0b8c3454135805e04d205bc00b197200bc05b841d2b0232f41448135826a178410b441d998210740018cc5020a045465980b7282a1d0c3bd873d001632e40ca8751196a045c02f8deb005e403caab800f19760f5414785e12116087220ec003198a041408a8cb3016e50543a1877b0e7a002c65c819500be37ac20e900f2aae55ba20ec751196a04645b29581197a0a24a3585e1026902de0058cb90582045400185730ea232d408c802f234a0862005c785197a000c6628cf5199e178c39f8115196606546f58e6b083a02dc0059045058217fa39fc11519660414143828b19763304161873f282910763c28cbd083a000c6628cf5199e178c3c28cbd022a32cc0ca8deb020a39ac8228fed198232fc0a583531be133d63c28cbd022a32cc0ca8deb020a39ac146907b1ae63fb4807814b058633041ac8df08f0b55fcac08115196606540018cc51bd6088c3c285e3199e33d46b9c093012a32ec30e8cc699eb04546598deb032a04148b08fec8f0b3a2ca2483d48ea304540b493f10006509a2ffccc11ae632fa09ac003198a04546598105004600a473580e32b160384664847f08f633347048cc6817b0ddc1ea4003820e304c00185e1026a0b0408a8cb31bd600c4011802916ca1d4465c82c3198232fc05e80b9032a06340978ccd196a12241aa81170232444c8bb8cbb197a0734111820d1ffa1c5c2ff807e817b045465981350ea232e465f82c31982041c60980bd000617841608deb1cd61e1467a8cbd1ae70d4c19c4cf59bd6560405e80030bc2041c60982230f8632ec08a8cb3026a0b0c66082c12a7233d404883452a8933d6ac09539055600346b987648f0b0a2c1488cbd1976560411187c28ea317dc00140bd817a55fa372d14f27a502f608a86e522c202f2372c0030bee17bc65c8ccf044611b4ab840bd817a030400185e1022a32cc6f5810502663d9c3a8958e842333048a78cba820704546598023005239ac0814003806208441f180032ac1040e70181031982426c1618cb8800700c410883e307ca045465984912b161e1466686e51826458400180c1031a32d41ff8cc320861c843c6849d086633d439148a7807a562c12b849d198e10cc67a4003806204543728c1322c2562c65981050266000c7b3846d0e3a333c8218f1119851b9601882110dc91e16ac5811519660654235957f000700c410883e307ca04546598deb020a1e140998fed1ece000c4534785822a4582108c115196637ac08284650912120c23e8ccd198e33240ca80952b163fb40839161182504d608a8cb31bd6041409a84650912120c23e8ccd198e33240ca80952b16403a09ac01d1c42084466481352516304a09ac785197a56040188e2107c6178408a8deb22c204d47b3946d2b1d1e161088cc9006238841f180231cd6040c85193d2842300c471083e30bc204546f5958b1996041c6098f8f026a45841fc8cbd0e823d9c3c28fdb0e3a32e403c800704213e3e66581151bd6)) (q (ReplayFast.packedGroup 6 0x3304138800f04be089465b8135197d097eac081071826040eaa7907c817702e414793d2817301a40079581020e304c02e8e6b0206332480b8cc7012a02ec66280b908de0ddc112865d196e32fc667918b200e48d416b82790bc233046598193092902e60818cc900d239ac20980b9199a11fca0d885e8173041c609931d08de02540818cc9001e56040838c130cba333c13c80b90e1e41f42f0803b231632da05cc1071826000c7358785032e06546608cb30172052438b814b00fd095e12b8cbe8207003c0838c130176331423481030bc217c46678279039607e41128cb70ed218da0fcd581020e304c6f58037001200f401d87af198632dc3bc85dd039e1d9c83b81f88397041c60987171ff21d7a081c0bb198a003c14e8107182639ac8c58cb7007608946f5871f0ece533c10b8b8b19ad02ee08185f71cd6122c66b400f997a003c05d8cb9051217dc3ba40bbaabe332465e800f00d639ac12f80bb08da119c6678cc7051a027407040bb997a552465e8b93017632ec13d955f1992562c0838c1300ba072c05d8cbb039a32fc65e8b9301820f2c14583530cbe0ae4667823d0a75097e05d8cbb04f6041c6098cbf2abe3324ac58cbd001e2e4c02e84650912122c6668ccf0396095eaca81951965072e04984168177041c60981cb197e088465b8cbd06ca02ea0e5d55f1992562c65e800f00d62e4c7358cbf04ae428c0e584650912120c2458cb7199a331c66781c9012a38b41418fdb04fe07fa12bccbf2abe3324ac58cbd001e01ac5c98107182601747358cbb012609ec77390371fb6097c12b80e108ca12247bb8ccd04ff56546b38cb284af027412b87ec84bf32ec049958b020e304c02e828d0516333c66083cb22d1095e2f585ef0c51072eaaf8cc9197a003c0358107182639ac851920b0906330c6638115807a0fd412b400f8cd6003c6628b93020e304c7358cc92b160fbc23481cb198e421c812878b022a32ec04d909b1972197c24e8ccf22be0a0c78a920b044232da08accc51726041c6098cc90396331c84387791fb609fc08a8cb904f6339c12f90990beb0b04a978cb2822b08b40e5800f1cd6045213fc22d0396331c6628cc9001e39ac13f8cb9022b47cc08a862884ff2e4c0838c13210e1dcc81481cd04f6426432f8cbf199e0f2cac9828b1fe9097e23481071826562c02e8cbf06a633041e582c32aae40dc67341cb801e39ac04e909b1972332466281071826197c66782831e2a088465b81cb05661d5c7c841cb820e304c32f8ccf19920a0c78a8221196e19a45b280bb03961b4c12f920703ed072e0838c1305063c541108cb7017632ec13f8ccd197e11a41f7958b172653fc66183711b861e8c8b040bb850e3ef2007ccc51726041c6098b6508ca072c3688e211e22197c3358ccf19923d8465c91f32a423a2c2fa8f79198e1214666827f197602ec007868a9ef3041c60983ef2b1639ac84390250f1612842ce81c09ec308f4232810718260a0c78a8221196e094c65d81cd0a753c560838c132b1654ea788c2b31c413a2ea278fcd04d93886aa893c083972d940e58e212781072e11e8b9308ca2d9432f8ccf0cd21b4c12a825f197632dc0e5853a9c430d7c65f4deb87de55325c9d55d2aa2197c6678deb1972178c66285e117260f1c663847300d6041c6098e6b2b16388414390a3057212241298ccd196e088401d8ccb19130fe42cf8c892a99388632f8ccf1bd632e42f18cc50bc22e4c1e386249c1311cc1fa952897270f946f58cb92aa2197c66782831cd601ac20183ff1992330c5c990a31c1232ec6668093079d3826735806b2146041c609803d1992562c6f58cb908da382404e80e10a020a2c8b0908300f13826664846d2b16041c6098e6b198e1c8c8e883730b3a106c3c081c32066052c8214b938912120c6668cc7012a0f3e1ff8cc319960f940838c1317260f3a701d08500f51d2611081c9007655340f787490e3d37f603580e1005a0f8a6f5d55d0bc2465c65d8e6b0cbe333c1448cd71bd633140838c1323e609fc66684850c4d37ae14487749ae7052c0a44d399f6e085a67ac0872236114a3bdc46907ce44ba2ffccc5197217fc65b8cf5199e54f4abf45ff84ea018cac584652a82333c243848d198e333404a837719ba3fdc0018e6b032a32cc0838c1328321de43bd8fdb0e4201fc7b0814b0bfd33d614e951728392e2e14e8ccf090e331c2468ccd19ba0ddc04a80632b1611940e781d7196e32ec1398ff71a721e160ca81972ac91dd63ba848b02051dd607f8e6b19ad04de7358489026e0a2407f8cd6826f12245b28cbd0a02368c659916117161c5c39c8219042e0b0414a81370326330205ec003017a1e9465940bd8e2e1dd46608739032646c407180cb017a0874ab191568eeb032c8c58cb701c639ac1688f27054632ea3a8c03b01c601ec3a0c2252a951cfe001814b22c240fc65f461f844609d4ac080031cd640cc81b807f1f0a052c8b085ff858205222f6d5810941128e661803d07f2088c12b8cc70e421e3438b873907f2088c0018483078e39946619533199a14046599161094604cc78a914c894703040c688a7196910766598193212d04d623b8ccb04f256041f881351976024c1ea8cb92a861c221eacccb07e2401c9108cc105ae32cc8b081931fb904d613c9581026a465caa18cb885c7) (q (ReplayFast.packedGroup 6 0x453c65d80b70bc23b9c7fe871719961cfc3d540b7800e332405d8cc5020e304c00780b91972088cac080b7199645841fc807f1cca128a05bc007199202dc05d8cc5017232e40078107182614046658ccd07f2167c30f878b0bd9072e0b880bb047e33120b8c007199202dc05d8cc500d6003c05c8cb904ea041c60982232b02000c73581cb197605c4661803d07ea04e483e8717012a00347fe8cc70416120c160914f19820b0c65f9103196505c60e58cbb0136001c66480b701763314035800f017232e413a81071826560402e8e6b06f205c48138095198e120c8a780e119820a4c31d80bb198a025466384831cc905c60e58cbb0136001c66480bb198a01ac0078e6b02e207fc1f1914f01c23304149863a83ff041c609805d001e560405c8cb904ea02ec6628483198e088c2448ccd22fe1d841558345039632ec735820f198207fc36a8f1883ff003c05c8cb904ea56040838c1300ba02dc05d8cc50906331c04a87370f36001c664848903fe3332107c00f017232e413a9581020e304c02e80b7017633142418cc7012a1cdc3cd8489199a001c664848b199e1b5c0ffc57d1995072e0038cc9016e02ec662800f017232e413a81071826088cac0805d1cd6024c3e1918d204e17843cc90330272330c1bc81711bf60f8c66780df1fae18e41a2831b1b3633020b8c1071826003c05c8cb907ca187a09cc03d07ea5532003c65d0176331423e806b020e304c00780b91972088cac08e6b000e097c8a78cbb0272178479d8cc3007a05c43c09033206e01dc09a90a682e3072c05d8cc508fa04e42f083e306de05c46638ccf1cd6001c05b8003248a106c2958433226216bc66681911f8e32d209ccccf0176331423e8e6b00d6001c12f914f197602e465c80b7001e09d40838c130446336c773400782e2331c04a80bb198a11f405b806b001e02e465c8275020e304c11195811cd604e43e18007042104e600780b9197209d4ac08171198e02540838c13016e02ec662847d044615fc2f081391995001e05b800f017232e413a81071826088cac0805d000639ac0ff820f000e0b041618fd51ae632ca12fccc1047f064c0cb9536839702ec13f4171817633140e580bb198a17841ee80b91cd602ec662806b202e003c14e8ccf02e20a6c6608381013a11f405b8cb904ea56040018b651eda411465984fd0a02463c3798035006e05c466080bb198a02dc0079581017232e413a90451966140466686d7032e13f41c0847d020e304c111805d16ca17cc0fc87f31fa907e60018e6b029605241678cbe82e302ec662847d00d639ac8a7840327a60f1a05bc0bb198a05c466480b703f2333c2398cc70397100c1e341718396333400780b9197209d4ac081071826088c0b8841d198202ec662806b08da119c6678cc7013a0bba0fcce6b017633140358465001e02e465c82752b02041c609822302e210743728cc0816f072c666800f017232e413a9581020e304c1118171083a330405d8cc500d602dc17741cb801e02e465c82752b02041c609822302e2107466080bb198a01ac735846b08f211c46648ccf198e0a6480b4171817633142808ccd08d611e4ac28cc8826b0b040018e6b029604bc87a41038bc6561205dc10718264c7405d8cc9001e02e465c8275020e304c11195810e12561205dc3c9001e02e465c8275020e304c11195811cd654f42ff83ef08d2333c05d8cbb01360a4c0708067196604d43d88102826b064c0e58cc0817702e465c81071826003c111846907de54f466783c90bfe02ec6608299026a072c6598e510132027465a8cc706ee187c3c08171083d072e14c8e6b031a32d404c91b301c104d605c8cb9012611a40838c1307de003c13a82232b02040e02e9008817702e465c81cd012611a40838c1307de003c13a82232b0201748048469020e304c1f7800f017232e413a82230176082c3aa8ffd0e2e1cc4004839c8177064c2fa40b9801e56040838c13017209c414b828f199e32ec05d8cc908da040c66283ef047e32dc3b481350bc218da09ac1071826003cac080b904e20a5c667828f197602ec6648103198a0fbc11f8cb708da024c1ea8cbe8207040c05d8cc901720a5c66780df001e56040838c13284217dc66183c71c12331a081c0b9052e333c00780bb19920a3c65d8093052a330413880d12b02041c60983e5047e32dc09a8103051a3312081c3e508da56040838c13039617849108103039e01a40838c13000600dc01e803519860e8c0fd41cb839607e209ac00f017209c41478cbb01763324049828d198a097c09a428d820e304c2fb83cf026e333209ac10701760f2420840bb81720a3c65d8297199e003cac08107182602ec1f2823f196e0a3465f8403081233146658cc305c204d2146c271052e333c1478cbb052a33041f29581020e304c001828d054e1c5c03f8cbf0f4a4582153c0932b02041c609805d0f3a1e7c1938638851b0a5c667847704ff100c662423f8076089403d871f0ece0a9a05dc0b9051e0a5c05d8cc50bee35ac1e383850c5102ee05c828f19760a5c66780bb08ee0a54660800f2b02041c609805d047e0c7c65b425f820e304c1128cb7047f073c8a440bb820e304c66183eb017602e41478cbb001e0a7412f9221047e32da12fc1071826330c1f5803d017602e414b8ccf08ee0a3c65d8093052a) (ReplayFast.packedGroup 6 0x15fe0658c6a8afb464c2a1838f12cd150e9089192816703cc05945058c7e48ba27ecc390ddd128e18a832314d1125623d843088cb100c898441f833a452c0e0441d821e4a1220bc6fd1f710f56187948887a7528487543d1809a49021e7c0f30797013405743a38e061b4a1cec63f070f1aa49a0431f95da18bc4f542ef8c4e09b42438de885c300cc11d829323f50b660f485d2854f10a489f42a38b9602f2147c1ab113d0a362b790fa84ff1c0c796425f8e06440212bc23501c102c632180b084230edc8f1420d8d92118a105c20f04161a5c591889f041e262410786971646095c1088699041e28f41058337066a21fc424820d0d2618b431589e515ce1bdca5d8eed1f3232aa12bc20f0d2e2c8ca4d82118c062c82107c20b041a3f62105c6970d2a19bc5938b3104222cb44c881e90ba6082c3058ac484170e4c107820a847f135c1ef850c842b014c024816684231a5434b86031661083e2668b0a841b18fc34a86970c7a2cc2105c38d072604ac58541ff806247e20fcc09d090a45c20e5cd851a4605c60a68c26827323e447d8515120104de9c18622826b0acc1b6411999420fd46524107a81606d40704103899a525a060d3c905f902fe3189206817b10a431340ad815a03dc7c640bb8ac2157458840b986d24eb205bc46b032e1e7a04ac29922e900460858fc6801f234c19188da801b01449dd4007a61a3612002c4231b9d000e001800701fe517465e4003801e001c07181071826000c008800522ae11ac236800d199a333c65c841d197e44646604005812a32f40838c13044632e404a8cbd0006041c60980052a4902560018007019639ac80f95488023001c07f80030582004465c80c1001e32cc00380e3020e304c65e822322c23f8a008c00722ae00360068cc5020e304c235846d199a333c2fe8136801b001c2349156800b073c00380cb042e37cc2f8957b1989000e008800d1972000c1c38007020e304c7e78741196d000e0068cb90022000c0a58cbf05a2449a001c005001e32cc0c68cb50022000c8bd40058022003465c8095001e32cc00380e3020e304c02e8fd5000a00ec8088cb7058202f204ac003012900360088cbf06aa003204ac091023100360838c131cd602ec65b81c9000e038c0658011012a02fc38b8ffd04160b0400680b9197a0a8c65d820d001e32cc05b9113109a063465a400d817632dc0e48095017e1c5c7fe820b197e004400380e3020e304c02e81350f3e0d5400640bf817632dc0838c1300760254007800701c6458403b40bb801e041c6099161017500360498091001a32ec65a91dd041502ee04a800701c602e465e80bb068a1c6c04a80be817702e465e80950022003c65980070196041c6098e6b016e02ec0ca8ccd22ae02fc390878d02063314a9e8ccf0dd20cfa081c007001e32cc8ab8195199a063465a8095018e03140838c1300062d9427c81030272229c661413980ae0de401a84ff1ebd040e0039157020e55cc60940bf800e455c0718107182655cc03f40bb817232f40078cb3020e368460940b7801e32cc00380e3020e304c0498091017e32ec65a91dd1fc5025600381071826088caa54011800e552c05b8107182600441128223027232dc0e78cb88023001c0718107182601740078cb31982064c04a9027206e1cf405d8cb9058605c40088ce0817b073c00380cb042902ee05b800f196633040c981071826017400380e3012a1e7c38b81031986032c91a80bd196d025605b8cc1001e32cc00380cb018e000c0498095001a32ec66380bb196e0744a128cc30272040c38b8ffd02e248d465c41718586082a09cc0070196041c6098223042a32e2081c007020e304c09c9156817702dc0078cb31982041c6098225017632e416187d0817755b405bccc1016e02ec65c40bd800e033405e40bb8176024465a80031cd605da05dc00f1966064c00380e30196041c609805d0f3e409c38b9025020602e405d8cbd198604e41128cb71be6462c66285e10ef5040e8ab80068177003c6598193020e304c02e800701c61e7c38b80cd018e03140018b65017232f465f82cd05b202ec65b80bd9ea6508466240bb839e451a05cc0ff000d02de003800f1966330407180031cd64224aac400f800e03fc66581071826001c00783f922ad003e05b8cc50a0233346658107182632f40078cb9000e038c30f878b01723324235859f094102e60808006816f32f40078cb904ea041c6098223016e1c5c7fc8ffd017202ec081820d002a0f4205dc0b70e2e3fe405c8cbd001e32e413a81071826088c7fe8003199211a41e6801504160b048818cbe8173041c9ac40b7820e304c65e800f1972088c00380e3000639ac05b81490296546c03f40b7820e304c65e800f1972088c00380e3018e03140018b6505821ac405b8ccd09f6332c1f8875100f601fc65b803d03f23d7c8a38cc2816f09d40838c130446001c23a915719ba37ac7c28009073a1d52007c0031cd6003c3b18148801f001c0658b650286003c66284fd0a0a36ca007c143029632f400380e30196041c609800f0e2e515c2a1400f8286052c65e800701c6032c0838c131ff232fc9c09235196e0894a2b80bd0bc20f4c23b85f1199d001e05d8cc502e2001c24482571999001e0038cc90176331403581071826003c05c8cb90446560473581cb1982)))) (q (q (ReplayFast.packedGroup 6 0x1ebc2b985910b2a3f347e793c926d21a2c01a835b1e2a076428681550c063bb463b8fd51faf4c2c35b4fd592b6252c85489a48f5f13543d78f029f9f1b4421d8177061e1ac426a86831ef60da435684ef07524ffc7b08f0d037d3d862ec85dd046e0784a2192068183135436884ef075217641dd86cb1ef60f4c79694fd10264ffc18786cf1d7a14247e680c09ea71a0c2864f2da9fa13543518ce9206a3ee41dd83a907a642ac30285092752143221dc1770c1e10ea670c2cb067510ee21d81771e5a1844368830f0d9e16fc30185930b024c5c988831b0ae613547a98ce10d624ddc28685fd07024ea2670c31b19c13d4e98681431f424c3a796c4d50da23c0c2a2853f0a1e142c1c084830c223db2678c4790a7510ee35d843a95ab18642a2443b82ee3d4c301830f0d9610ec5408b1b1ef24f9458f82590d364f7c903443b9ea63cb40bb86030d861b4436786cb1ef24f948718259240e18c432e84e9087611041c78cf1030e2b5456c830722f13d4e365838d1ef21aec448830f15024e9458f4f2d8c2205da61ec4d50b26486435486ef252a2a7e0d1950c84af16cc9ea417782ee095c28185810b261b2c187862b1ec215cc7968c3d153e2d1261ecc3d151e43347da4c3d987a478458c4f2da33e1f0c0ad8cdc9c0f381c7ef47c38e3606fa12bc25702ee164426a86d127fe16542c085931f9a3bb43e190eb0d9610bc691850d07c618f4796866c9a471ab4351861684af05dc2c884d50da24ffc2ca85810b263f347768573061e18547a98fcf0cfe1ab46918eed0d9619b431184bd04ad3f3e30a84d50d9614341ee8fcf080619b27e7c30f1a4718c46914fcd86d246ba7e3c40f0cd91f0e0bb85930b0215cc18781690c561f0c7a94fbd8d9e1a8c30a85f30a191f0e980925b151d05de21984d50da24ffc78185450a7e143c7aa942f0a1620941c084830f861ab47b68fbd0c563f1c29f850f22b60664321853f061e3bb40bb802f003a08740fd82fd080e31dc0b381cb11713f1e29f8f5522b61b2c311823504aa066407084bd0cd93ef63688c431e053d8626a8f610b2651047d2c6a91f4714fc2854f618da243bc7bd843309aa0f4c97884ef1f4615cc7b04fa38da23c0c29f8f8f87fe143a7bdcc4327a9204e2c994e328821aa429f864d10253de631f94e29ec318ac21984d50da243bc1e992f11ea60c3c19e93a50c2a2a627a9c62b0d862ce40c4843f0b492a7e54c8a9f06913cb608093d3046a10cca3b8f4107ba01ac898901527a93c56343806b277607748db86229e23165c8ac45fd8bfa152a787c11702f93c3608e811f0069236e2b588da939704044e544e18ab2138242dc69110b5109621294f09dcf024ca474e1b833e386a757c46d2685061e2b08186903711bc40d4e8b886a3e0a1eac70507a939ae2349586841f16741074e518dee3aba716c25b1f45171e2b793488473171c11c4e2781ca5152710c2b321ed382601c94749be70564a284dd385163fca6e1c0692835368635494ba9b371334a404d73812e52c269cc0f72981348e40f937e99c70f9c8f64ce19f5a4dca66ec6fd22b9336e18793b0999f1ac496f4ccd8aa646aa665c2bb25f933260fb81fb03a25212663c0f31c3933161fe91309947014c7d24ca1851245ca1adc121024a015487e434f869e0d6c3694c9f8d02487a39ac1970dae1cd208cc11919420fc41f683e9193d046608c8cc507ee0fcc6514cc59e1a0fe464d411982323c3a661ce271dc533062b586ff0b6932fe38192b8997b0a5410d4cbb86f2401265cc70f04dd32de3b48fb8996b1a8c2c9921924a647f440945ff8df617fa659c69f1f353276322922e98d70acc38793b0987318c440f4c13823e0ecc2794b9382f214325c5c55716cb05bc2984ae78b7212ca4e5c4810129270628d8d9491f7376404a8fd891b7520c3d2c7df099a1e9409548d38c1e0ef23f8c5b90fe1097e348825e914f3af4286411982323c6a09ac30f0e0a04d243fc5610309217e1de83c300a23d5a426c16f16651ffe08b85b28ff3087c7bd47f78d5a14323f9c1650115094605282508fa316a4369951104dd1f0e34686a329221a2a3d8c4cf0b024f5463a837b0f5f14fc28447ab9c66485a3d2d3130b691e8e15f83828f331434084935a8eeb486ca71810521f91d8e4958763134e1fdc3fc860f0c1227244e581e90b72081434f8229044e12cc2f382c9058a09dc075863108ee064c189900d1f2e4d8c4e747638f0a049449587630c1e18244e492a113951d8e3ba876313811e1635282f70dfa1b023bdc31104fd1de6236926a85d70bac17682951a711dd6315860f13911dce35091988bff17fc3774769899a40d42778055078200c41bf83790a0e14340d481570292338c6684763925618244e5860f139216e42b78ce9071a0b623b0c1431f9608549c393e08ebf164c3abc4d51e411d56234849c8ea316dc33787ff0c451d0605e868528891cfe540871b11bd1cde28f86b88e370bdc8cf470f83ee41ac0fd46f39926189a372c55b25e9198e33186d28caf133c21494a309e918ee34783b9279102b62df80bd27ca1edc027825b015918a6a038b690c9117c62f894428c3f195c37545ff8df60db4a0486ec8bfb05dc0be81a50a8917d664f8437193915f640a8dd28a87150c2be89748bdb015494483c2807f00e401f804118a9) (q (ReplayFast.packedGroup 6 0x37325bcc2770f9e11c477a457b882a15ec46dcfe71b0915ee36580830da216bc0d7915b28e603042878f551dd612be36584ae882b039c13b818f053a020c36586d10b5e06bc8ad947302961674060815b02ca143c7aa847d0af6236c20a8b79095f405c1c08f41095e08d431186511ad52de69de8de11952472474d48db9bca32b48588e9e8af70a746e18269039e50343114415812214b423880c30f9e017461d43679a0a058400142e59f12546210ec6b11ffe2de20ebc0830d9616bc46d418181ca4712041c0830fbe366c090810d021200a401781ff1a2a32bc26681810daa030418786d10d9615fc0eb85b50ae6162c2c39173082a0cfc07c82e51cca087445391bb0c621ac440f82ff26623b5a172c4cd10b617ac3fb421d8b6a161c3ef8d9b024204240178caf099a399445391bb0d620bfc10e8ef1191a3b9477b8e852a7a3aea0ebcf391b75020e0c086d5018204940eb858b0b0e020c2808d9f00c605ec69e8067061e1b44367823d0afe16bc8f38f5b1cc20cfc6d380e301fe30cc6c6800308d235e401c818f04ee10943a5857b1b49020e0eb858b03021b541878083272206ea041c0c103ae162c0bd8587024a060436a86d10d9e08f41b391e701c603e407980ff1b1a34f46958d7918660b9413b8d630586088c0418db085cb1b3c69e8d2b1af2369c6198003031e017c13b8039084a36942bd92050e961eb46d784690e4e367c39e8da305c915ee219843d1baa3652212c4371ef50d9e0608f3883af0c3c0c084250182049469e86d10d963c540cd942f0a1e0674092816f1b1a36b418d8323060e1b5c5038d6d1b5e1ac417881d7281906062ce80c1061e1b443658181084a16d478a818b03360674a4a8dbb024a4e9c69e8d8d1a5636b418a816f1b620d9c2bd41818182162c18786d10d9e1b2c8f380f303013dee233874a9ec3155c0c241818b1616242bf833f0b5e05ec2c381811e7b480c54641819e7a04946d380031a7a480c0c08b0b0d8a224421f838d1e9e2bba79ec4cd0256366c3ef81211efe043479e8e1302de1aec59986a3114e3c0c3454f3d899a04ac18a9203148a1ac4178942123753c56a3981ba9e0717ac7324dbb899a3cf40954c3d8dde272c3a9477582a201d44c744258da21b3c36594730332479a060c6cb0da203049ea853f0b0231d426a850b0b6a143c35684b9078d07667bd87de81830c3c060842503b21ac43ba88e98d261ada3bacc3d1fbe1b4499891a91526292c85485731e0605a418541d9884a0c3c61e80c109aa1b447d185470ae63f740ec8f61187a13540df877518e62c4a3bacdbb15063ed43ba931702861ccc96c41d99fba1b4426a8fa30a8e109418780c12002076461e84d521de07fc1ad8109021a143447491a90d8a4b9c1a48d7506260c549d485fb149923a654a924911d1076618780c10da23e8c87584d50a8e3f742ca8591187a4ffc3679035023a047c7e684ef277607648c78f5f1e2a46a454a4f159e2a46845264f158aba062404f8f14a00330f47efd1a9167d3f76212830f01820cf49d28fdc83b343bc26a86d109de01541bd93ff0d9e4f242e581d89fbb46a45494fbd9f6e42da7d1cfbd067a3e8c80e8c3d1fba15742b090ef16253f7606086c49f7b3e8c80e8425018243bc05d86c49f4714fc5f64f6198e62c7a796cf1904d11ebe2ae8b12884b109435184d527aa16047d144258182109436586d10f5d29be537838f14c11ebe3d792ad0d891ebe35184d519d240d47dc8f2d114e0f4c3b4848307ba39923bad3a52a160d22175c68705d5109630486d10c2a108421286a309aa0f8c286853f288910ee2b094ee81833f7430a8fdd1ec216043ba8c3d0876030426a830f1fbe3ef43d78ff50272050c3998ff795fe1ada7decfbd0f5d3fd628e93d89fe74e0c1784fdf9fba3d842ca85910eea1ac426a86cf288a10a47ef853f0a1a1b44732840308b53f763ba86b109aa3fcc0a1850d08763d847fa85730b021b2c38d8c3d018251147fb8fbd1fb93fde98b833d15e62b8c2898aac9feb16542c886b109aa1b3ca8683830be53fce1878f610b0206fa7f6c39311213f7e26a85c5288a54346304fdd9f6a2bca7eac6b30c2d3f3e4488ae29f7b1ae47d2caf50ffa2b922fdc6cf0bf60bc27b0c77509aa1b44781853f104930f63688a768eeb30f49d2877490c315cc85447758eea1354a228c3d0eea10843688425061e135429f8861085217f4a3b8117141a3ef434d86b7141d30f63ba84210da2109453b84d50eae16042ca8429288a51dc0b4853f2a1a3ef49808b3d23ca2cfa53bc4d50b263e9490c47758d961b3c368830f0182135461e8a770eea46845174a779ef229da61ec30f01821b449d28a0306463e84824857325492b5643093d48eeb164ca718ad5187910ee21d86d108521354a518cb0887710ec060830f0da21b2c3ba4f159dda09a23bac4d509de43bc3ba83d325e20ffc78a88a710261eba453c6a3114e3ee278ad0ef09aa1ac4a46850d02120d6a409c33d0d6e1a6451747af94ea4e94580443b89aa1b449ff86cf21fa0eec1d4843b206a076401285c327923dfc11b9207020a14343fb86831ec110ee18790ef1ef606fa0ecc4d527fe40d47bd8f0d02ef0da48e040c1887643bc26a86d107a61b2c0bb843b1e5a53f440993ff061e1b3c2778f7b077617742ec83a90182) (ReplayFast.packedGroup 6 0x11f47e14b8b8d62067419f85890ea637bc78a84b926f52de619f93f490fb21f42aa888691b70c3c46d46e18ae616245bc89150dc224325bccb790a3a15545994b79a4062c2a5b2c19d285e547a546c1251b360482534c6cf09f2100c8b285f29423033c8f349cb846a1892417c031004204a22bdc6b10af60e041e39387075e02ac7a7421d8d963bb4323866c83af1b4436780f923cd020e00c802300ca075a037c30f00de20bc36586cf0da2030404187df195e17e46cd821d151620ec550883902de0c2c9988383a6ee33440908383270d23ee52f816f23ca0c3453288e1845a4f4a417c82f00dd22a610586b690ff4ea47b8482f8fbe366c7bf867f195e13342858f710b0e3c0a1c1c3792919020e65784cd0d4648f44538ebd07fe0de42858609275101be18786d10d9e1b2c03785b501061a8c91e83830f27056c0cd8f1481070c3c04180c114f205bc022806f0da21b2c2da8a810972297429288df035e05ec3c9850f02863f9c0ad8d328f270c3c0418045150201bc36586d10b6a51cc8ad80c114f212e452e852511be05bc417847d11f62a0c3c9937b26da0c2a3c9c30f01060114037915b0da21b2c41785b51502030425c8a5d0a4a237c0d78cbf1da63d046e743838a1e50bc20183830c1235aa041c30f0182011403792030da21b2c2da8083035e1e4c43f8a8a8f271584351923d0e3613f40b0815b02ca05645038a8d0a1e142c1918403098630a452f83f709cd020e2da8f1511c2066c28d850f0806297a037c04501820c3c037920311c229e428e851b1516185452f406f8b12011418786cb01061e4c38d806f15062a8428c84b914d101be18780450f261b2c38d8083018201bc5458a7910ff146425c8a5e80df155c36587930e3615cc187887f098a2a040b78fad062614cc18787930b16162410a8083061a104c417858b045a01bc754487f8ae62d9241ec22d0c62188a3cdc57317151e4e06085890ae60c3c3c9879b140e1b84502479b86463e823c9ca8d15061b86262855316c9020e2c480c1061e3cf418780830296030419e86e1247a05840ad8165061e030402286cb0b1605640bd859d0f26480c5034793864634d46c58d251852448c1fc95470e851b865458a810aab05bc43f43678d660bf2041c6cb01821624187871b0106087619e8f3c8107480c545406f8c4e18943438297216d011618780c1010606bc03786cb0da216d43a98587036a0d9c38d8215008a08742b9814b0f264e9c2aa881f0c620ab4336457b9e824ebc28645558e7e3efc545421d81c220ec35c883c842b050c358806900d6035c286833f0d1242da022c083035e1b2c368806f0b6a1d4c2c381b506ce0c3c06087930e761c6c022833f1cc203840fc8f570aaa085418d8d8c842b22a43e6887c808b1b2c037804504aa4932022c083035e01bc36887530d9616d42c381b506ce0c3c06087930e76011410a82ad04e203443688165035e05ec0a182c1036a052c2bd86e11b1a0c6410e91ad1b72311c6fc8c4504463f8a10ece05060e3a9210ac6cb052e4232022c083035e1b2c368806f0b6a1d4c2c381b506ce0c3c3c9873b02861ac40b3879b008a14349f98295193d0116022802107b2021a022c143061e087410a8081008a4ea410982e711b7374c796479b82861ac40da833f01c24fcc9bc802d2ab614323c9c1430d62366c3ef8caf238252340b08379043a0cfca109378843b03449c3821c8e770c3c0b093510e76374c19f8f19052a3ecc15e8ba3242e09a239dc16102861b3c9f6937926ee370c0948ba3242e006c65082688af71b2c33644af9ba64a7c19f436781061b44365806f0b6a161c06081af02f6052c187815906ce48f40b0815b02ca34f46198d8d1a56369c048818f00ba03b4891873d1ece45a438e8e311b5e52f46cf85ef1cca365220cc0570bba445a1b3c6cb035e056436885b50ae61d4c0bd836708320c547948e132152213220cc367083211c69018a4488331ae418d8a4302de384a1b3c36714221ae4507436786ce05843ef93a7082b0c8c6c643679c1a3b5c191816f1519075e094816680df020c06081af02f601bc70681611a7905668a0913280df020c037815b0286236a037c06f01061b2c36885af035e456ca39814b0b3a03042878f55095e19ac7668ec906ce3722037c0830d961b442d781af22b651cc0b481d70b3a030418786cf02b21064a17850f1eaa105423e84af0fd244cc9928471067e0a5403744719fb2100c8db44198286202c63e8fd9067510568ad814b0a1e11f43f48415083237940c884710af61e4c7738ca88833052c8ad850f08fa1fa420a818d22461d0c3cd857b02de10642398f251396006c01481291b591066891873b0efe3d9c0c682730f9e3b9c0738cad1a2e360469c84331e260dcc20c44159d6637141b3c1911a09056604185af02961674060830f06ce503c12e8415031e05645bc83071d663714682c52d08e2415c8914ca9987605946e64b79860e3ac20acc15b02b23bac13b818f191a01740758ef5012214b423880c2882b3c2c7828eab032214b423885790f2e1e4c39e8ee72246325c7ad8dd086cf020c36586d10b5e06bc8ad94730296167406083671e16064420a8dd10a1e3d5489184af0e863c143cd857b8a5a11c42bc441582b63b5a1b3c0830b5e052c1b380e7082a4fd42bd8b7911b6))) (q (ReplayFast.packedGroup 6 0x2a243388a79042a2a1c4a985b903d218542e9839314bd08560be80c1061e02843078a8a82fb028410a830f0aaa2a04368882b29fa299c42f83b514ea125c1d483bb0e7605bc54e8839107603044ad864711ce0e0c81a8a0f05fa3c3408e820503e205f46fa8e0b1e4e48a4920826890bf028410a830f0aaa2a043688ce89057028410a830f15321cec2aa8a81105618ac94d8a7490570c3c00580c129d21b1210ac6cb0d9e1b4418780a10e761554338816f0c2a29744a886470e7e0c2c9b682148ce3217c38d86a3099a33a4453867126e220aa42fc4cd206a33a4453867103fe20ae1ff93a88ed3185430787688ce31a8c26686708ed31a8c2668ce9114e3ee475e8769074a4fe239dc30f0142182441580c1151605bc39d485b82de213644f884786260c2a422c5c510b520ae05080c10c12480c9d28b3318820d22338cfb91d7a142a323c52125ed14c612e82650bbe43c43134383899a0e0a21fc6a906f23c441f1438389de523437094828143028400580c10d963cac19e86b70ce21a4c34b820b0aae05bc185830d0a6214d4189822d0ae6104c3778dc716790286060884d07063e7c41584cd0da21b3c365855d06924e9490186c503120c4c0508845108e285c56286b10dde15cc2d18523206a13bc32388ee81431b4436594fd1aea10fc51f86b1014110fe315839d15dd02865968ae90dde10fc050482b8706213400580c125b61fd41a493a524060c4c1ce8b0a8707213400580c1061e53a442f87f511f60e0c53c816f23ca0c344708a7e8707002c060830f29d21b1436886cf19d20ecc81a8d7502ee3e7c43e838324062a1a1c1c62b23ca20ac53985c5070521f6505862b1405217e00580c1061e53a442686d110be53f4430d20314bd217e3fa920314f1213600580c123ca21349018b22909b002c060873b02de182c55e473b91c20c32370c37927511b7e2669035291a3c341bc84ee8c8f047c26686b1291a0e0c1bc86871f7a3c322fdc64d1b9d15fe07c90c68af73c3c0bd81a31f9112be9c380350b963342212c01b28cd0c6611682d4859b03a4212421d86260e7210ac31303af0e74a8541598da21b2c037c8610b69011624384308017075c03783150d960c3c0058159008a030410a830b274a213210acf9f03af01bc005830f01821b2c0ac93a508e105663548158808b002c060830f0d961a8c0eb804508e205662c486ef033a13f2022c1d7001601bc060830f247a1b2c17d81af02b237640228991042705bc44d4045862a1824a0891c71661002e187800b0c124d5402280d526a20854182404580160c6402284b9097e12d425682cd043a0f4410985af1e3d084e304830f095e038477682130c06022c18283bd1afa35bc6ab8c270446150a1e8c58b16e508760058045097e12b430486b1061e1b4436583d1095e15ec2c5821c8af71a1478a80e109f2084c3238600895f1b443678a1087a3030402284b5095a4ebc342800b097e06bc1e8802b0136006c04b860303f609a4332862087a34ebc34280e10c8e1882166c31900164d5402284bf096a12b4358812507a20b340d784af0d12136409492170036236c070821305e112be00580c1008a12d42568319105e10c425f82cd0d6214342f785eb0c410c660058045097e12d43588d9b195e0b348dd83178c0632ea10ec57f037643445b24045808a002c30480c1061e1b4436585b50ea6162c25781d7062e1b8406081d70da21b2c3a9800b0b6a0c3c2c584af062e21f42c38215036a087407043178d6213346cd87df23823dfc8dd83df0bf64e1c901888683af4e94037400b8d6201bc060830f0da21b3c365800b0286051c0a28f15151a15cc2c484fb0a021f7c18b84bf056a19b40eb8631063248f430a860f059e1a2c30c85c910be0464220831b0dbd110655d855515890c6636586d1061e002c0a18045028e3c540a28a8d0fbe01bc06093a50dc10c5e00582cd82861b3c0a386d123cd0a5e2208c06807f1764345400b8d6200fc2c58587001632bc73291ba807f311c287400b8d961b4418780450e7615fc5c58dd9024a0b34358806f018208f478a82970376075c2c38e1700d6002c06280e301e60bc4343857b1cca189c116825926ca2454001803f18fa0c6418b8ca11862308c6178c1d08ce4222650c05d029a349c2128d2898fb30a40a68d24922b05bc48a473b8d961c6c0d782cd0d6201bc2ce80c1052e311c2c4816f274a22a442642978d620c3c287850d0b12161c70b8296859b0b34287858b0b0e1ac428685890b5e0a5e344830f0d9612bc178829705120ad466b429780d21b2c3368297231639848cb8268859b0b346228e65195d0b360228c7d059a03043588c470b1605ec2c48c4500d60b04037823d194206d439d8e651a6e32b46e98eed1a6a0c6c43e4cad9a5e34ec0a5806b0d9619b46988ca9183e0594203956905cd32a613a80ef297a088c8ec4ca1861e06ec0eb812501c64e4407f8c1f1a3234c46978d35029a088c14083191fc531f616680c10d62311c2c5817b0b12311418786cf097231f46b582ad22ca3cec65784b91ad620bc6998ce10cba0a6c534c22d06190b3606086b1188e162c0bd8c450d96002c15682970cda3cec25c8a69195e35ac166882f1a65002e36786b10016311a63ec4bf097237f2623c6d10d9616d428584b909ae35aa622c6d10d96) (q (ReplayFast.packedGroup 6 0x9c057801901ae01ac91c80232396049c012806700ca1834309889903d2308468d814d1a9d009e063806b004e48f42f0861500d1031e057801901ae01ac91c80232396049c47440af80d6035c91c87b880d3016c06b806b05ea3e72013cddb00d500960358ddb004a006403581fb0c0a016c0138613109d009e0358025003207ec309801901ae01ac1b480c70e02200c2b680af0ad60be488e800301b2009c2b2843100b60bd41a080690faa203c420883f040a224421c8d5e8933319c2f18c9a86d3035c8cd806a868301ac6ed80d700d6008c00c802506d20be40fd8121068201ac302805b01ae3e9c8e186131f390da661c806700ca008c00c812103960d060358019004a07ec30987ba82ef0dc41cc40b986e22192035c06b0fde01ac05c81770fb603543da417781ae06dc3ed87fd109102e605c8c3902ed02e601180190931020e3448f5280d7020c94780b9010601ac92b80d58a3a50ea035c0b900b6020c035880f01aa3ccc42440d58ad6035c383869100d602e40a580830602200c1b58c9e80d7020c05c834100b6495c28e806b06d2376406a43698a3a016c06b832f01ab1ae442a406b8d62035c035806900ce456c28691af0d12214205cc0830f76035c0db80b90106212492b855927b61f3205cc17718721eec041c7c5017214443e2836923821f1444488490106220c43b84c50a9e01ac03284e722b60e342b9841109221692041c08301ae035417987c510923e7c3fe881081ab03543e283690f8e47043de87c1287503563e283690296020c18080d5238222242a788490fea492443b47f58a2e1fd47df888281ab1f1428891af1a29020e3e280d5018e22843e283691112153c42491c101061ef43fa87c6911322243e2817696a3087c5a848898f8a02e43e280d70df6437c44491d3010534560358067254d200e00c80251a4e07d23e2c0d70e0e30e43e282b31006349c68a8d249007035c308830f018e00642b680af18d51f1640184b90ada15ac3e24d2580d201946928d291846087c6124d29844208946aa48039a52006461c8023024200940fa80d70c22200c5be835f1a8534a600c8c390046048401281f50c22200c6924d2781ae0c3c00c80251c021b4a692c06900ca34fc61082231a8134866aa8c250442350268bc6910ad6441a61cc1b701ad23a603491c31ac5214619782f0907315941d148278ace4382410c14d1a411ee630a87ba8b5b3ff438b873086cf14ac218424984921b120e2c68f0b59035e06b86b100d2019c0e2868905e20c4c1a4882681af016c06b880f06ce2144413805b22b615cc3dc8589215221523e5c6f926591f16308935e81af436c06b436786ce035a0e2c06b00ce4fba06bc0d71a2e1f2c0e287c70f7a35a48f287c4838b0714041806b00ce23a48dd41c58f96035c43b81c501ae209c2fc88391041020e03380828f97035c68b84df00ce1f2c04187c68f97456c2b9806b00ce3dc426f87fd10921624041806b00d2008c00c81270f9635fc6ab8c390f8a178c40f4d1781aa031c89b434180ce01ac35891ba81af035c7a5935081af209c06b80d50c2a3d2c1a08d170c12349418e92909a4b016c034884f22221f5268bc615255d327e0348065274120e60338069193e01ac84f858926a120de2b585b4904f209c30588371a2e479441c4d19844a31ba61cc06b00d230e493b4d178c2a209a682c6210c4e0a4ca304cf58c7a185a679c6c309d1338607c950309ed335e19b8b688c5318a4a03838699ab10dc3d64cbb808e021a656c16f0619328604c9262988f1b1c36685b49883310468180ef19e5310607380e91d71120e2419490987b002c1374b8b8d1614f629e8485275d205623384370936416405344dd9e1a13ca26dc4dd09b600d22bec8150afa335421e8dde96cb11b42504b23809207ea57bc10f242d2b8637e86090ed11e4e2b286ff09aa48f435185810f26142a555c19f0b6929e637c8c3c94df485ca8c85de94c3116470e4a31809e07ea508c4bf0cd909ee31585d6839b073413d82329407172c11b8622922b101caad85f7006633d4065821691f7026c91b40918122443246dcaab15c20e4c57b48a7a1ca06cc04a489b8b720b62443c5c90b963c3243fcf8d26463c8243ec6911c79217e43f8f549077146428a89c690571584954481b9ed2448a049c09304e6409a39dc81b214a5062338c62d03ce17420bcc179203a544c278446188be47bc22d426984d22be431789f684d318b431589d4842b197c903417d890e3752060d4970d0a4082050c2bd2195002e005817d0142030490181d786924e94189839d1665002e365830f00161cec0be86cf0da219c410a82690aaa0d249d2831303ae1c6c1ce890c83af0d2418993a503ad09a60a581be842b085436586cf0da21cec338817d018209a45838615156225f43658647120a1c6ca088a3084d308540be80c100161b2c36786d10e7619c496d830f037e1c6c8cf826906920c5430a8a1684d3058428981651866144c44883f50b4d0856060800b0d961b3c368873b0ce24b6c0be830f1f5e2c8c4c494110f8628f20bec73b0142002c060830f0da21b3c36594e902fa2a145498a9102de19c453d8215151e184c2628ea7030e139c209809f071a118453742158b7225540f486150ba60e4c530417d81820c3c39d80a10da21b3c365817d1516) (ReplayFast.packedGroup 6 0x6ac99a4db9842e4e0c3d9432d85e60cb46dac13f05cd36be35893fc9b5b4cbc7d44da5a55609aa6d1c3bb1b3f21546684d858b82217a6bfc28928d535f625b84a701c1070606680dd038135be35583370b1e1bba6b6c3c70a5d35a605281889a7715943694d37a32e462c1334d358ac62b7a4f7c7fd13dd34ce2b189769a57077c3124d2789aa16548474d018a7e53ca650c0c9019a166a635c30f18d5327e19b833509552fb6348868a89eb1a44267868a808f011c27a4ad58d22134c4e144ab895612f40704abf875e02ac22e44f78ade13dc27884ef074a305a27bc56f09a2134c60b83b709ed28c61338a3104d52af62c092c084a318bc1284a79865a0382500c3dd29191f4619194048ca31f441098ad9143e19445658323280a2b0c1098ad9064613542ae8a0129ba3e82328c21315b2194456a8ac294032b4443d8aac938b154c9f5496389aa51120acc4b502b11e962b587a48fa33e7c3e8484d8b022fb23e8c213067a28823b9c51d0d691da61918fa10ae60c2c0b48d868ca305bc82444a38c9e1944070421d843a128c500421d862a0c6c510421384261da47d3877304261a843b480a3043a0d3c1b48abe869f394419883330c7e1bdc348856f054e0d3c53c47738ed2084c10e830f0c120acc35087730dee1a4431f92b524c20b8c3e89227099a4d6a2acc6f70c7e15647284769843a084c69380650c121bdc3b486092406258c5528ac10b7207a43e0c62b0ba11da62b7876880d70a44035460d8d4218fc72892b50356163431f91a31ca201ac14887b48427084c3e042a7856e3e62109c2130dee0874306884d0c5a18ac6508abd0fb60a9c4e24abd87aa0c3c43e8aa4909b2b2464f821d23522af4680884c9593155c362484d909a47945644d1b82de3456159830f061a08b4710826b158f03cc9554abf8c7e1a4435484cd073a49eca2d806a8c1b2b1c30689c90c5e2aa43af8abf194305bc42dc8470739183610e86f704260f54187887d0c19084e10987c195a21bdc10e8c9f0f8218b431589cd1a4a2ab23e0d1a91595084e37b821d0426298c68a949b129d084e37b821d1a4e1f043dd82131a521f6a109c6f71a4a18fc03286f7042632846da47c1843a1f0437b86910622346c36247c19a4e087437b87c1001652223e0d1e5293625a442d89628b1b16343e04d27843a1bdc5638d27139218bc5548d29862221f2693c6f7043a002ca449203157d2b1e64f91a9158d3496005887c842734943158aa50426284a692d1a91f3e286268ac62d1a2a002c4da4d1b8a9e1b4a68ac62b10fa296a2acc55900d50d6ea3c835a9a0305a4a204cfd81963d22653c0cd01ba06ea60ccd15183210dc21a8cfc98333b7421e8d008047008c6538435087a306268acd031dd210e476f461f8d52165c30f4cab83d624aa651c4290bf532861898348993f17e410e4c9b83721922314cda10c51324e0dc80e091f7505c2864019803223ea639c0191941136e00c84da89bb006426e48a78032229a443c019110d1b7e00c86de895f00642574c398032328a60bc0191e191d8600c87608bff00642ff46f380321bca0fcc01903f1107600c841c8c77006431d41078032041a058c019016118a600c8628956b006480b400d80320032558c0192849025600c809494f300646554a5f803253324e1c019273123a600c8f0691430064a8748998032521a444c019280d192600c864891070064a04487780324eea432c0192791215600c93868fd300643f44851803245ca427c019229d212600c8eec90830064730483f80323842408c0192165203e00c8f9081c300640704035803200d2269c01909a5200e3168c728feb172499442a78c7e10a4153871303be19fc3f7c2911ca11f6e31695068e23159453b421d86d2087205fc6ab0aca02fa10ec0190e22087428280a31b4218a43eac4b7056e18fc90047c783c6336a3dcc5b9258d08763dc86a1043a2ac40b787c7061508762aa8a5f043a0d223e3c3131ca11f0600c8801096a1bdc2c78eed2339161600c87e1056618fc3e992011ee612dc2538449280e161431047b98f722ad455c87c1293e270a3dcc7b90f8e1f549678ac28fab131435486f70f3718fc3cd47c7a5b6480c5618abd0f8e168a3e0c71100321bdc31f91a30fa61f543e0866d096e112489f86212b2e08d433f8cab035639423eac00b0da51f4e00c91a30c7e1bdc33b8679026239443758f5d285619b40d5829121011f1e2b98fb124762b023e2d4770c2d1f0600c82b50c2e48ec44f947727a61214a6547bd8b8a3cc23ddc63f1fb11ee638884b50ada1d4a3cdc79b0dd51ed600c86f728163aa493e45598522077c2ac945a8e23183431f92b500d608b43508e510c270c4c184406ba27e01ac7ae460d8c2e0b7600c923b113e06ac32286a70dee1714a3b93d329263d042ac8431229e49cc79882dd00420ad438886cf20fe19b22fac5c528ee524c7a0843100664b522c2c67f1ca1156634093af0a7a4062288c3bb111613d205ac0b503fa013c9f243698dee3de21a0cab9269e2b4206cc01909b650a401a40d78d16031e00c8c92817f00642c287d314f216148a140af8ad21b4a035c5c9286501a611680be80cf164c28540658ace29da02dc3a50dcd009e1e78121024a043c7dd402586b2554a011c5f5182d0066035805b20c601ac02d80271c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aec28e88f6a0e741cc4a8507f9e8a41ec33693c11ba941ee32e8f351e8941e63838d3aa0ef18ac31689a892eb18ac316892c842b4f0c10a4933926618bc4ba5063a7ce390a82cd2071e8a08ec06f8dd4a0af3d04a3b50458a2e2612821c65d023119664248658a07f12c4208503d8b9218fc62c913ea063429c815d02b0399409e4bc80a5126d31a64398c69043e31ea32cc63f0dee19b4255861680d718fc37b86a9073a39dc03586ea86631bec1988658a0472bcc57185171201115e06582ad0522376413584570cd9407e2b1855715d9406e34386831cee08d47ae4333873a18fc198833319a712ac93047cb8aae15844be442d8dee18fc2df92071e8a1f2c21680cb27ae184426047cba2d64ed411d458f8df21934a558cd30f9608d42c74b8b8d4e17146698b8b0bf540662ae8b368fdf1fbc73b50098532402280bc56315f90d067d783409cef1bdc31f8e771ca1195631386210caa45aa80ac2371f69236658b8517166d163e2c78338862b0c5446c441d806a1074084850a9cef39dc3754deb807637aa3a9c4b90ea540460588622a00b50c48025009a51a4fa42a34c598dee50cc21890e901ba316227acd1f09e93ffe7ff8fa28f5f15843d74f0f8ac23c3a51bc5610aae2762377c6970d3228da033c5930d5229dc03386c90dde13f22acc6f70c7e15643754a4d871a195a504ca4d063628224e9c62b0c5a274a803cb3714a22d1454c8b2b0aea42a2802cafb0c5e27e26e8cdd115a513d606384f4891f108c2475001878e42bc3104fff805e17f27eec3c71f5200cc7ee4fdf955606ea54ac0df252d0b862e482e11e25293654a831514993f762e48fa29f871fac10e49d1a96e52d492c49c99f8618ac31689d08fb71f6c554862f13913f3623b83cc9f6b53941334faf9f5e3ed458b4fc393ba18bc56f4fbd8ac2155c584483397f61464402d50b06364db23fdc833100a1fea7dac38f07262be27d7c39107262b8a47ec62d11f93eb67848c9707de3c027bdcf7b192d3ea61f18dfb078e037c6954fa3a71a18827cec0310ace10bc2fe4f99889a1b4a7c8c6a90ca64cfa7abc56124253c4e21386269243248458d8517167534462168d109d970e441c98adc9d8706ac1a148ff9eae142a46ac8d5040a23fa636cc6d1e2531fe7658c7f07ee0fe47614c7f98fe0fcc63c4ecb9d9632027c2c58b0b0e203a7bdcf0907ea3bf27bcc3791ed937761e38dfb1e8936466ee8d9307d63672436c86d18611ca639187291b213da6610821f18453d6e9ae89e10a3623427abc0dd22493d4e082866c9e9300c41e14de3833e41026ebcdd7117a147c45b4dd78a4a14844cb4c3b9bc6375c61d4f3d8c7a1ef268cc7e31a313ce6a2785f1240d3b962b58c4c9db73a140a68dbe990b3b6c6424c6798d20fa46334e91aaaa41f40728d0298db3b9463683f71d213b961fc83f318cd36669e992070c2d34667728d991919336668c8cd918ba088c7204d199cf234647154f3398ba399c1f78e5c9ae335c411083f51cb13cc602a83c29e5b358c1118d7880ef09d403b4ecba9323b2a792c44926293c4e6378e9307ea3a7274ace9518da0fb46344e9587e20fe474a4d899b1231ba03bc0eb04460aac80d80769b133a4c1f58e969987032c06d81bc993300e40014c8787ee0fc46c482251ca91fae66187eb1932322a3f1c7e319160fb464347e387e21f8a770c0fd011532167898ee08fd71fac1f38c849e2b037c8184f13991a0fac7724f11a7560bb2426c6b102862132474c8e91b3d3c3e2ab8b0a9e1b2aac8624f0b8d2e1a5473048e391c6148c28e8a7a991311ac6444f078a3250ea033c4d50d52019a782c67309cd1ec66ba87b1195d3c0e424866c9def03b403c4ef599be34241374ef18ae632fa471c8df0a2a238a776d229288619b2775d2290436510c9df42958436510c14a83869d3f088c74f4ee987be185a773c213157536162de8d8494231c0c5084b6581de2d926fec3d11bf9068e0d1817a9dbf12d47a74edd81f61fca70dc1011c352b4e1098ad29adf1be46b745c789a2171a52fc40314bd1fe613a87f885df0bbc3114cb78d4632da644c0ed19111de613c87788caf15a432b4ed789aa0f4a769c2751f091e8613987a08e1315a4a51428385061c2241dd389271620ec28f89da9d9b0e4c1c888f89d931464292890c9d73155ca754eb38ac62bea758c6cb04cd3aa62b092c49d4b158c2ab89709d3f09d4a1c46ef834e1bba2ccc5992241372e34c8697149d36961878da51c41295e6e58a569a6b158469a4e9b9632147448f4923963a14744914e61963a145459e4a379492145451b4e3d949a145451d4e258ac2158c5724e178ac215745194e138ac615744b9473588f21cd26e4c5611b9129c62b18a709c2315742b08b0c9c1b15842ae897e9c1716043d24e05827a3612700c0f304d537f62c587a49bf303dc9554def982e40d26f2c4cd0ace15142a584f50b2a543218ec31d12d9378609280029bbf02940014ddb92761b6a6eccda504cd37461c78afa820f0cd437b86ab1ade041a6e7d20705aa194c2184357a32e0d5a6e6c0a908bd0cd619a864b26792b561d48ad49b93158c4b74357842e0a24133434d869a0d5a56ac5bd07762b526e3c5570ac62baa6d7cdaf02410f4626683d09b7733a42b38dbb0a15371634785bf26ed04de8cb81369b77) (ReplayFast.packedGroup 6 0x2c266856721de43f476b947f023a405443b40a18a76045c05f8869135e2a3c538883515b65234a4181790142047408f86bb095e147c1ec8a628143520ca4684cd20a643bc050837928be12bca3b83b327512b6e7cf8a0a94e3045c29d80bf11ca26bc9248a8e935f21a4348856b0b2e14ec08b80bf14e235a44dd48698a76045c05f8a7110d12386005831090d329f43e6851914c6182c8f28a9690270e5c27340bf91c202fca4d8e130d8902fe19e853b2136238405f8813135e21a42b38903154f1aac19a8e51207a275e18989d3845a0c22423c16f108d21a605f869113a6426c57a88691207480c5774869a13621a405f86911026045c2678f9d0d6e2bfc665860b1bde4284481864712f5274e00591d6935f0c44a1886ab135d238684d80bf067a15ac348853b0b2e0c4468b89d68b2f002c1d140bf817e4ab4362833d017e4ab484d88130a763e9435586f70c7e0cd48d18e510dd60c4c19b8597069229aa2cbc6f70ffa24e44e98aa70956165c78140bfa136204c470833d1c4a155c2b080bf15b5238684d8813022e0cf4362901b0f6a42644708ff68f6b1c0c3558d6f0c7e468c3da50a184262aba80dc7bb2009270e2e289c2935f1bdc4d747b5866a1ed437549af8d2252242ac4813a14642844098f9f0a761acc17e81e929362eb44d78b8b8dee406c5c590a5a3ca28aa409c813214718aca4d90a1a1363e7c49f503da07a3d7284dc56310f5420606d8291202141fe1c885d6956f0e4455b4c759b0238742084abd98ea0f1c55e49c9a0fe1f344e44a37a93e28da378c7e10e0e498450884ad111216bc3784f9d899e3e7275dc7031d750a9e38282a69e271724789405b89a2016a6ddc4cd1b7517d631e85f48a6316fc2984735850a1cd26d2c2b31b4938162de8e04869f468c1a74027809a009a06cd08101b133867b58ce086b7159c1ad90eea12f40d4847c4cd24613e461f58bfc9aff35fc1784a298df63e4249cc5190f9914ee49c853b0c7e28a2517c691261128a666d87e124c203dc314453b9272141429d8a2f145132b61b482dc945f26bca4d4a29a93e3e7c49349af9f3e41da29dc9390a0a14ec08b92e90d6e1a645148d69135d1d1e0d983008a7724e4a7d87471271080e101853a9273426c19e909712723884116908f07aa32b4315949b145d32b66568aeea11f3e9484789870ffa266284dc9391c4208b484cc30d0d6e05a40b793d5041d425e19e8939022e425c59c8e21045a1ff458c83d5195a2cb284bc33d022e2bec49c830f04be2c642af81b71d35424e5b08be1044a2ee2848c6911dc93ace33690d909e524e608b8eb3067a4014a4f949b1271275ea4f89d6a11f18aca4d4e9b96323a6c3e64eb3822e0cf475990050d8942361ec885486c715ac3488f1709720d8c1d649b3a93e3e7c4d9508b867a045c4bacf9f14a5076e0ed8622926725d44995081813202742a4507f9392147447ed4d911fa46d275dc4b90aca48ca4f7c62b139218bc4f74ad58d1e347c26790fd19962b5208bc603022d205607488149b5f539c9f28dc51c15326e26684dc885b15ac1c18dae822f045c2df842d29ce326c9f24c598cd25222419c5bf0c4e05f4903442d8d7610b40058833022e1a3c9f285bf0c22400484086d320fe20e475d833518b141fe0df857109aa522a75dc68f00164f9430890810da63aec19e8aba9e1708d44204ebb8b564a0a216cebb27ca20cc785842d20fd3c2e75d86bb1e161ada844c6ab1ca13aee3088eba9f83037c7e04ebba7ca4c7c41983110b7e1a3c10a87031f4620e49dc4e4390e631a462b42eb8d0a0baa48cc51f0a4a2462705c3bb075223a26efd36914dd367e0658d9e9b47133481a947f1b4536be3ef8d9b099a368e0ff8dae9b3f037c26092009067045ca7393e50b7e20cc64dc3a91b4528be656899090671aec41993e5022e1acc5178d090c224c3417282f328f528be35d88330d6616fca7386110e0a50ac98681ad0e0a41b40d98d9e90674f9408b8c9b106628ba6cfc0b10cd9326e2df83bb29ce0ea46cf4a2f8e0e16fc9f28611276a3e247d1821504ae4ee20f7c33d145d045e08b81ef0c064c6c35b4c8d840a2c7208bc1ef1f3e045c9f28611071a0b9452481fd112214645098ddf134d29266638cda8e8f3f64046874683df18440f7483399b61dee66393e4877318fc90341ef8772180c35d86b70d2e07ba1dcc3b9022e1a3c2b5836a8e93393464682251d751d1e0d88c9a8773045c9f2856b29ce1c1c1d68e0b20f50eb6383920115560bbe0dc80b083df3e7c524851f1439045e2e686b327ca1dec11e908908660ed41d682fd1e72002c77a81170d760cec4198e431cf6320c83181c9007607bc3a387270f5a33ec69c8ed507f21d2208bd3e500160e9c2df83b929ce1a3c08b86a905de08d473b411788521c4c05e8237006a136c70f8f21022e51620c0d4df0301422603386031fad421612f81be80cf019c0354c598c7e31641bd8f44a10706940704c598c7e31647a2477b8c064f9484183b50d6618443bd9089210a4f94841935721131a3c31f8f45089a0c448eb477b8d1e1dec8415087835e06d40585085867a4c5a841d0831fae4f942df86112002486a841d3e51fae41fe31f86f720fd120607c950288c3120423050818cb619a47a290f104dd3b268788f44906720cc10e4abb9d92)) (q (ReplayFast.packedGroup 6 0xf1c20992150a120d7480f8fbb1fea029431784429feb34645564fbb93d627fc4d887d113e53ed663b88bc9f4b07cc0f880349aff19fc3438d7f27d93bce19189b090cb21940a44ee39c96322c7418ee31de608849ce4f91861e372a7c6c275043e402a3fcc68b0bb6489a0e4c1c90ff2087ca6349bba5ae54240f289ba9eb31034a014f49a5962772797c65b0da532ae0f48caa9a6b025c04e845e8c37186c82c4823965e290c102898e83cf208c2148f2f1472079c528871305aa186c01784d51a69079e41189b1085251dc52a85b90c5a079c2ea838d07264aec7c64f2f904626c4214947714aa195c1c683b514a216e431681e70ba9208e3af8fe91046108218cc16f1d4e104c18c830c9bf30acc187826b1c424984312844b1bf13a9e0b78ea683cf079c4a54f2183d6445278cd045132d13fe27f84f91ebd3c0e750935323fd3b5e07380929d43119c21a90948eab0f9c3aa4e9b8e723fe423a9515239d38f622486d2929b08d4136493b927625326c6cc9107da325263ecc7d1b1938d600e8f489a0715844594cff81963d62269c4d309e5305665e94431f2d226667f8c1507de340a332c6651131021673f84751d0d011e04291e9008d38962d781bc9c3f3c6482e826a9c270a841284e01a7564e0c7cb4359861e0d646e545c38b8607c42ef4dcb9c023762515cf5f145536d62b49292956f1ac455b44a9895203826c8c68f06d535ee21e81889adf15842ab8563162e2cac87f8af89a6b15a421485fc9a5345ac808461b8c36187471a4d17a16a3d12677c6df0705334e2df8c608e2716fc3894ccd839e04da4f7c1cf13dd332e2ae899696f34cec06980d1019e027404c871b1e961b248768b789717260c3ded303125d193632687bc95f715742b089da8dbf133466586de95d3148428988de95cf22c41cb88b295bf07ac0f488aa95b70c240c4822d013e09aa46dc5d70ba216e446d4ab7857a4fda436cd9110d91186066842308c234aa2e3c1ff0b8d10ae07080b1254634aa1ebc42b07420f5a547c55f10f529c60a284ae94d733bc1e084f28843002c210885c946f172442f48db8b9a236c1cb8ab69457463c7da4a278aae22d23dbc4291f1a1edc7d1801f21f112062118d2a82ef53140bb40fd81fa118a0b3c48102cd27be9c191950cd9272e9139216939302c466949b3836636924d7c393072229aa4d5c01b005a0f0ca00413f827e4d9c17346eb8dee18fc8ce8e510dd606ac6be4337866e36d2238c6810d0a11c24d4c04b0785128e2518004884f109c01a4939884e0e7c2e493268fdf198461c47d38b364104a6d46ef9f22300a330c03324d104e63598ff5027114760fb853a88e31fbc7ae434f82de33320f7c705061e2172007c1ef069e003c37787d304c71bdc31f800b073a16648eb84570671003e007833d1f3e11c2007c00f03de1bbc1318421885215a49e384d5084243ac79081a50a3a117c05488a10162272a28ec661139635f2131c00f03de1bbc2b493c700162172007c1ef001e1bbc3818d24801f07bc1a786ef0d660bf4381833b100212d4005827f02622f9c925866d100a1474843800e84bb12d4381863d27a619b4098825504fd05d640084b50e0615b4214885d1f1a117c02880a904c6097433687410de605d405846ef83de0d3c49c86f71a5226a44d5860b0d761bbc35b49ab93521acca4f883b0d7526a63dd89388f9b1c0c694434f8f9a1a441a781ef0ade3a823e6c34f03de16140f78659061e1c143f0885d067a4b6c7cf8e3d0f9a28ea42ec569085202bc33d86790a8a387c38981a50c8602c46be8dcc869f21740f786b30b9a24e41a786810d4e3eec30b4939867a26ca42ec85d011a0cf40f7949f11824acc4f148c18c7e0a9c314485d836e07bc7f48a37293e3e7c460932113551c1e18787071e5e04aa32cd09110ba15b415984b50759163e26787131e4218c49ba41ef8b9a07ba199c1b105dd07be035858f06663e7ca4f8a2713521ff45118691171607ba2c7cf9f066601ac0328a27214a4f4ca3b863d03ee38b493087fd18d6288c01092e509290cce03583331f3e01940f1943d20ee4794515858f03dd0cce032833327a651dc31e81f70566498411a8a1103622ad2199c06b1f3e42920bcc63115cd02fe19981f680d701940f194d680cb01ac08b80bf067a2bec0bc8af10ffa2b7c032920315d105e60358117017e0cf43dd8afa81431bdc8ce406b927201ac05f811725d21b12035c11700d61a4435989af0d620284032855923461962050c0a100d6045c05f893913920cf459c92030d762cb42918179123d27269d29004935f14ec03380bf2115196603283351b42335c16e865886b721342c0835a927301ac29d88e104bd20d6005825e80d701ac08b80bf1a6a1b12035c117017e34d441a806b13de002c40c833d12722c6419a86f71b42335c42480e104de03dc8ce49398d661ff43e68b3913a20cd437b8da119ae12ac424919c80d720d4035884d017e045c3dd833d163215545964835817e045c69a883512723e7c50d88698c16372c35b4835817e045c17fcf9f146901ae29d81bf00d6045c05f8d350d8a045c05f8d35106a0cf43da8e9a80d7045c05f8d350a761b140df8125022e02fc29d80a11a6a20d400586b305fe2e0c4348e9b107201aa434c6d506360cec6bd4835822e02fc69a89c882f3) (q (ReplayFast.packedGroup 6 0x183c32f83bd244e07dc6e592171c5a187439443418e0616d4059817d0afe06e42b2854f106e32fc623834111a6072c3078aa88397072c82143418682480c9a643418b9a0ef41a091b9210d0d0609291671b2a364c61583f927d62a920dcc0b30e0616d42b2854f106e32fc0dc85cd06821c8c57693eb15c51c8e3818837197e02cc0dc85cd068205f40f185b50a9e18ac391887910251c8e55c87f10c7a2c6a0dcc703106e02cc2da85650a9e32fc0dc8771071a05f405987030b6a15942a78837197e1c8c55c8ae30312027c2bf9043236e3d0441787288e4732fc38188370b6a02cc3b8854f10c62ab443381250312027c21e87231b0641c411d486790a6421a431ccbf0e0620dc2da856501661dc4431838f10ce3efc28d90871201218e5848aed071e2b0a3b8c0b30e0616d42b2854f106e480c5848ac3110a13a4273851b0986244c78f81b7035e06d45218a8b0c9208bc59942db8446008a0dcc3410ee105f605987030b6a15942a78837197e05f416d834103721dc659593eb162d06e665f8703106e16d4059817d05b61dc41a083bd0aca06e443181e91c8a395c72c8617060a0fb41fc85ef02ca315a431c985138a263a0dcc703106e06dc0dc81250116351c6cb8d931b2a30ac0f481ed19111dc65688aad151e2ae216dc60901661c0c2da86d1106e32fc623865f03960b6c93a919f0a1e13640ad910303363e9c0dd80f304de1f6c3b888631716484465585d690c707a446d477195a612969d28a6285b7311c38180b3039632fc41b83bd023203e4045829f82ca467a0e5d1b7233e1a8c01884d70a16056c0cd82db029105f63078cbf0e0620dc9da8603270602cc2da85650da2197c0be81cb198e0b94857825904de0a7c8138002853f320c66c8c691d2a0fb410f8d76846325e40f289d4839702cc2ef85c1236e49c20becab90aaa2b0a059c4a5053e32fc38185b50aca02cc0be8cc70396052c48180650da220dc2ce87710c2209bc1188615020a1034a8c8ecf18be398c72f8e69193211bc5b14771839606d40db877121cd129638185b5197e02cc66389030da220dc32f80650c2209bc11886152a323b3c6a7429f997e1c0c2da8565016605f466381cb0296240c03286d1106e0a7c3b880650b3a18441188615020a1034a8c8ecf094a315c79a8e5a8ee31c0c2da8cbf0166331c48186d108e90a7e0a583e50b3a14a43c78ff91d36506414f84758cbe09ba14fc6110c2a3b3c724815b1b7902ce0e581b5035e052c38185b5197e240c03285650da220dc2ce8611016618542088c7502ca197c1378ecf1c8e393c7228f331c9902ce0da8065091602cc418884901c20a4c6e540b39e8202cc30a9087003600a443381290e51072e65f8703106e16d448184750c82049403285650da21dc414f88310cbe09bc6e586150c16101c0798293232e210486881b1060a072c7da429f8e0616d42b28cbf106e240c23a87711e82197c0598611024a01942ce8615080e3b3c00187291a8635046a68d511842352c6a3808f204e218c4ea830506aa03ac750829f1a8a02dc3c347718c82184409280650da2185420880f91b023fec32f801d004209bc6f384311d9e34b43948d511a9614b45764475997e1c0c2da856502fa331c41b8125120601941f286d10b3a197c308826f0c2a3d640828ecf1a9235046a68d511842352c23a80eb0ee25062481c65f0e0616d42b286d1106e32fc30891b90cc207dc30a94b31b9618747169087045a1eec199830518323d3419e89029e9b2c049b28a749e6b32645b14f3387d2507c3bb876d0a513b8e2a0943282371a14343811a996b15a465a4ed9803e51a2768c3f907e23bfa767d2fb1c753ad69a289249c7726740f289f69adb08141644d29840a0a849cb4487890e04d267dc3231965320e7998c4fa93a0fe41f68c568507313c71d83f11c81096607c8cec84770e7430786110c0608ec3f58ad9274a299a11dc39d0c22180c3f586110c1e2ab42b187050d1e08ec362862f139a0acca1f8cfa8477158c0c49203014a2b0c4e6830f1071071611d86110d1e0714141865d240e09642d891288fd71adc19e8c82850708ec0e287eb043a1a0c344839d0c22180c1e382831a5219b438190c89a5318740058dca99f73e4430e9260994f299c561886b15b10a0e3448d6c838b087411d86110c060f1c0668485038a0a0a641c69715ad0a0e344909f194d08ee04e8389086216fc06f80cd01ba40448b583890862033410e85bf013a037480880df04760aec66893b4843b027414185db043a3f2c221c43101be0334221421d8c1e087417e84870389087611e82830bba0e743088603078e04d410e90c719061fae32f8253240d087609a823d050617741ce86110c060f1c15a8d29043a3b3c76a8ed11132338c6c08cfa843b08742bf87ea9a530ad409a823d0bba18447a68c839132321410e48999d9e39ec7688c831d6a00f413a83eb044650e2243c30103660bf2221c0dd1a51071630887051b4a0acc187861d254648040e2906c85070e7430786110c060f1c08b93e51baa3cd4066848719da38742218cdb05fa2fec7718ed91cf63b446418cfb20c603a41f7828288874f941ce860f0c2237540668ced1066045c301861b08864ed2284c30112d6409c44c4443a8be0f1c22184ed212d110e6ea8f3506f6517c1c684cd019a) (ReplayFast.packedGroup 6 0x31dc0e99148802b030c07c8c631d0a00540808e8300be39f407a8edb0e161bc207ac05f1cfa068c06280cd002a032c4288e7301f2318c742877102023a0c7138c070e2e1c84120877d0f1a39b48858e890c3a3a2c740405f8346031406680150196214473980f918c61dc407a805f180d071e2338e8081eb068c06280cd002a032c42880f918c604047418bc11db6355c08485030a0213ec1be8c3901ea39fa0d1c0c5019a005406588511ce603e4631808f00ba15cc3b881011d06038c2198437087a3a0473e837b28be3b8c6fa81a31d1211b413c81c71c4e1c5c3ce879f0c7218dc0c79338838f03e463180c51782052c76d8d5700aa071c08480c6834710cc00a81011d0610dc740843d1cfa0dec7718df528be14f4a7f8bc10c3a1864736868b0dc6068a0e3c0c9018a0154084886483472f041838e7b06a24022088c1011d06038c3aa878b204a39aa07ace731c4603d482f912c8123177463b401582023a0c74380150b3e3a1202fc23d048e09047118e6d00ae482200ace8700be39fc0798ceb01f203fc00a87231d01005607c8c6301fe39cc04881011d0611ac3b880e3002a126c3c487250b6e1eb200ac0ff1ce603e4631808f00c60404741846b0ee2038c06680c9018a2f04219843d0c3a186473e8e6d06f6375413980150eb640a43ae90330e5e359c71380f5032236fc0a580571bea04444324015848209cc0318233223e071c00a8e23156247ac76b8191032a37d40888dbe81233a24151808f00c60404741846b0ee2038c13c8b650f0e1e7c05b8091032a39ec21d8df481eb318c63b8deb1c45017e743805f01ea3a04151827904e612bc74440f582023a0c23580f50f121dfc0d182a381fe39ca0d1c1011d0609dc13c8e7b1d121ebc8ff852b0a5a068c6fa40f58ee2040474180e3093610dc67580f51fca39ca02fc05f018703cc675405f82023a0c743846b0ee2038c04782a31b7e017c0ca80c28547023c0808e831d0e11ac07180cd0196031407c902d18c639cc02e87b7012202dc6fa82a31cf51ede3b881011d06038c3c3849b16ca10f474487af820a39f2391cc63007239cc0808e8308d61dc40658437102a383c11e824118ee45ac73640c38f3e030c3c3852b093610cc21b87228ee304047418e8507f203e463147239e823a02389c1051cfd1bc62808e7e8c77301c2dbc241095f1874736443b9b7e0a8e088917a84870cd407040bb8a9e0a8c21d8e11001e02ec87d82431c1a0a8c21d8e11001e02ec91686091d5110ee1518e1708761ebc34e83230db64ab496d86310e2510ee2a78a7725b50a8e2578e110a9e0a8c87d843b017512be2a782a321f602ec982833d0f5d10eea768e0c8547090c1518ea91c1a10ec9168e1088770a8c75491e50c1e02ea151c2a308760c3c2578c9d0f5d12be2578e110c0a0cf405d44af95f64ab496d86c303d6383440e85d1071a16dc3db42a398e2090e0058afa815b02b454e824323422952121c243062602b41a48a9c8487090c8448b46848702b49d28a9c84071c0c0058d3a815b02b452a84af168e0c8c34e824305462684347830f047a18ec597907916763e8436d82c528fa15dc101463b815a295412182a3095e2d1c34787d10aaa2cec7728b1a895f1c14121830f095e2c6c43e94891a362cba257c55506d22cba151c2a3165e02b452a816f095e41245a344af895e090c159863f0de112be1518b2f02de02b452a8b3b0fa2216c5a342a384860a8c1ea8b1a8547090c5a088a303de2a3c57e4243848612bc57e82a3167602b452a88a30c7623045a3463b8fa21da4597453f8aba0622257c9fb0c5e0a8c8d48b3a848712bc5a08b1b05462cec2ae89fb048635a457e424385462cec0568a55114623045a3869d0a6a2cbc2ba82430826345a29ac5bf0ad210a426a8ffe895f0a8c59d855d100e27ea1d3cf050ba90a8e1519203165d0a8e4fd93d51fd205a457e901725fd02b60568afd054627ec31790170d890a8e05682a305e626cc4eb8134854702b480b8afd030a05a40b78b2f07aa2c6c9ea8b3b124202f69e88d7b112102b6056830f017a2cbc382887d0aaa2c6a05ec0ad114607ba056c0ad168227ec31680bd045a0c340b4816f12c62cba05ecac9165e0a8c3a080bd085205a429f86870cfe189418583131fe502b6451868f0b7e12bc9bb83a727ca02b47d28b2f1e2605bc53443a791460e341da83a7163618ec4e28b2e895f0b8439186d1095e08b4186816902de2cbc21490ea895f16fc45182d5017a104c597855702de3a9c29a8b1b098612ba391c2e10b7e1a3c45187230ee208b416a80bd08262cbc0b78ea70a6a2c6c261856f095f14448108e33095d1dc6347830d02de2cbc38280ae8e4715742ab8b3b20f22cba2dac4cd14e22092272ccf309c9122e07c87f2863b0c7449e43bf8a0e143c26c91028683183c10941cb8d3e1a6c52c41b997f63eb47688d8c805b00b40dc80b30c7e18f43f5402d8e0602cc65f81b900ca20dc3b88cbf0e0616d40dc80b300ca15fc41b802d208615947a083410bde122c56386b3039630648b785251f3e23e49bd8a2286831acc28c916f0397421c1998304805b006c01683bf236e410a0dcc0b302fa06e46238703197e20dc2da857f03961b4439183411545072e0e587718bba0ef21a0c7030b6a02cc0be81b90da220dc65f83410e47)))) (q (q (ReplayFast.packedGroup 6 0x9347c5930e849b011c75b8e8503a602dc73e823318c60fdc02f8213261a00540a19379033a2234840833e83a702dc73e8e850466318c1fb805f0426011c75b89d1007a4c3401281d305822adc0a18fb326f21ffc1958ba3242e374c6df942f1bea20fc6208c771fc1074e007896b03d2272c711405f808e3adc74281d300be20ec00a87ab1fa6388c1268cea80bf02dc73e8e850466318c1fb80471d6e4c34012823d00be4c4414285df1c0a2e8c14b8cea850b3a140238eb7261a2f0490b8af7021a2adc7029295261e3e2c98b405f816e39f4742823318c60fdc01e80471d6e4c3401282b31ce6054c0758dbf1b0a01e402f87171bee37d20e9c0bb0d89060e65d8c62816f02dc02395188123185c335809082ef49446fa40f59c4e2e8c67540b7816e39fc02380250212042c7c48dbf1bea448c7b38e85050a1c7401283f11c62389c741845519d502de02a804717823704a8c810d016e16f493740b786f2377202fc10b14dd011e01284df00be3a0c7428177008e36fc0e982df18c602dc293878f0eda1ce438e91231c4e060a05bc0b71cfe03d41bc84ed00be3a0c16f8c6301da3a140bb80471b7e074c01280151782167c743819f203a37d48918f670e3a389ca378ceb1c46025c27f8def037903d616f8c6300be3a0c0238dbf004a39f487e94bd0e2e1ce407a42df82ee08ce00a8cba83a700541f983f91cfa318c02a8086808f05dc742805f1d0600540e983f307f239f463184eb09da055402341d39d0a017c74180b71cfe05dc01285011d0e167c0a988f0816f3a1402f8e83002a02dc0e9859f1d0e067c0a981bc816f02dc02f8e8302ee36fc11982859ed6318a119c0251c623d9c07ad123209637d205bc05f1d0611a41e48177004a005468f80b71b7e143c2ca859101c209c47b58c6301da1f3c07a40b7816e43f20e9ce8500be3a0c1f6817709be0094478852702aa1db47188c6282ef017c1198e7f1aea0f947428e8309be009400a83cb19d605dc73e83a1081a318c71881d31ece1db474085270b3e3a1c0cf8ee3037a37d40a991231b7d05de7358041087a05da119cd7507ca3a0c26f8025002a101c1ff8c631cfa43f401e94bd1e820f2c38c8e8118321d14142405f802a017c1199131270a423a119c23305be3a041f28e7d06e6137c0128ce921b233ac020843907321dac3b78ff90e4250647138e7f080a318a16fce8500be005423d84c1046643f49d78f4109de43646758e7f07ca39f4012840f0cba318c7448e2708ee1c5c7fc8e2e8467102402f8015198a39fc7428055004a4cbc67f8ab51d02490467581d3010e318a02fc015178210cc02f805b046639fc23e881708aa0eac02a84eb076a33ac7b6887d001644d40438e23004a318c3358e7318ee0a8e1238180850b0dcc1cc4241a24637d2119ce85004a205c22a83ab088e33ac7408f6b18c6074e1f881a386ee11bc3f38e2680bf15bc3658bc12251009600a814b004a318c76d819b037a00946318edb1aae052c0848a8c804b0094741840f00bd05fe0928121021e13ba012c025029644240128d57208e01341e78c6302fe052c00a81a3033644f47a88707037905fe01280151782355c0a583cf208e116411991e6804b00940bf81a39db6318a012c0251cfa052c00a91e8832310dc7a1417f9aae009473e80b780aa3dfa047d1b90fdd00960a58015004a0f941fa808b18c50096675814b0322068c047802503a5023e061843d01d2023c11e95230925023e0a580251cf6030c631805d087a03a495f849d0f0e09040d880c301d2023c248880f05463a24142879f016e064c0c78e871b7e37d42c1817e8547220c01642418296318c84e823383363b6a0e9ce7b0132026c6fa83071cd9068e0c88c631ce633ac0d1843d0e4e1e043c587ad1d5e09047448e6d0c3a3e0c74041a398c6052c8198e0918ee355c02981211aae042476d4191832233aa02fc14b00bd06460a580150116101c742870b1cfd030e236846b1d12220c743405f811600566ab80c9019603344208ceb01f2318c01c80c300be3a1c00a86830d121dc40808e83018a2f04086904b1bea06440d1823303a630e41b781fb03ea17342ee823d1cfa10f4249872b073508ce06480cb019a2104675808f01f2318c01c80ff1ce60404741805f1d0e11ac3b88c771c46382474882470e3209e413987251d1239b466a861d1d01068e07f8e730192032c066884119d603e4631877102023a0c029805518ee388c73e8e09048e417c24940c380be005434481011d06030c2a386d10ad2068c6758d5701f203fc739823300a6015463b8e2304de39f4123843d125908ce00a80c31aae043402f8d870251068e02f80150186361c6ab810d1745030e00a80c92a19017e0808e8300be39f406180f918c652f438b8ff90e721df47358e7f0a0236fc8918df51aae0446825852b0a8247fc74040f5a03a37d2061c0f900be39f40808e8318c6030c73f80cd0192032c4208ceb087a0442061c5011db5017e0808e8300be11b423487131d11017e02f801501f2318c0618edb05be3f9c6ab40c380be318c00a8771019a0324065884119d6389c38b8739018636fc8918a9f1be9030e00a82df0226342c0da81b3083d017e06680cb018a39ec0798ceb01f22144739827700be063c6fa8c431aad017e6318039011e00543b880e320fa) (q (ReplayFast.packedGroup 6 0xafc8b2802c82670cec7e1889881db16fc09485df0c06333409984ad097e19749038f4505c603b410e9393109d03b6347856510724f540768f871c664952099c5bf0252177c099856504ae03b471941338b7e1c0c9eb81b10b7e04a42ef8603199a1eeca738343043a0bbc7a241298c221c0c30185bf29ce04a483d93d7026610b43d2825f1bfa161c64988e08267177409488330d1e4ed430d800b074616ac09488330bba4ed430d800b0b7e184477a87bb0c1e0b94301919720f64004099865f23e20acc7a28dd501ba387c10e823b25060c147f7413382521774381907b022e05f433641298c2207649ea8f890b65048e35893ca822325ac4c287e31121043ea38892703d6251a086d2c9133e07944fc402595be0092085c4f70b8d03d60f38a4281db1a3c62640c3866a335c6be40b7840a0002042cdc90f9638342c0918080bf15b4943405b80b603b4586405b816e2acc02d808514f6182458780c300be25fc19a805b0d4a21bc728831311363b2c7d586ea8187016c559808514f618245878b130fe22b749b2925b045a05a40b787411605021602d8fa700bf25fc02f89db00b628cc07a830f01864ecc0768b0d03d20acc042826704de513c30a80011566337c17c8c4b00ea241a07ac05b0c1229ec519897f28222c3a076c60f00b5030e304805a810b02147d3805a810b25fc51993b3010a241c05b8ab300ea08a205bc61500b5021651993b32442016c17c800080b72c4402d8f9f1465016e588805b067a18fc589405b9622021453d93a5162602dc11694a700b502de0428a7b274a2c4c309933c810b2c44282833d1625017e11e805f0c12183c9708b0e80bf2c44a4f8b0d0c06016e8f28b0e808f0fdc1fc8e391e7638fa012c8cd03ca22e200ac6970395004e4c38c8d147500462d7938480130dec8e68f408003355c0048001002232bc00a8dbf0212002473e8e850246318c1fb8012802300546df80091cfa3a14000859d004a1c743b68caf0246318c1fb8529001200546df8001002239fc65785010212485c65f8064802b004473f8bc1002a00c4086810f008e3a0c23e84030be5011e0888c63002a042c6fa80091cfa009473794bc802b002473e8e85002a011c1f283f70305011e6218df51d0a00042ce8025002a448c3a18f670f2a1c7429384df0186004e01280f4802300040088009195d00460098ceb0022011c6df4011825a00540098ceb1fa60f240048e7d000200945e0850f0b02162c00580110b5237d40e98e828027004c0008009013e3b7a009c015079633ac0098e830792000402f8dbf00b616bc042405f80263a0c74280091cfa0fa400080250246318c71387171ff2507c2d78e8680b73a140048e7d07d200042ce802519ee1ddc7b3876d224614a46fa80650216485a009ce85001239f41f480010b3a11a405b80e91a26126a004c0131d06002473f8e850816318c1f880131d06102c6318d3919d601540128e270e2e1c7439c876d00b6137c0948109021609046df405b9d0a00042ce80250a4d004e0048e7f1d0a009400a83ed00261e2c819805f1d02016c6758e2701871c54631405b889e0f2a009c0091cfe016c0618e8507da11a402a80010b3a00940888c6301da004c24d8ceb0866389c1e2871d0eda177403285288223005438a40c39d0a0fb4234837b25123a0402f878b0186057c63140c38002167407680130266126a02fce8507da53e202dce7f1d0a0fb423480010b3a005402f837b00b63a0470e8ceb01d2064202fc4eb09be39fc74283ed08d200042ce80250a4e1e3c3c88ff90f16506474092310b021214a198de9086633ac074849a8013002463184011ed5002600080091d0612d479d8055062d00260048ceb00723a14000859d004a017c21984371d023d045b1846b0b023a1a02fc0251d0a0fe471387210f1a0394000859d093611b42338e891d02027431d80c31ce500267428025002a0f2c69c844f08663a0c740846700be318c07683f900261e2c3c490330efe002403c405f80aa00542008086802734e4741801507963a14000859d01da0fe4219844f038e126a000c0130002005402f844b0795017e0888c630002103c02f411199d6044473e805f0002100c73f837107ca009471387171ff219747e68e88808f04245d14013802a05dc3d38c631d02000402f83e5004a100c73f8013009a011c7a881779d02000402f83e5004a00546df8403081e39fc63181a3283233ac3bb83cb1ece10cc89181950e750446000840900bd004e0d18cea8003044473e8e8300be011c0098dbf000211a41ff8e7e802701547a84001822239f402a8047002639fc000818d02ed04ce21b8cea8027044473e83ff00bd00067428e8300be0f94012800100261c5c3a78ef718c5004e7fc8739079a004c09940098012106a0cacdf50a56412a088ce8302223a1c2358e850b3e009400a82331b7e09340ca8df52096066429581bd0af2057c3cb8c63206652f2126ce83046636fc02f80252246074c7b38e7f0e3a52f42038c62846700540a9819b037904463a7801500be0e341198dbf1d06009463194bd0e2e1ce43be8111048108ce3d394d083a7206c73540b7802a10cc21e83cb19d5017e0238e851d6e02dc73e823318c60fdc02f884310a61454425405f9d0a011c75b80b71cfa08cc63183f700be084c98b81d32622) (ReplayFast.packedGroup 6 0x31b46b581ff1ab6308c1fb8d62874f2fb42ec8a6a872f157c0f4862b072e0e9a241c4d509064eda164c69f258e0b242f384c3025a3f12270cd61000635746718d5a89a3442489c826e895f46dc6b59260895b042442f9368894b09bc0248cc888ef11dc05b44a3a44e455224ecf1b1e46178c74e449b9b12319c1fb83f11d1d124e2a784ef017511de65e922906d911b632480e10dda0a2c3364467984a208479644579a423da411282231a7d11366978c1f044634c2221c895191510f62668798885b3d64449905287970e4c272410b99f203bc0738c1a812f025c5d1810b07950c0e16983028487368466b824284f707bc13d842d0dfe1734304806b03ee2b7c99b90fb087a320c33584b5118a32dc1de839118aa321c72c443d919e17341e38c451cca0c8447e910e885b15b42b585651d9a231c4e288c884f709ec20fc56b15c109ee03581ef03d2173413d841f077a3b3409286091a8e459c3308d9518560fe41f88d931ad6363a20fc06b083e237c1a88175121a21ac482441f83d20e4c2eb85d30d863c12172c561051909ee0f7806b03d21a3418788391eae017c766828d04f623e2146cf0505b107be14688f503de0a5c30191e511e50a3617281ef83de230c31681eb0d8a175c40185630aae0e3447688eb0cae23ba0f7c5cd042623dc0f7833d11e907be20f88dd061e44142a786c50c5623ac14681ef11da1554477441f8b9a084c9d288f68837030408b44058c56156c36244018a42146c02d406b87ae01ac2a78ae108010f5e45e83d723ca22ea200cd0300d50f5e45e806b0d86100445c83d7117e50f40f1806b00ca328c51343d7917a01ac3618401117250f40f1806500d622f41eb88b30b8a163c51343d780d6137c2af8553017622c47f488b480d701ac202840111720f5c57388b10c5618242e788ba87af0f5c035c8bd080222e4202806b1161103681a86c91f71101620288bd081a1b1c36486cb067a475c45f440d880a22f420688ad080222e4a4f88ab083622dc3fe8d251165106e20088b9001e527c45587b5274a22fa202c68d080a22dc2b685970802107c45c4405880a103445f93a51159101630a83d7025e1014459440d881a22f4380841b117e1a8421688ab061e36d443e88b5058e22ca21dc615025d10b620088071171106e20088b90836107e40388aa8837103445e8db5116a0c3ca54805f11660d3c45b440d881a0cf445f440d880222e4205c505001d101620088b906d222d426284e0880300b430788bd080210146eb8103025e045c8348f81081622fc19e88bc881716fc51744058d7622f2200c8bd11661ff445b43d787ae063445843d78c1e22e430488bb0c2a0f363f8812e8757047c08e8f9d10aa13d21cdd1a311810e663168f20870b034c251437d89a20f5a1b8c5c5146d0dbe17b8b7883df1f840f742eb8cfe0baa1acd4f720210d46388860c8023040400840058c9e001218ec2011ae10c5e14c8456860f32bc6dd42eb8cf20baa17ac56109cd04e609c902285df469c46c42df87ca3d6a163c4c50f3505c63648cee825f04bc4a78171274a25b2097c2c712ca0b7c7d3893d005a182414b89690b720bbc0978cab0ba104be0b8896d025e3884116947c85df00b414b862d0c5624ac32c895e858f0b7c097855d0a7e027c3078cdb052e201c495412f825e05c61a082de825f25b416f8171025e0b1c49e822f129e1a74191947d0db608b43188df8858f0b7c17a93a5129d04be16f834112da0bbc163812e85df0b7c20b8960858f0b7c37e86a50d8104be36a82df127a04bc189831d129e04d40b8c60f03ed04be34e84df05be1f5c17788af22ce049416282c7184e05c4097923d112218244b2803d12d23e842bb91db04125552177c2df045e48e44a742e58c1e0a5a16fc96b05be25b4109860323ca25a216fc33d12d50b6e01d85ad1f190afe51082970c1e0cf450f429795a6129414b8fa7052e2b4c50d896719f61824567429795a60cf45684285a6c2292a12bc5dd14c2336a12ad04318da31fc1e382da849b368400586f70c7e39442cc845710921baa120c65d08c508ee34786f70c7e0ee49828f451c7a1134050916d27c908ce2df93a30712110a10ec5bf00420eec9328dcf27ca45ac32a80df0861079e1dc822d0c260e720ecc6a9288d074e15f87f481fb37fc045940301f9072e26685dd09dd071e0f482a1045507161c8862b03d2175a0d8c3051e21068e97c86c4832b24740f488bc8323408408b412b823213e4095418d8ade2b820c1c56b196d05fe1d8856b10b2014c0bf417d92262c2428d8ac282ef0e3c44841339ad63cec1c285de825317042ef402d8e0600b425a81290cda15b434786d329ce0ccc4704129825200b42b6868f06d616fc38184b527ae3e4a094c68f005a15b438186d30b7e0954a1b40ed8ac635a2016c5bf0d1e1c0c30186110252177c66680ed0d622af401692071e8a45b41e3942b14225244667868b109e0712016c6110c061a3c32e81331fba002c1d185ab005904ce2df81290c86190430887bb0c0603b455e8dc50d62177c66694e70d1e04cca48861d0862333c345838901c207141ac9390826716fc2ef94e727460e2c7d240ed8b7e04a42ef8603199a1eec30786110d1e03b447082fd067620e410e86271e8a4e8c8b6865d047a05dc2bf813282ef1974301868f1bba))) (q (ReplayFast.packedGroup 6 0x14340a382cf10223462152c02901ae006c15e82bb0d0e1ac400585671bca349c4138d1125ca0034424826e81af00a415d82bd0016035c4188035065e0de4a4687df054a06fa1a6c6b1099a4e3c20642a580520aec15e800b01ae20c401a832f10ee0a946d78fa70f890cbe01482bb0016035c41884d281af00a434394f701ad0a961d0905281af00a415d82bd01ae382c0fd40d780520aec269402981ae0a9401483078fbe06fa06bc02919a216fc2e586b100161334348814320a60dc411d83b303f620c406b42a5805233442df85cb20a649b40149053099a1ac4005869110620a9411d83b301ad0a967d3884519a216fc30b4029854a1ac466885cb0b9200a42df800b099a1a440478831182e035c17ccd9b037d0a9601486b119a216fc15242cda4062b0a152c00b099a1a44047883101ae013466d402999a216fc2e588450d62002c0a2823300520a94358832f060d00a666885bf00510a961788e1906ad00a60a28031005200bc26682a504761374399861503610a960a282bd00620074014802f099a1a44358942714d6464420e41b1828a0af401786b10362547a119c23b04661364018801d00520a9479894530d2215bc4e18da2854b1a3c119801d028a1ac46c294648477051435883ff284d08ce01780290062305c0a286b1284e0ffc6e28e34834306841048da106d23754a0942098342539c10493e506d216fc7ae80a104a608ca104d4e70202090a0d0c50511c208ea0c1c0f10821027e04f8b08818b032406580c5056e036e25580a0813f244c28b8b24810b2e0c36940419e5a30ca01fd44f2452099a00bc03f0c1e466c17c80411f4e027c65880850c12036c4c189810f7a32c48cd8fa7128226044c185b90fba1f6435182f900d60d1411e800b1b6a25f496382c906ea132c10382090c2a04bc1ca82b3002e017c3b38401054a35e206dc609010a466c17c806b00823e9c04f80db001636d40c1898b0f7e017c4c94183872610ea06dc615233607dc17c806b1f4e1a34097851b0726353c4a38fbf131615a465a834d082a0432042cfa723360be4020809f00d602146ca80db0a3610ea06dccb1130239d4497800b00be100421d4085a3360be40208fa7013e32c41c68609010a060c06d8983130216e473a892f2526174c22c87c681b70be403589c501b5060e0d0896281b7262c73a89311122002c28b805f13110216304919b05f21a8c1c680411f4e027c658808506f20ffc1f193a9197e3dba042c2cd0a1a021426184d509ce480c4be409f8d461a34092843d099a35d437383b7013e17aca324041a3360be403581830082148421d40418c12183c8cd86a305f23e9c0208615013d0106351861500820ef42a18d948083027c82980db0116514c8608040813f027c21e41838c1e115c0c183cd12e5060e30a8701030637244b7887b1301115e8cd82f900d6137c092860f0c2a04bc1de854313810f36304860f0c2a26541e6899281b713349ad80db0a1900fe304803e88a70f0c028826e88730e4c14643a7999209ba166c1a11726143a01fc615007d0b0e2ee805718d607da06dc11301b5076e34f8d6c808301044ae40db89b200c400e83a720a5022e26690530a1a1b8428540899e4e076c10c403fa3360be47d3868d007e086410d802f0066032c06d80df02920f8c166850e807f1a8c8cd82f91f4e1a34045803f011210e4229935b0a1a044c161445389b23e9c8cd910323360be4346850f01e60b3221ccfa723360be4351843d266e126a044d19b06ca02221dfc2b303ed02267d3919b05f21a8c99b868d01121a8c8cd82f91f4e1a341df82cd86c23cfa161c7f926b5022621e8457019202240a484d902261fe2044c4570006143434484cd05860b3404481ee859b119c0808223185630b4619870b18610b0e2ee916281130404436403f8d46466c17c8fa7013e022401f409f83fe04941f193a9099a23fa01fc6a3007e3e9c8cd809f058600c425742c3a3363e9c881409f85f21a3404f814901ba039e3d183e2813f00c47d44041803a00849be8148807f00fc829808b00c21c048cd8fa70d1a027c1aa836518fa115c2338277044630cc60e82c3032601040278d07158e438c6da856d0802286450a87bf142d01061e38c2f1856000c073804108720b347e58d6b08ba30c41f98a12859b08f43a582cd08e630c432e8c36813f00fc1e3808b23360be47d3836508ae027c2298d6b0c1e198204fc09f009e341c0c4854f2525114e394845d11a900fe351919b05f23e9c3468e6506f2034c06e848908a600fc0a4850b099a106424dc36508ad00fe26c850b022600fc91244539db2015420e408b8d46466c17c868d0116126c79d837908a612b4a314453a3360be4a018fa71846358c6b083f908a5126e8cd82f928061a8c7d3843d1846358c6ae83f108a707bc0a68d1d06ca440c22b85dd2449022e351919b05f23e9c0458453093607bc21e8c231ac613840a68d1d03360efc0808e24887b10f409244e18d46466c17c8fa70d1a356c6b18d611aba1c2c0018361077e03cc79f4453aa0237fc44991671dc2355400184e1048e34fa045c4e50113022c04480cd08a513961e384e503de13ac6b583e3275203742778125224a511a277cd5b1846358c6b08d5f1aca05342cf8d1d1e0606842968d2e89d700c40ff8c231ac605348818d1c89cb) (q (ReplayFast.packedGroup 6 0x79c109424f849e0b740f391e51651093e553800e841f083c35b41f9849e084c6ba81f90c164794583424f8c22087630191e51581080e1018b33043a18545624203840627b4127949f1659093e10e8ac50d6e1a5c3038b308407080c596825516161ff41274255843a025c562420384063e7c585800d1489087610e82550d762cca131c20503d208a210ec2551666146428f8b0b164e32bc1c6821d001e39d400689ec84ab26443078b2d04062c2c0e2818d15dd093e0168b26843b00b459642118c3a1172101c4df04063c3c4c8861508722b12101cb3303f31ff445441e385ae3032069c0d31645076623f9082832b2d143888b3682ef2e3c5a5814d16f505d60ba891d032a245c0ec8405120105d63088195122e076448081ef02ea239c0f181f9061e0acc135822d02ee0c320fcc9010ab635a446841e383de0764480819502ea239c05a8d1502ef05bc48983d512164c340bb41d983b223441eb81e3085251dc056922d0a6a24720f1c8d1032a245c489855103f23ad40f1890b0d8a18b448e816f0b7e14cc8108413274507e60ba839b11cd078e0ca8917069e24920ecc195122e05d447387050f920c3c42e858510fa244c492834f121506560ba88e70f9200b448e81d90ada12d40ca83d703ba234415983ac83bb18b491680ad27a618f4116824f24010656016819483b300b448e89010c560f5c0f492a1015a182c83f81ee82eb0764492863f03ba05d48e3891283bb0c4c99e831483b305d4435891283ab0ed432b417582ea0da44924175917a0c6c1a388d103aa24041a28175037d07561a281d50c56247401681be83ab0c6c1a388d10d8a157c0ea8691121507562ad8203122d074e661883e83a3111c1e38c84837321f4032418383ba4f0a0bdc1ab1141055603281e30cde1f0457f40198566480400c8da482931a449868bf082370cac53c410ba5da10a438440d7906a003406b8fe70216133404b81130a1e4bbc27681c107a63d8a085c09701ae3dac085802b001a13346578dad037e047c0b090fd092605240078297023645bc60c851f15e105268038155029221ec579415590f62c020a4c1490aea4dac1178a428293052443d8a2c829342a443d8a7482373d0464281550a1e3dd4043411386f24bb206bc7df012e1334829811b01ae070409e40d78fbe070400682fd20a6025ca2984cd001a042c3ef811b02f6052486084251b5a33f46f9902d01ae044c535417b81ba066c09ec50f1ef2142a08dc19f21de00ac3ef859b0912003454a90411942025c8299385099a13c4a7f811b0782015c02580650372194208dc37f0c41042e1e7810a82270de468c86508217331c829402b8d22003413180238d2200340e9810b012e002c37d8a2910fa522421885fb0046087430b40238d2200340e98a2900161beca44887d086244fc08d800b004618a437d887d291200ac5148431006a04f42fc84cd0d224874acc811303b104f61588f4503f609bc07b80a08237002c011862902161aa400687470bfd008e00d802282171a44006801704c5035e005802124be326a067c2b31b95025e0058691012e3c5c08580cf07660e846ba8567027a046c06b8034827b025c0678d751491046e01780cf07620ecc0fd410b819e0ecc1d8800b0215034e835826e812f002c12f8097037d033e3089053019e025c7be40cf812e32bc0df82b3001635d482983cf04dd025e04b90fd20a635d4005802b0c2220644438c9b07b20df499380cf055a0ad4424814103f2143a067c09720a635d487e802b0c22002c40c888719364c9c1ec8ce9019e18741358dd921b2060a067c0970c2233a436484cd1826002c75983a6805700cc06b40238056539c011409782f6159c2b5800d012e033c06994f72346166c33f880b288d025e1d084cd182635d40bd856701ae00d409e84ed0ad6025c006869103823754131811b0c42378c7c7411b9eaa544c08d40d78b96035a0bdc3a10762002c34886d3103237bc32d8a02821700ac0114097874213346098d7500161a446638097206a0dac08e87e504d609bc0e88034812f06cc0d68d75198e0e841d884cd1826002c2b384ed021620c404b410b83f6075406bc2370089025e005894d241a03840bd803507b604f49f8850c811f0acc7c8405580aa00a61198120804707ec418400d80520aec15e800d01ae008c04e803507025234090402380521a1c15d82bd001a035c2668627013600d4011837929160482011c0d700520aec15e86870c4e026c01a822d0c4218c400682110d620b042668691195e0e2c99383df054a052c0a19483075605c42b9921d0e36025c129825b011e36e4104865d05ce4cd417993cf03160b346368c7f04ea042c1978f4d0afa09547f18022865f207c35d91e50a3e2cf2166c7eb194d023e358808e812f0a9401486870c4e026c06b82bb057a00d4358800d0756520c6578621001618fc650809708e90a9601482bd001a035c09042118422189c04d803509ee07fa108c09d084d035e0068053009a047c6cd8cdb037d003601482bd05761a1c358800b01ae08446f2882729124b94006929884230a9401480d70d0e13341088f4120a60ecca3b9000854b035c152805720a50a9606b82a500a2414a022c623008a189a152c4cd01ae08440148065054a0d34005894d04de414c00d86b1099a0ecc02582cd0a5e) (ReplayFast.packedGroup 6 0xc3c34786d3019e121c02041ef8a3e144c584419d986e30a436b8c34819f1c14347830f0da600649308611037200b47a28fd11e490066307819d03720064149802d000e0d54067419d837200641498135033a0d0a0ccccdf19b5033e18087e1090e378c0d6822680330acc7c8830f056609ac382868f0da6114416a40078c221c14347830f015e033c0cc80190e0a1a3c18786d307aa183c15987e1005a19044538125000d0066347801903de0b2c66941ef833213540dc80191d461c14347830f0da60c5c761861d0a990666382830f0d1e00b493086d3020201067928f4480331c14187868f015e00b4047861100320a4c67f926080331844382830f0d1e02bc0478135056600b40f79201003216540cc861d29e50066159802d07aa1c14187868f015e04d430881ef011e180c8cb860f0da60d1411e82430b2214e400c884101c6121c0d980f90b7e336c16182c1261a049463082cf008231b47bd8c7f18760a0415487650e7a36c469e4041824a0102121c2b3005a1c14187868f015e04d430881ef2402183c26a808f0fc2089c243861d1a022092113c35d273e03820f7d32f0202004489893e3037906e61b487e10c5200ac016868f1ee61f542b841afa056339a039c1b90c1e29f41218a7f00e628140078a81035e254434f88051f3506be1218a7f03de2542039c00515021bf403981af0e7d01ce03981b99502090c8f28a7e80e706e40168a7d12a2090c1c082ad267629fc502820503d21a7c11e85b9105a07bc1318a8300e6089c7cd84b304f20ca431982bc855b185499b88df12a2297403a802d14fa090c53f85b903d20e24156839507d20b621cac02d18ae128c61642ad805a0f1c1ca866106f20ab21cac70307c635ac6fd80dd1be219b21c4c02d18ba128c61942ad86420ab21c0c02d14fa26dc1218a7f245a2542156c9af18a9090e1218609000a2a02121c60314fa003c3048a8083df16e434f8f9b265612ca0dcc61514b906be0a581b91502238c0d7860b1f6229fa0d7c951035e016a0dcc95100b618540d7c64714b90106020812e82e7431ca8185de82530ea40944155a8260e2431f83b90dee1aa41ce81a1286a0a441cd8e7681b7147c02d40058372036c01686b70d2e1aec19e8005168607bc0d781731aea05520b9c4b90d2e22940168b430e0619bc49181550ada421c0da866d0952268c156867113f900160dc80db0e061aec19e860b28ee171431e817304862aec0a1837f072a120c25a8cbf000a0e021cac84d02e618f42e294770e06522c78f8f4107c212d41c0d04f27ae21421bfc4d70702522a121c691099a15ac3ef8d9b13861b7c0ff41af81b606e435d86b70d2e0cf42c58147035e0f4428783dd124507be35b86970d760cf456b8519293e2c7400689fc83731eec06dc0db0a0a036c35d833d03720e5400683a104860dfc48c81ef0a462b321d0c3950d6e1a5c19e83e50c160e8206dc6bb067a036c0dc800d072a040c1d3851f13ea2bd49738d68874f036c1ca86b70d2e0cf41d080db03720e54081800d067a181c56a8aaf1d7235a44e743a18c222b5a1cac1b9001a1aec35b8697067a0e5428f83a10c1627f4a4f8b4287430a5ca4f89ce872b2ce4a4f89f48487225c28f885683731aec35b8697067a1acc98b860b1cc1036e35d86b70d2e0cd40d08cd70372036c02d85190426182c59a888f293e090c25589f1056a028206dccd71b42068419a86bb0d6e1a5c19e85150a3e3b9c3058875072a212406d43958d66512ca4f89de837300340d086b70d2613341be86f7062206e21c5c8010ada12d465f8f8507590dfe179876108350df63488f5f268e3e5427943758d1e377a1a7ceef0e690d36777877886833bbc83e432f9dde1cb2195ceef21790c767778f76862b3bbc38642dd9dde403a166ceef205d0af6777900c8053366c0144283805a185a01fd221007d09f626a83db0b22141a127cb450fa22cda04ac2b3012a1fa493084b11b95011e2e6824f03ee18249798047131a093c023922b1261011e02386d5002e093c9e68ff1278202cc13e86650dea1a8423680fb190509f6023824f002e4f0436a80b304fa0f9437a843f07c600cc0108e01247e38ac18e8c5c84fb011c00b824f0daa02cc1f286f50d421734304865f0cd607dc9e693c11fe211b407d8c4f07c60f1c13e4047849e4bcc023922b05061b5412782bd12624bcc2e681f701660f947a582f7119201d41e58c5d085a276215ec6d501663d2c17b88c90a421eec4f242838daa093c49892f30b9a07dc02385b90166182460a89ad0d3e098c10285e707e238aa023c609002e093c36a80b30b9a2a244f481eb03ee26340e382a100da39040238282851f0a3c91d424f8d42468c127863f1ca206ac95a424f849e0ac66d086a110921bac42486f50d421a34065864b08da3e5c148800b237e09aa127c7bb049d039e6d08b6901ce4e4a127c02b001615c487d41f9802e337205fcfb9002e0bea059c203016607e410986151656185415291a30c1602b431f86f71b420e742cc824f0142327c05f42a5a346031431440bf852a02fa127c885109208764f5922d131d07e63088341158502fe056898f05fa02dc52140b383f202fc10e80b2817f07e430880b38166084c2058b210ffa2c146ba8881017e0192059c02d042612e47ec8589016507e60fc824e84ab))))) (q (q (q (ReplayFast.packedGroup 6 0x85e347869107fa3702108cbe908aa2db2098c03d00762ec2093c211026219f410b8677024e0d941744127826208441a9812702861a440928b82824f085c0988211024e19dc33e82ed06a652b210bc1270cf617dc3fb813104221a3c16b8217077e2eb210bc13105ae085c0a582110d1e1a3410d82b302923b3c1c5851c8437182c093421782621a3410d8143042d086e09385f70cf61fda10bc00502e904c61088365024e182c02f868f026207dc3468691175a3b3c0078f490a322fc2104cbfb001e381a093c20901f6049c09886cd0d1e19dc346867b0cd6342432f861703ee101c28687a7170605747f5830508c614740568ecf2599084e7678b7c84130824108c13101fe19e49e282b8841319e415b820929ee18a2104c68d04121a3c09881f70d22084476792bc842304c434781f7055e08448c38bac842304c4347810d25ba0824098868f004a1a543b942098d1e1a3430b868f026208440fb82091c6e0adc31482af024e0a7434681b70cbe3f5c0568ecf174e534c5de8bb9050a178c2cf8bb317760f6c42842118412049c098866b0d1e1a3434881f705fa549c0008bef175a3b3c087803b044226ec92581f1191242a40864209824e04c433e8d0d216d049e14481310436085c00f802f230e19f43488b83024e34347e4412f846a4f14135405f825e017c108820904823e9c532420980be08443078213274a182456b416b8aea1b72097c2110c12017c50e822714ca09541178ad6815f178423b405f825e017c12a825b052e095c10892a10c561bf4557800b04221a34057887d0881017e12b805f04aa05ac1138829041221820b5c2110c1e0a5c02f8243044e21ec52d405f8422183c14b825704861a34097816b0d8a002c315805f107221ac552416b868a084430782970dfa1a6c12b8243001606fc38d936304221a3440686c50c56284c02f80af1432285c2ba85a51ec20d2c36c816b0699095e108860f04aa090c14b8263025e48b44e785b9068a084436281e903ee1f6c3b186fd26c6269c1a5828104ae354c16c81bf0cba0e3476f856d1e190a0631882110dfa0a74336904f0922271c1a486d70b4909967ed831c84c7089c4da825b052e48b4097425b8c1e084212bc71b0421090e36182110c1e0a5c950812e848318241084227802e084611382970422003c0028210844f0844002821103ce17347cf82be8423089c4e6821100321942108c227139a08445618555001a2ae2113c241143e19440f3802d159608441138ac2848308445618241005a06845658ad900d305bc25d8069061909061088ac3052e18b456442278fa22b62108c227005a2b2c2ae8211139a1b1431785351559089e10889cd052e089c4018ab9100e15742b18acb0f9a2ab2113c211139a0a5c0f588070aba158c5658aad096a0774097421180320844556856310f60a5a108c25510a608267f4842080cf1eec0f88b17044e01cc108820907ca28d44c0868d10e21aa430480e7162a34a44ee82b100cd089e0f88017162d08260f88209162d08460f88b170dea1c6c02d8909130207c458b86470413185410941f183e2079c0f9820923ca2c52104c1e70f7607cc0f887fd23ca2cd20f9c005001d07c60f387bb0c16084c06d86ba8373194c24040db8a32036a041c1b9000e020a0dcc1550105045e34c869726363c1c50e4083854a020a051d2d108a5020e7ea8117014648ec19886a7010617d2051c1171faa028c32286a70df6187c0884117993a3f52088c6fb0dda0a9c44440838b261aa431f927a8083252c11781e71349006602080190bba1844003802d01060ee41ce8253046a028499782090671020e04194e70082183c003801903e207cc3088603005a0444056811714ce29d44ad8aa1092e191c67d88e7141e06e4372857326d6136c84f800d079201cc1c783fa837300349884117822e2c041a48ad917f64c640069316822f1a6c9ee93650c6208b46cc41118c060442041c60f000e00642ed8603005a079c0418111800a3f5a041c0ad15262cfc9b2869b107a4f72020c0830082190c3d9408380321774347808304a6096c0488f45019e199c10640cf9c7a19b2048c65d0421020e00c85db0d1e188c16a865f1e5e11441354041803217742ed86d11f0e099412086228033010400c868f001630f49f2865f0cd23e647a240418032184434785bf27ca408422c844f0a623cbc7a240198016180c00c8611005a001c0df814301221a3c2df93e50da6400404180408123006430886cb0cb619a4137800d1d924f92020c00d18c215c200cc60f000e0bf401686030c2201049f280192a0a337c61e4041a32e17c410d92291d624efa00cc611005a045c307860327ca1dec000828500820e3400c86f7087e02443358c3c812300ac0884041800202b41028091143e28b424b84428033045c016860f25d6180c1428611000e04bc4a5895b2736269485485750b4e208c289800b187a31644c2400780820064003830f005a1a3c78b800d0ae1010615980412402033c89580a90c3a336c2ee845c819f1c14347830f0da600643f080cf0566010490081b9000e00b408d8257026a170c1798de31986434486a81bd23aa2dca067c2b300821904900404185661c1432e8041019e4a8c7a240cf8c2200b483640418cba1c14187868f1c7a3d1200cc01924c2183c01686110e0a) (ReplayFast.packedGroup 6 0x49c363866d0c62009c2b9868f0d9e1a3431f861d04ce3b3c080c81f021901ee03b80f7004e2df45ca814d224652945d04079809a0f94093868f0d2201e40a5814d02ee2e5c2518255048501de09386c70cda18c402683ff01ee1b3422d813b0202049c02694d507ca1a3c34880770f1640cc0a0807900f6052c0bb84a3044905060a080428277013401385730d9a1a3434880bb1d761d4c9694101809a182c33c91970c4d01de093804d29aa0f94347807703ee08f40a08131020201341f2812717be04ec5ee4131809a0f94093813082831b3422d81270d1e1b3c01b803d0e1e0f3c5c3413197b23a7c5e241019d3e2f2409d8bca80ef049ca6a8043044a04c41318101009a0f94112807b0e3e1d9c38b8ffd0e722e6c5da8bc9029a448c16d87a1241e01dc5d282c117a62fd41a29112826301341f2812700862f645e28bb104923a7a080c04d07ca049ca6a822500f61c843c6868f0d1a098c09d8bcb176e3a7c16d823d1f3e3b3a07bc501004d013607b804d0202017c09883f107f2050425a8c0081ef040402f8131009a03dc2d7802681ef049c36380f6809b040402f813107e2009c09386770d8e19ec0cb850d009a03de33681052991013633b81010d221a3433d802700be04c41f881970a1a1a3c4e883f7034e0ef42328b8701ee39d441d804d0291069e080805f026219dc348867b004e0fc40cb850d08fe0fdc09381a7170e2e0422a8e99083250842f0822716f9069e080805f0262009c1f8819707ee19dc348868d0cf6143434789d1261a39d441d804d042e05845f441978d221a3498685011712055c5f541318262009c2d7810116962d54346869102c24c320a4c1270d1e1b3c65c404d824e1b3c02692668263040402f81270d8e19b45af83ed07e62d6c0828b5882032d843478691020204c45fe83791e622e3a098c12717c2040402f83f51816009c366868f0d2204c421989ab096a05241e3844b0bc217dc5ba8bcd044607245dc81f7047a06040a581d28293017c1fa8c0b02621974608827908661a3c3468c0906e6185c2f0878282630044013410180be1a3c34881310201050602f868f0d2204061de81008263017c0808c030d1e1a4471a86cd1356017c1f780270d9a19dc33d8c0b096a111c098850d0bfa3cda098c65d004e11fc33b81110186492a013c6770cf6009c28341018dde0fdc1f88bf8804f070c0d381bd00be04040a080270d1e1a44098859d096a12fc1de819707ee19dc33d850b02922e1a0cbc65d01d6017433b867b182209e423c850b02b60c0c5fb81970dae098419541318386009c0a081bd0262197408081a708fa078c347868d1dd1078e02f86770d1a1a4433d83e30a1617842fb81e307ee4c340ab8b8683c703ac02e868d17fa2f34608803d069e2fdc169830105fa052c1a28076826306f4093868f0d9e1a441bc8f3125a2028c5be8131171d070e0de805f0282009c24881270d1e1b3c3488be107e209045ed83bd06f21064a6984b5014604c20d3cc0f024e2f8c0de805f0282009c347869107ee0fc45ff8c05077a115423e8419284210cc25a8b77177608940d341bd8cee19ec2838403004d0526348815702490406013814104ae05240938bd50d1e1a445f8810100be0fdc1f88be917d60ef423e8419086612d41089421175a31dc0d3c401054504060cd81010972086c0e141498292086c25c812702021b3c363836d034e06f20a4c68f0d1a1a4402f821b029212d41de81e317e1086e36686cf0d8e086a0f1c3f717d1050633b867b0a16009c0a08b61024e2d4c367868d0d222d2c084933322aa2d241378b4f048e232c16f84b900bd050612d8b54804f05040138b608283009c09386c70cda19dc33d94d504ae05046058285024e1a3402f829707fe2f846078bf117fa11ac18081e3007a0b4c5e6827717ed0a5e33b867b0a0d09de0cb827704460d02144c1271786088c5eb4141804e302c12b81431016050401386770cf60a2402f8507249606cc52f4289824e1b1c33680270cee19ec142c3f517fa04142834281824e2df45c082db16fd098e0938bdf16a604545ee42578cee19ec28541538bde185a077c1272125009e33b867b004e04b42854027824e054c01394d501de2d4a0a9cb9d171a0424348825726de054a12bc15717dd054e09386cd0d1e1b3c346869122aa4ccc5f78bb708c609bc182853b1d9d009e3488027169a2d2c0a98124804f098c12b878b206640dc013828102c2056c5bd42818d9a1b3c3638b990437054c042402787f2017c09386770d2219ec2858507004e2f545c194bf0212455401e82551759009e09383f90d8e19b4346830103c60b04013821b17023b4c5bf402787f2017c11280271911098e09383f90d8e19b433b868d0d2219ec5f18b9f04c62fcc283830103c60b040a28b91179e455416d8bba84c72fcc0ab8b9084b7055c5a542578b3e11ac34786910942127c1f283f907e610cca574027807200ec5be802716cd089612b8225169e088c5d34225844a2d4212bc12716a62eac1108bbe84ab08946ac4243824e2eac075868d0e6201e45d3814b029a2eb418082d71729009e0b080268483049c5a983f717b1089e5bf81c9000504c602f869101b652e205ccbe5024e2f645ed8bab01722efa072c12701d603945b5404382622d640218b4e84371a3c34881570945)) (q (ReplayFast.packedGroup 6 0x185438d807300be2ba47f640538096014c5428a8b0ffa01cc03f8a8700f2527c03d407f83ce1844101873700bd01ee00689b880a7075c002805300f101de9d2820280a74e940f38202809b001403c404b802e01344c78053009642440138053000e2cac025830f16120e5c13f8aec8097012c282807716564be45928053061e012c16082030e0a0acc03d8175034618ac5768adb10fa06140c4818f064a2c2404f816d27a2168c0a7846b01d20b7203dc05300960acc97c830f05e604d41898ada80ef001c029c885009601dc59581a1005a4be4592805313d616fc4c786c5063e1844170805f1bba191c0ba807b053a0abc15b939704020cb43e9880f1afa02c4247407b835a16fc38282f300be06cc0b9842b01624f5c0e88f4480ef014c10e80ac80a727ac0258053005a2cac0f5802d16561abc4f58f3d131e01dc82b4053a5f2180c4038b2a8097012c00b805300f6290c5958fbd161201fc592880713d6021402f909b15da12c43059261131e05e4056408583de3fb203fc017161201fc4f5862d03d6175c1c9805f221e182c056407f802e2a3c32c8aec80a7014c03dc04b00f3003c7cf8a3e80a7012c00b8b2b00a60c3c595870521224be443e887b15d9014e00b888513d6014c4c7807906c6017a03cc1eb038a2bb403bc4b503b9014e00b89eb25f2201a025c0170096290c00381550c06080c34e832310460b12025c08304063e7c016804b14790136041833d0405012e35c851f0c22017a01ec60f121d00ee0168cca804f009c01d804b007a009c7b58b828097049c3638fc68077009c01d90bb0096013401d80270cee19ec2039003004e049c34786cf0d1a1a44884812504de084a026c03b004e059407c81270d9a1a3c367868d0096134488491e9060a14742078462809700ec01ec48b004d00ee01d80270cee1a4433d8407007a14345c18109289900f601384070d9a19dc36786c70cf6433c042403b8cba2fbc01e8beb00762fc201ecbef00be00f41f38be8807b009c366868f0d22012c1de83c306f6337c22f403b804e04142038be900730fcc02f4027824e1b1c3488027009a00f401d81ab007212e42c3866d08220a646b98c93210e1d3201cc027007606ac02681270cf21b1c01c866d08fe12f442786228073009c01d81ab0072024c09386cd091a01e4374829921da18741a1939105820d140298b5517aa000483a8bd080a70d5401dc03b012619f43468053024601da029c12700762f5c0498bc304ea2d5c0758289009a0f943478691068a0aac3b290331b6e01fc5d7814b09462e1201dc053070e197401d4053809a1b3c01e81270d1e1b1c3488053097242e433684111ae601ec0fb86612966015c38780a9016101ee0298093044a02640db807a813319f4049868d024624ea03dc093009a0f9409386cf0d8e1a34348836d0602049416082811695014e0268039007a19e433b8093004e049c366868f0cfa1b3c363868d0cf6014c17893cb291606a40a2807b207e12c469a83af073e19b401a848d21da530c30e870f03c101ee09386c7004e06a40268039007a1b3434786790d2253dca1590ed0b3610bc03d80992966104425e883f046a0d6204cc1270d9e09bc785826680f7024c347868d0d2207dc28e8ecf044a05d478c8bb880a71b3c01e81270cee1b1c346867b01de0db4180804382b6143201dc127014100e60138039007a19dc33d88fa807300ec0268039007a104201dc04d007200ec0218093044a04540138099007a0f9409384bd0962076432e827100a6385411e94390171014e0498225007a01341f2812701ca04ec7018bdb176604c45b7403b809a43cc08a809307ca049c34786cf20ce07dc387823d006e014c07b8e9f16fd00e602690f308121b3434786910202049c363804d081219b431881150126089401e83e5004e15cc01c8bdb178e2ecc13a803b287208f403d4039824e01342048027034a43cc363866d0526123408a94d51082024c112804d07ca04ec701803900762d9a09dc093044a01341f2812717ba2f245da8b7104ea00ec098c2472871045601381a5013200f402683e50d1e19e43488b5b16ba11bc1bb86210162038c25e8b5f2a5610cc21b843516922d6402883c5105e2d2a080c66120ce117ca5940f7824e2e02049c04d012612f4013847f007a19e433b867b0a1a06a46e1835881df1a3c3468208812700f402683e5004e15cc093868f0d9e1b1c348866d0c16435c31893831dda465c133801f006601ec5a78bb717562ecc8be8ba9175a0174234827305ae0b445ca8baf0326024c197902508660f147358bb080f71a3c346869101dd00f602680270ae6049c34786cf0d8e1a34348803d0c16100c336863100f6435c8cb8b4f04ce03be76781f1020101ee09386c7009a100c33680270cf2067c03d86e929ee02c407781b3272103be01e951d06aa2d5203dc0270cee19f485f803d024e1b3c363868d2a4e0db4a968300807b0134201803c80f31ba414c817a80ef0bf45f3403d809a0ffc03b8bfd181600f403c8bb901de045409d8c0880f3049c5f0804d0c160f9434786c703ee27bc11e8e9f179901de02683ff0d1e1a4403b803d0086272c5c34077809a049c1ff860b29aa1b1c07b868f0d2201e438b873900ee07dc91389ef047a04c490b812702ee2e045c68ca916fd01de03b807b0277) (q (ReplayFast.packedGroup 6 0x256a06cc005130900c6019803101b1034e2b6807a801f337c7a380d2800b0014007411784ba4f4c31e87032786413a049c66104a6125433640458ada18f4381904f01263e4a002c611000a0112077c757005103b62b680ef0cb2238205fc545005100f63428116801f00140078869007902f61c7805e816302f458b856101621b1205ec1771532480c01483d513ee08f40fb8e3b133a02fc0ba80bd0ad602c436280ed1ade2be402f817100ea03f461040bf817e02f2058c0b1017902fe0bb81b7153102f60bb8a99166e02fc0ba811b2032480c014815907aa2be458b82ef0179046e80c86c502b209a205fc11b14a205e4127802909aa2d14191869d017e05f42b3814c82fb017c0bc8b45162e2744448814d0ad23eba08dc0bf0c2e046c05f805f166e227426a901902fa2c5c4e88891071a21fc7d7417d8ace045208dc17715320bcc35880290af615540b78b17099a00341be8e3b1bd902fe0be8143017e0f743998f7109aa046a05fc177153205f4179814305d602fc08dc029113a155458b84cd291a304c8468cd0817f050c0bb8a9905e60bac358889d04fa02fc15d81b3023604dc173417d82f22d14528869d0646093c014817d015a3e6c4ce417d82f22d14528832309aa46f495b417b957e00d20bbc17702f305e40be8b3702f600ac13491a882fb1bdc354817902f605f4026859302ff002c2b8807a82fb05ec57c8179166e156c6b489f682f317e437c871102f200a20bdc75f02c905e658b86a9058d05de9d28b4482e7020c0fd417182ea35d402f899d112601d441a8e3b03ee05c43d8802882e314ac825816f187d05b665880d6816302c40b2d203005102c6058859d032a1da41ad8a508163167458b8165032a15949ea93a502d22a641868187016209144fb41658052155458b4159966e480c980802902d2258a0a6c30b02d24d2c2a34149801601ea095c05f0ad63304670812a828b0bd426281198f2600a2067c1190822017a013c027019d039e01380e68283009c515413b804e1e8a098c02702e1049e0138f64822f009c6bf4115804e1b7a085c0271e2d042601391d6820f009c2ac4101804e341207cc027187103de013827e81df009c1d140eb804e198a074c02728c10396013942281b7009c3ac40d5804e4dda05fc02718c102e601393688167009c1af40b1804e313204fc0271f6d02660138db28127009c1b54085804e44a2041c0271ebd01ee01386d280f34b0c7a440778ad200a2022c05f007a00b402280db0c06045c35a4045807a017c03b86030b7e06447e585dd1bba01e403d888b20ca43f4022407b8bba3f2c2df8827008a419402481190cba12547a24079807a16fc0c885dd102d01de00c803d801e00f2025c7030f4900f601e804b0bf2017c7cf8f2b148d013631f91de80973e7c529803d00be012c01386b90a3e291c2b588e10745012e025800f00be01342928f9f11ad014e06f84608097014c03b84cf009615a481a8817074a042a03bc05f00ee06dc06d40779e52003ca1d8a3480a706dc02f8029001e020c026851f167250b48e3404b80961472026c083001e1ae47948a528097020c007897500be1cdc025800f1f3e291a025d091001e00f602f8f0705fd00a602980290f76080a014c053005a013401e8b2b00524cec304898b00f201ea023c027010900f601e804d008e263c36287cb031a3a92023c04b008e0134442807b0052014c08380768097011c01e86c5009a01ec029804b203e416c65f89eb0b1a2fec1a4404780f600f401480532676011c30482030126290436290a91de2371a049c03d254101ee01e804d00a6012c545802d0c122a1c54492a112a500f60258093007a18b4543905b131500f601e809300a600a403d933b0096279c4d689b9008e182410189e926c624c2049c03d0c1e01ee026805313d618b403d4079947e4d8c594403d809a012c01e8a8b013e009c02580530c5601e4536403d804e0134029803d01262cac315807915d900f6307803c80f3002c13f403d80a601e4014933b007a18245948a410c5642a47788aea807b014c03c803d004e014c014933b1316250c3158971010b056413f407986a2080a01ec05300524cec18d869b0dba15cc65f9363013218ac5124029809a00a40ba803d00520134029817500d61854304827b245a2442032c39300bd013610780528053014c0a5802900be021403c8d7500ca05fc02640798162014c03c8084816307cc042409f8c1e2a1a04cc60f147d0216014805f0c2a00a4059804b274a2a2a03dc02d165500a6029807b106a00a404280931656012c54589eb131e01d40e34093805a014a042c0530b3a082c29286b480f300b403c407b829600a41f2807b02fa1dd203dc52503e21ae4101407981aa2c12014c05300f215ac37f814b00f600a405f407b80a61f7c03cc14b024a0f94025860f00f601d403c851b00e62c14023807680f7183c4be898b0a363fb203cd337186500a60148ce880a701ec02980790c1e1b5402380b31642243c323898a80f301e4029860f010a1e148d08a3e810b014c023807b84064e9403cc0530096183c5438609151201e4503807b12a64a843dc862b098629b4373807f871a226a03dc04b00e6012c029860f150e53a430a805f0872254a03cc04b00a61824544860f150e2a144a9922d1372183c54386fd001a) (ReplayFast.packedGroup 6 0x50c6c284cd0d6200c4081800d00a623a404a810080a71fec362404b8c22010e02186c90ad6012c00b87c28097010c2b7800d03a6153c3624043a06a010c6748055014e1c6ca4683ff0261010e0218031009640d402a8caf0056003401892030d8a074c02980d901ba407406290ec809700140068807030e012a021c005206a33a402a8a01015a16e41c6800d1aea074c02140e3818a032c45040d981ba04fa052c171014a06da05fc0310d8902f601180d6816f056435e814c808334cc362403b88f60d9a00ec8070351000630885bf016200bc3078031005602b401d8f39005a3f7400084df003a01040a280f5029e05e467d81b6808320bc3d592b0800316fc058802f0c1e00c400081931ad206f2000c60f015a3f7405885bf0a2233a40008087280606cc02040018c1e16fc058802f19d200ec79c80bd00020bf405985dd012321cc0888cd88003000404880b7044605c412881b6817b33a4307803b1e7202f40488c50817b183c17e8361021500ee30780b10b7e00b40a6803b0c2200bc0ac81e303d602f4317844501b20e340618ce8805f037403b8fa301c602fc0179246817b05340ac81e303d618bc05e8444803b16fc00e8a6f1e7205149f28049006203d40a781b7040a308c08d8d5c829f02f46b4819281eb03d41028d5a828b0e342ee814503ca064c41d8890828b03d41028d3e81eb00c498784e9032d010679c860f015a010417e8091016e05c407a81b71c26068a020c60f008104fe05880be827301dc06e802880bf0f9c02f413587da017a08dc3eb00bd04561f7805e82230fc402f410987ea017a038c07100bd041e1fb805e80eb01d402f40fb8a36017a079c3e900bd03c61fc805e81d3144c02f40e78a56166a014c5490051038e2a5802881bb10a401440cb8b2200a2062c5950051030e2b380288163135401440a3866e028a054c6ad047d029e91c836e80cf019c58c40a3865a04fa050c019042902561bf81fe809704541c14031814202542a780a303ba347c6cd8581006216d402540a3814202543d88557005102860eb80951fd2076204ac095038a070c0ea80ba812b00140e180bb038a1b0c0f081e9149a175a049c6fd053e40e2047c5e31c5501360a2898680570134015407b8722017a026c08f03420cd4355807b0dee18fc8d185051ca2013469583110356104c242810901c253fc29b8029020e1bac43e80c301f6024c30a8fdd019d024e056800503e216e42e8862d1d4e064a047c6f70292024c8d1824d00561eec37b8369011d024e355802a811f00340bf404383e21752015c02b0d4207e40158615011e1a8403d86f7233e039c27e80930086023c238409382764ea2045c16102b6022a047c017005701ec37b802b288632f4687402b805601ec0568093000e0bf4000808f012a03642aa875f0051025610281970aaa03d2015c02b01271aa48d1863f02aa023c03d804d1ca206ac30b84b101420a2c8a981b90221023e03d80ad011e05640db8093016e0bf400381a9245a079c002409380f60a52047c1e7011d0106020811a8123079405b8170811f0014315808f0d8901ee03d8cac811f1eec0e1407b913e01ec145828f011e0ad4005860310320e14070408f913e01ec14586a724764f4c07484f90c9901ee44f828f0c8a1bdc33684a7096e213c9e9404f892e017a01bc349034d003e00c8004800f00dc00382b30e0a023c00780370e0a0c3c003807b0566185ca3b92a30b61003e01b800f061e0acc00387050122013c03d84490f8902460118037061e0acc0038705014600846358d39011f33d4336400f861e001c0078198809f19b40a980ce80470034187825f07aa00dc15980070e0a013c011866d0c2e17bc90e8090804700dc1878705009e008c0474091899a49e2047cf151fa221f4260404f861e1c1443e8135006e0c040b081b307aa0c3c0038705011e513c03d8617009e336c53084f30d021a1431e860108ca4982027c0070e0a18f40499476806f00dc027823501220374305830f05661c1404a813518e606b40cf819b014e19b469b83010c3a47542a68164814f00dc02782350122066c0cf925c812b00dc02782350122037418787e1012902463f089c8809f00dc187810b0fc20acc003826b04ce37640278451244e1bca01bc091011e032c06480c5006e0d0c2434037800e03cc66d81b31efa001c159830f02161c1405884bd0c1602443369197015203cc66d92270b6631ac02b8037036605d4160861d01c608f407883d51bc21ca4053815902721c9c226873d1b62053a078c0970ae102c607884a481530acc382866d0fc20cca048c2b30e0a12f43368007225602a404883af18d5001600280b0840300147e7403b800a00ea07ac00501e90106002804082eb00140ba41fb800a3bca0f9c0050a1102b600280ac83e3001476741ef800a08c20f5c0052735078e002902683c3001466541dd800a407a0ecc0051f79075e002882a83a7001413441d1800a2fea0e3c0052729071600292f88387001497541bd800a2b8a0dbc005145906a600289d4834f001453a41a5800a2bca0d1c005141d065e0028a38832b00144cb4193800a27820c8c00513e5063e00289be831300144ff4187800a20220c2c005149505f60028aa082f300145804177800a2c7a0b8c005136105660028978829b001449b411b800a)))) (q (q (ReplayFast.packedGroup 6 0xc43628005000e18bc006802b03a600b40c8819300361554058800f27ca18441c680e91121003e006800503a6180c016800f0c62481c8b6916b0c22367a007c00d00560014003862f031202b434d81d30db61b640fd85730c223f742974007801a06f42aa800d000a074c01681a5037a001c07481a9016a00ac0bc86c30c0608040568fdd071a05640f793e5016233ec3d581b7000614bc1258573045604242d04007801a001430881d2800b003c006802b0032001431581790636001c01b400f800e00340d3862b001d003600a802b001a0044002801d02ee4c5c010c0651121007600e8021015a274c9e9401d801a007400380150022001436181c70636019498884e880431a6c18586dd02d215cc0b78138803b00540068011000a18b43618193107601942744015801a03b4141811704720112006c00d0056007400381d1002a0d240be4015803a002c07b800d0056001c19d81d10c1602b400a84b1007e008c03b80ef018a34d401080cb1092190c11a829a804702b40118cb302d60612011c16b0329008606e80ef1b9a038a00ec02b001a0044002860b015a18b40c481fb02e232cc0a6400d80220014316801d005612c43058007015a06242dc869b00220014316814d03260b641c68675098a003200ec011000a18b400e802b00350076008800b103212c449c801d01aa0084313823702f5008600580dd0042280c11b8023039e09b4133845101d5008e15d884702450086008800b01ee007406a81bf1032182c2588939026e00d405583af01020834010861d0cbe28c2010c00b002202ac097842301ee06fc40c8623004e21248b680a320c2016200ec685001603dc30584b1005606fca458f1f02860f6c00e80ab075e1174106800d0c32039c01381ab00790076342948b07b63c7c2e586870016206407b860b096200ac3588173018e0d5c11d8123001a06ac07340118032004400e802d063201a402d401d805605dc18c80108037063c9d28188802316fc058802e801b01dc06e845a801305a403b80dd0ae600a2000c00d0022001c011800d0022002c00480010042133400d80d702da205c1d2811d1032348c07c401b801a001c008c00103ee00260068001000a00842668031006600241c6807b0dce0072004c0110066003400080050056002400d862d008605c2019c00d0076004400080d7001620c40b68817006613da021c62d031e08bc0c4403b804600460088491001a00040108617000e4a04422863d03064802011c8e12109004601d8011004615bc47080848077004400680230002001440b838d088e001ca3b80ad003616e431682d9029900ce4188237110e09b4227862680370034000801b0009008e0158023001a002417e804a804700340008033004607c2019c011102e15bc0008021001a133472586171d7a1c143fb80b31ea50046008800d017d0046000800d017a074a000c009004200043ef8c490c0600cc81a86c91dd600ec0618019001a00442ee838d00560bf4021818902e21f440c84043808606140db804f0d79010e02180ad040a07949cb8229053a06cc71580f1022238a4232887280770004019903501861b44364801900420034624801103fa17741c68603015a00ac3ef800902ce04b4021803b00a606240b88575215202bc0c7405383b607940528ce48077076c0c2403380220e3400c8021001a000462487df001205d4a018301008601d46134011a0a6000600080330395000601980210012133401d802d0c0633a400c8011038204f40009054802300ec010805300321334094860327f61a0c0198ce900121c140468c1700223db409990af078e037c77681df260d004600680210076014c00c80c1005a00cc674838d00860024287816100210006016802b01920334073800080233dac38286031b2200447768c7680a703040948603005a00ec0198021001a002426693e527f6224c1808019037e07f43828d911ede41b47768c771eda07ca025c33b03a23b52021c1eb016d00ce019803b80123f9a019c0211b0a13b42ef856f0032030c3d480331db2057c3018fa9274600ec06740218c2200346ba809703a602fa00dc1f10bad003630a801b081a003430486a301150036006801b80121a8c0fc801b0016047c266860f0d460024570818d082e2064276814102ae326c09d850c80372b8400d860f0a9e15bc49986c48037107c00480170c1e00ac02180210035010e4dd810d045e51c2010c02b099a1a8c00b8ff127822b8420b80c302ae039c285401b8036058c75b401b8c1e07dc3518009099a008400d80430c120392021c02b0c2a1a8c2668c7702ae142c2868489008633a437380c3265e039a021c6150c1e010a010c60f03ee133430a86a3004231dc66c815701e200e42868c55008706340894021823e133430a86a30012039404c809f01a2305c05483df2156391c09a87488037185462d8e67020e395c2768ae0801b005c00482fb08190026021860f0012010c358800d099a36bc04181f48013010c1dd93e50086003400f80090e0a008426692e3018615bc2df8fa306ce02849514009808600241dd801b003e008464d82f8801300241838043001a012c11980530b7a38cc2ef4053809600240d8404b82420026004811d00a5002635884cd0096010c0a18d85291a040c006905300120402029c04b0086) (q (ReplayFast.packedGroup 6 0x7a4003c0070022002c2bf86d5004607dc2f092210c62280c8a48069001a126400080b4800f002c0088085000e008c2f08c5d01b2315c10c80d701e6007c62a800101b5002e2f08631010e002c0078011004602740fb8fdd004e01ac012804d00920362026c1f7020e03c40888e55017219ac72191970c4a111c06140278bc2002c008800f1fba008c0fb808701f6009c02681070222352472a80010bd90136005800f0022008c07d80270c6217847ee81f7013a021c04180d901925384629866d0dae025c62f400f8022002c04385e1001e008c01281f7009a3f7472e404d8bc218c42f18e2b0093465c06a83710c45003e005802303ee18c404e85e10daa3f74007831b013e397462e811b00ea01241cc8078801f17847ee8631013a013403a800e809b329464b85e3019231ba007c5e11fba008c0fb8631013a01c400780c9012a01340478e5c809b029402685e31d8e01f4756404d9cf201f4738400f8bc2017c7808e530cd6178c75f8e8d00fa465c755400b810e020c2f086310022002c17183c70cda18841b881470115002e318809d0016004450185e1001e01d40738ca50bc6017463740298002004a007c63100c202740058011047a178436a8063009a03ec014800f20620c22007c087010a015c08381111aba003c747405780ae3192014c6d5000200a202bc087012602c2026c6310bc2004431a863300c601342f1805680c7280c02ec0d506e204da02bc063013a002c008823d010e1b546378071022a12743358e79059a062c1938e8d0126019a026c6310c6a18cc030809d0016004411e85e10daa329402e807100de3a5c02b80b31e021b5c18d8f1d0b0e032c000804d0f7e00a2037c0c929c23c0476383270599015e04e823d01061b548188ead013608d402b866b1d8e0b340c5832700de3c0202bc023019e19b402b88491cba062c132900a813b0044043808320725404336400b810e280c06286230c4a00443438685024e0274011808500160dc42838a31028e121442440c5845a01ac9b28023018a016a073c00101f6004a072cc9101c7178c63240d99896178c62b40c58b7207a407285d280c308bc06c87b9018a038c06c80850b720b242dc82070022019403084c70992174c0f683150eb60734a3e40e580020044032807281c74c0c06c40df8432024206cc0d900460b04102869b0daa037605182c481b308bc0118078814b0a44052405780ae493a003c48b000d035e911800681ab0b5c00340d382ba001a068c15b000d03360ab8006810f021c00340c985a2001a027c04f000d02b605680c9047a0494011801103ee004c07d8561069609246a740ad819201ac15081e5047a049401181f7015a3502064c073019201ac2b080110036008c02d40c98076004403980fb1f7e00d2063c0651ba103160008072818700041de40c180be540c01c40bf878e3a6422d405f817e017c0788135192102fe64a8eff02223c2202fcc97022a3c0201cc0391e023c2402f8efc807300e477f80f31df500e601c81351df102f605e80bf1902046c76340bf81e6041c63d40bd98f23b040888ec48173399c0888e5a801f00042f685d9001d005641780151e6102de015802c816b026403280a2800b04ac0024017802e3c32059c0171f8102c600b906e815f005c49d40ad802e4afa055c017141102a600b8fde814f005c6ed40a5802e4d9a051c0171c0d028600b8a56813f005c4dd4099802e201204bc0171c35025600b91508127005c9c8408d802e47da045c0171be1021e17b8004810b1a8c00240838dfa0012040c017152101e600b895680e7005c0394077802e29ca037c017067d01a600b833a80cf005c0dd405b802e239202cc017152d015600b8a0c80a7005c505404f802e0bea026c01712a9012e00b89588093005c4944045802e26f2021c017153500fe6d3803f1b3a04446188259008500fe0028043008a30c400e803f0002037c20c8d4d009208846b090130c1e4a72024c017000a010c1bc801d275236a400380010d7e10fc0228c31007e04146d58da7005a1b5c0098d8b01f62a5417b806a808b00141bc8ced019a399430280011351010e0028da71b26041c0798c311b3a245466f8d61008635dc3078609078e000422e8543043e35340248661000a001c6d38d93020e30c404380cd01e6367448a8d61008635dc66f80030d7e0f8c2f08605039235340fb8cc90291010e6c980071b4e041c76e8c30807f369c08381111b2639946ce403d800a1bfc2b6806e8077005c0df402f822a3972016c02d000a00bc4cc860f133e185407480208063005c19d893b1df900be018897b004600bc4cf40378ada3d3c01b845a806300140088031096a3b7c3048321006f337c1e380ce8063001400b838d00020132017ca8f005b00044c340138026008c00b802d00cd004e002801300b61eec0178031130e18249508b1c806b001400b8118806300143dd86ff0c5618b457289e30016034a009c005002e00bc2ce8031000a1a8c015860914762c7400985b9059100ce00b800500631bf43e1402f802e00b69d280728053005c8394027800201e2011c60f0009005e00b8004803b1824002401b80ca0a3200cc093000900562ec837480231854002400f81724dba006c00d001e32440838f00801f03cc08d8c96801b3bf464781111df1001e75b80058002) (ReplayFast.packedGroup 5 0x7448d8b351686021c25a803d149d0036004801d001a000401580bb002600ec043800f8036000c016822f1291003604180010006007400980650ada12d465f8037227600d42c38553017e00340548017015a0a3407f8c3d126900360418cbf0b0e12d42b68aab100206d40688f7127ae0382004c00100e60024006801100ca0b92006c003003a012a004c003003a0162001c02300020034004801900e6003c2b0800100e600ac02180030022081434f801e801b000400c80730012003c0118053010e003402d401f8bca17a433984e301e6139a00cc009001e008c015801f0032021c529869f040a037200cc001003e00ac01180130012003c48f800d801a006200fc0030d364f7200cc151002201d2004c00f016e008c0044015801a01d40a8400f8052003c00885b900ca0b62007c00f0d86004403285ce801f003c035801100ca03ec274400f805600b4001869b010e029a006c01101f500269d28078800f021481d90a9025a4142002c01d000e000c002822f00b1001600380030c620014004804f140600344bb862b0081003602587ed002213dc4c1802101d2011c4ca4009800a000c00386d5001a18ac007807701420c2c8e380091f41003e1178006801b08f400186d503d2174405085bb1f4233c4a3e40058006001c006822f008a18b400291a901010016008881d00ca01ec1c6807300ee12d4002400d845e012a003c003000e002e00e8a4e800f000c31886d500d200744a48055014207a41a39365045a00440d7875101123a3411481070ba5000e0088023000201840058007001e013c03680850c6200344a08947151e24fc8fd8019002a0f0c02880032606249a001c14b047a0604001401992822a3c49f80650daa033c25a894501d200c2006c00b000e003c2f0806d0daa006489d800d019e088c33580bc803318c42f0800b00c2001c007808900da1b54048866b019e007c1de810f00320ad4051806901810036036922100d2003405a8e8f02223a4a00fc0b901e200ba00cc007001e01b400c807f019d006600586d500d21784003800f00da124433584b50176006400686d7013202ac07485a0803301b494e913b01bd003e2f080110c62002c1e3862106e203440274007802218c42f0800b000e013c1e380830daa0b8c31086250cda17241b8828727520334069808d0339001e01186310daa018400580070022003c00c80690bc218c408780af1406324410c80e28033020c00c866d1a1201a40578038801f0044003800b010618c40078023003219b468486d500d200e40f480a2801f008c003800b00c2178436a8631001e014c0878a03043201a418d80e4801f))) (q (ReplayFast.packedGroup 2 0x4c0018015003a266a002c0010026003400480870056002c00380c7000a49fa003c00900060bd4261801d000e2d0a006c001000600240068013002e00640438125003e15b425a80fd007e30cc08488908043007448d401f806600660068003001200ac005801d045e2d0a005c0030015005e01580fb01d2) (q (ReplayFast.packedGroup 1 0x24001800d000a001c01580870052007400780012099001e0008005001a0ef409280130ac2019400d806b0002004c07d8d94800b001400180210002) (ReplayFast.packedGroup 0 0x110046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37179 : (runProg 6 (evenMask 217) (s37179,get4 s37179 0) p37179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h107 h108 h116 h117 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u154 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s37179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4228,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5431,Z917,Z917⟩,⟨Z1848,Z6634,Z1848,Z1848⟩,⟨Z2665,Z7337,Z2665,Z2665⟩⟩,⟨⟨Z182,Z4628,Z182,Z182⟩,⟨(R u7 Z1146 7),Z5615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R Z6835 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z7591 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4857,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5752,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2233 107),(R Z6995 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3303 126),(R Z7778 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u14 Z661 14),(R Z5151 u84 84),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1698 65),(R Z6126 u10 10),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2428 107),(R (R Z7131 u10 10) u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z5453,Z973,Z973⟩,⟨Z1899,(R Z6734 u10 10),Z1899,Z1899⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7489,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z263,Z4702,Z263,Z263⟩,⟨Z1193,Z5652,Z1193,Z1193⟩,⟨(R Z2055 u56 56),(R Z6859 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3045 121),(R Z7629 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4896,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u29 Z1565 29),Z5817,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2260,(R Z7042 u10 10),Z2260,Z2260⟩,⟨Z3359,Z7834,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R Z5185 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,Z6238,Z1740,Z1740⟩,⟨(R (R Z2475 u64 64) u176 176),(R Z7155 u10 10),(R (R Z2475 u64 64) u176 176),(R (R Z2475 u64 64) u176 176)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4474,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5483,Z1079,Z1079⟩,⟨Z1943,Z6767,Z1943,Z1943⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7518 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4769,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z5682,Z1341,Z1341⟩,⟨Z2078,(R Z6892 u10 10),Z2078,Z2078⟩,⟨(R Z3120 u108 108),Z7705,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u107 Z526 107),(R Z5092 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1604,Z5855,Z1604,Z1604⟩,⟨Z2336,(R Z7084 u10 10),Z2336,Z2336⟩,Z3428⟩,⟨⟨(R u80 (R Z808 u78 78) 80),Z5247,(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨Z1761,(R Z6410 u28 28),Z1761,Z1761⟩,⟨(R u121 Z2541 121),Z7221,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4534,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z5591,Z1114,Z1114⟩,⟨(R Z1975 u118 118),Z6806,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2912 120),Z7552,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4830,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,Z5712,Z1384,Z1384⟩,⟨(R (R Z2157 u58 58) u170 170),Z6923,(R (R Z2157 u58 58) u170 170),(R (R Z2157 u58 58) u170 170)⟩,⟨Z3246,(R (R Z7744 u28 28) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u80 Z584 80),(R Z5128 u84 84),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1644 80),(R Z6014 u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7102 u10 10),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3545⟩,⟨⟨Z859,Z5275,Z859,Z859⟩,⟨(R u107 Z1808 107),(R Z6518 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2613,(R Z7279 u108 108),Z2613,Z2613⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4248,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z5436,Z935,Z935⟩,⟨(R u116 Z1856 116),(R Z6658 u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7356 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4650,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1161 71),Z5627,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R Z6842 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),Z5766,(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R (R u107 Z2237 107) u108 108),Z7003,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3318,(R Z7787 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u142 142),(R Z5165 u84 84),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u142 142)⟩,⟨(R u65 Z1704 65),(R Z6142 u10 10),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2433 107),(R Z7139 u10 10),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z5458,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨(R u117 Z1905 117),(R Z6739 u10 10),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7496,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z289,Z4732,Z289,Z289⟩,⟨(R Z1206 u56 56),Z5657,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2061,(R Z6870 u108 108),Z2061,Z2061⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7654,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5060 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1572,Z5823,Z1572,Z1572⟩,⟨(R Z2267 u43 43),(R Z7048 u10 10),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3378⟩,⟨⟨(R u71 Z749 71),Z5211,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,Z6354,Z1746,Z1746⟩,⟨Z2482,(R Z7164 u10 10),Z2482,Z2482⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4486,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,Z5489,Z1089,Z1089⟩,⟨Z1952,Z6776,Z1952,Z1952⟩,⟨(R u120 Z2859 120),(R Z7525 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4776,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u155 155),Z5688,(R (R (R Z1365 u25 25) u28 28) u155 155),(R (R (R Z1365 u25 25) u28 28) u155 155)⟩,⟨(R u57 Z2093 57),(R Z6896 u10 10),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3202 126),(R Z7719 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z540,(R Z5097 u84 84),Z540,Z540⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5954,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2345 u125 125),(R Z7088 u10 10),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3495⟩,⟨⟨(R u1 Z814 1),Z5252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7244 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4552,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),Z5597,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7558,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4837,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,Z5726,Z1389,Z1389⟩,⟨(R (R (R Z2162 u10 10) u58 58) u170 170),Z6953,(R (R (R Z2162 u10 10) u58 58) u170 170),(R (R (R Z2162 u10 10) u58 58) u170 170)⟩,⟨Z3257,(R Z7754 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z599,(R Z5133 u84 84),Z599,Z599⟩,⟨(R u80 Z1651 80),Z6050,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2382 126),(R Z7110 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3613⟩,⟨⟨(R u26 Z879 26),Z5287,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1820,(R Z6538 u28 28),Z1820,Z1820⟩,⟨(R (R Z2638 u52 52) u179 179),Z7308,(R (R Z2638 u52 52) u179 179),(R (R Z2638 u52 52) u179 179)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4330,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z5442,Z943,Z943⟩,⟨(R Z1866 u108 108),(R Z6698 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7364,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5633,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6849,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7607,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4878,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5772,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u107 Z2241 107),(R Z7023 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3325,(R Z7808 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),(R Z5171 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z6158 u10 10),Z1724,Z1724⟩,⟨(R u107 Z2438 107),(R Z7146 u10 10),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4440,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1028 29),Z5465,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1919,(R Z6743 u10 10),Z1919,Z1919⟩,⟨Z2825,Z7503,Z2825,Z2825⟩⟩,⟨⟨Z296,(R Z4757 u84 84),Z296,Z296⟩,⟨Z1222,Z5664,Z1222,Z1222⟩,⟨(R u120 Z2068 120),Z6882,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7674 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z514,(R Z5065 u84 84),Z514,Z514⟩,⟨Z1588,Z5831,Z1588,Z1588⟩,⟨(R (R Z2318 u61 61) u173 173),(R Z7057 u10 10),(R (R Z2318 u61 61) u173 173),(R (R Z2318 u61 61) u173 173)⟩,Z3385⟩,⟨⟨(R u80 Z794 80),Z5220,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1752,Z6370,Z1752,Z1752⟩,⟨(R u80 Z2495 80),Z7174,(R u80 Z2495 80),(R u80 Z2495 80)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u150 150),Z5497,(R (R Z1102 u30 30) u150 150),(R (R Z1102 u30 30) u150 150)⟩,⟨Z1959,(R Z6796 u28 28),Z1959,Z1959⟩,⟨(R u117 Z2864 117),Z7533,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4782,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z5696,Z1372,Z1372⟩,⟨(R u121 Z2117 121),Z6901,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z7734 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R (R Z572 u10 10) u16 16) u28 28) u140 140),(R Z5117 u84 84),(R (R (R (R Z572 u10 10) u16 16) u28 28) u140 140),(R (R (R (R Z572 u10 10) u16 16) u28 28) u140 140)⟩,⟨(R u80 Z1635 80),Z5978,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u62 Z2351 62),(R Z7092 u10 10),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3503⟩,⟨⟨(R u65 Z843 65),Z5258,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u43 43),(R Z6454 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2582 u52 52) u58 58) u178 178),(R Z7261 u108 108),(R (R (R Z2582 u52 52) u58 58) u178 178),(R (R (R Z2582 u52 52) u58 58) u178 178)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z159,Z4568,Z159,Z159⟩,⟨Z1129,Z5602,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6815,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z7574 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4842,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,Z5732,Z1393,Z1393⟩,⟨(R Z2185 u108 108),Z6977,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3261 u125 125),(R (R Z7759 u28 28) u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u29 Z615 29),(R Z5140 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u1 Z1663 1),Z6078,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2396 u78 78),(R Z7120 u10 10),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3642⟩,⟨⟨Z897,Z5293,Z897,Z897⟩,⟨Z1827,(R (R Z6554 u28 28) u108 108),Z1827,Z1827⟩,⟨(R u116 Z2646 116),Z7314,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5447,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z6725,Z1893,Z1893⟩,⟨(R u117 Z2757 117),Z7383,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4674,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5641,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z6853,Z2048,Z2048⟩,⟨(R u57 Z3022 57),Z7618,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4888,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u29 Z1556 29),Z5778,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2256,(R Z7037 u10 10),Z2256,Z2256⟩,⟨Z3352,Z7820,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5177 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1734,(R Z6194 u28 28),Z1734,Z1734⟩,⟨(R u107 Z2446 107),(R Z7151 u10 10),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1062 117),Z5471,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z6758,Z1931,Z1931⟩,⟨(R (R Z2849 u53 53) u56 56),Z7514,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4762 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),Z5670,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2073 120),(R Z6888 u10 10),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7692 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z519 u43 43),(R Z5072 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1600 u93 93),Z5842,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2325,(R Z7062 u10 10),Z2325,Z2325⟩,Z3422⟩,⟨⟨(R u80 Z804 80),Z5239,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1757,(R Z6386 u108 108),Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R Z7184 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3990⟩⟩,⟨⟨⟨Z87,Z4516,Z87,Z87⟩,⟨Z1107,Z5508,Z1107,Z1107⟩,⟨Z1968,Z6800,Z1968,Z1968⟩,⟨Z2869,(R Z7542 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),Z4811,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,Z5707,Z1376,Z1376⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6918,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7740 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u80 Z577 80),(R Z5122 u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u80 Z1640 80),Z5998,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 Z2360 62),(R Z7098 u10 10),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3519⟩,⟨⟨(R u65 Z851 65),Z5269,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1793 107),Z6502,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2589 116),Z7272,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4149 u84 84)⟩⟩,⟨⟨⟨Z163,Z4584,Z163,Z163⟩,⟨(R u7 Z1139 7),Z5609,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6831,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z7584 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4849,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1439,Z5741,Z1439,Z1439⟩,⟨(R u107 Z2226 107),Z6987,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3293 126),Z7769,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z5146 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1689 65),Z6098,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u43 43),(R (R Z7124 u10 10) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3649⟩,⟨⟨(R Z913 u84 84),Z5302,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,Z6602,Z1836,Z1836⟩,⟨Z2651,(R Z7328 u108 108),Z2651,Z2651⟩,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4230,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,Z5432,Z919,Z919⟩,⟨(R u116 Z1850 116),(R Z6638 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7347,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R Z188 u84 84),Z4642,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),Z5616,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R Z6839 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z7592 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4858,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1445 u84 84),Z5761,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2234 107),(R Z6996 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7782,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30) u142 142),(R Z5152 u84 84),(R (R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30) u142 142)⟩,⟨(R u65 Z1700 65),(R (R Z6130 u10 10) u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,(R (R Z7132 u10 10) u28 28),Z2429,Z2429⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z5454,Z976,Z976⟩,⟨(R u117 Z1900 117),(R Z6735 u10 10),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7491 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z266,Z4704,Z266,Z266⟩,⟨Z1203,Z5653,Z1203,Z1203⟩,⟨Z2057,Z6864,Z2057,Z2057⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7637,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4897,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u29 Z1566 29),Z5818,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2261,(R (R Z7043 u10 10) u28 28),Z2261,Z2261⟩,⟨Z3372,(R Z7845 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R Z5186 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R Z6254 u28 28),Z1741,Z1741⟩,⟨(R (R (R Z2477 u16 16) u64 64) u176 176),(R Z7158 u10 10),(R (R (R Z2477 u16 16) u64 64) u176 176),(R (R (R Z2477 u16 16) u64 64) u176 176)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4476,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z5486,Z1082,Z1082⟩,⟨(R Z1949 u166 166),Z6773,(R Z1949 u166 166),(R Z1949 u166 166)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7522 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4772,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5685,Z1358,Z1358⟩,⟨Z2083,(R Z6893 u10 10),Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z7707,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z529 107),(R Z5094 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1605 u93 93),Z5856,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2339,(R (R Z7085 u10 10) u28 28),Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u80 Z809 80),Z5248,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1762,Z6414,Z1762,Z1762⟩,⟨(R u121 Z2542 121),Z7232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1116,Z5592,Z1116,Z1116⟩,⟨(R Z1976 u118 118),(R Z6808 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2913 120),Z7554,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z334,Z4831,Z334,Z334⟩,⟨Z1385,Z5715,Z1385,Z1385⟩,⟨(R (R (R Z2159 u10 10) u58 58) u170 170),Z6926,(R (R (R Z2159 u10 10) u58 58) u170 170),(R (R (R Z2159 u10 10) u58 58) u170 170)⟩,⟨Z3254,(R Z7749 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z586,(R Z5130 u84 84),Z586,Z586⟩,⟨(R u80 Z1646 80),Z6026,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z7103 u10 10) u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3546⟩,⟨⟨Z864,Z5276,Z864,Z864⟩,⟨Z1814,Z6522,Z1814,Z1814⟩,⟨Z2632,(R Z7283 u108 108),Z2632,Z2632⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4320,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z5437,Z938,Z938⟩,⟨Z1857,(R Z6674 u108 108),Z1857,Z1857⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7357 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4652,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1163 71),Z5630,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z6843 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7599,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),Z5767,(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7010,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3319,(R Z7791 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z5166 u84 84),Z705,Z705⟩,⟨Z1706,(R Z6146 u10 10),Z1706,Z1706⟩,⟨(R u107 Z2434 107),(R Z7140 u10 10),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4428,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z5459,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R u117 Z1909 117),(R Z6740 u10 10),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 Z2789 62),(R Z7497 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z292,(R Z4751 u84 84),Z292,Z292⟩,⟨(R Z1207 u56 56),Z5658,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2062 120),(R Z6874 u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3057 121),(R Z7656 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5061 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1584,Z5826,Z1584,Z1584⟩,⟨Z2295,(R (R Z7049 u10 10) u108 108),Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u71 Z751 71),Z5212,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,Z6358,Z1749,Z1749⟩,⟨(R u80 Z2484 80),(R Z7166 u10 10),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1092,Z5492,Z1092,Z1092⟩,⟨Z1954,Z6793,Z1954,Z1954⟩,⟨(R u120 Z2860 120),(R Z7526 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4777,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1368,Z5691,Z1368,Z1368⟩,⟨(R u57 Z2102 57),(R (R Z6897 u10 10) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3203 126),(R Z7723 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z546,(R Z5100 u84 84),Z546,Z546⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5958 u10 10),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2346 u125 125),(R Z7089 u10 10),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3498⟩,⟨⟨(R u1 Z817 1),Z5253,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,Z6430,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7251 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4046⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4560,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u118 118),Z5598,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1986 7),Z6812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7567,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4838,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,Z5727,Z1390,Z1390⟩,⟨Z2171,(R Z6961 u28 28),Z2171,Z2171⟩,⟨(R Z3258 u125 125),(R (R Z7755 u28 28) u108 108),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u14 Z603 14),(R Z5136 u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u80 Z1652 80),Z6058,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2386 126),(R Z7112 u10 10),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3632⟩,⟨⟨(R u26 Z882 26),Z5290,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1822,(R Z6542 u28 28),Z1822,Z1822⟩,⟨(R u116 Z2642 116),Z7309,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4332,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,Z5443,Z961,Z961⟩,⟨Z1871,(R Z6713 u10 10),Z1871,Z1871⟩,⟨(R u116 Z2706 116),(R Z7366 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4668,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5636,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2031,Z6850,Z2031,Z2031⟩,⟨Z3018,(R Z7608 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5773,Z1553,Z1553⟩,⟨Z2253,Z7024,Z2253,Z2253⟩,⟨Z3326,(R Z7812 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R Z5172 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z6166 u10 10),Z1726,Z1726⟩,⟨(R u107 Z2439 107),(R Z7147 u10 10),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4444,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),Z5466,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1924,(R (R Z6744 u10 10) u108 108),Z1924,Z1924⟩,⟨Z2842,Z7506,Z2842,Z2842⟩⟩,⟨⟨(R Z297 u78 78),(R Z4758 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1223 120),Z5665,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2069,(R Z6884 u10 10),Z2069,Z2069⟩,⟨Z3071,(R Z7682 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u43 43),(R Z5067 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1589,Z5837,Z1589,Z1589⟩,⟨(R (R Z2319 u61 61) u173 173),(R (R Z7058 u10 10) u28 28),(R (R Z2319 u61 61) u173 173),(R (R Z2319 u61 61) u173 173)⟩,Z3386⟩,⟨⟨(R u80 Z801 80),Z5221,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1753,Z6374,Z1753,Z1753⟩,⟨(R u80 Z2500 80),Z7176,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5498,Z1103,Z1103⟩,⟨Z1961,Z6797,Z1961,Z1961⟩,⟨(R u117 Z2865 117),(R Z7535 u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4800,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5697,Z1373,Z1373⟩,⟨(R u121 Z2119 121),Z6909,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7735 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u80 Z573 80),(R Z5119 u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1637,Z5986,Z1637,Z1637⟩,⟨(R u62 Z2354 62),(R Z7094 u10 10),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3505⟩,⟨⟨(R u65 Z845 65),Z5261,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),Z6470,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2584 u52 52) u58 58) u178 178),Z7266,(R (R (R Z2584 u52 52) u58 58) u178 178),(R (R (R Z2584 u52 52) u58 58) u178 178)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨Z160,Z4570,Z160,Z160⟩,⟨(R u7 Z1132 7),Z5603,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6818,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z7578 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4844,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1426,Z5736,Z1426,Z1426⟩,⟨(R Z2186 u108 108),(R Z6982 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3263 u125 125),(R Z7762 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u29 Z618 29),(R Z5141 u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u1 Z1666 1),Z6082,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R Z7121 u10 10),Z2401,Z2401⟩,Z3644⟩,⟨⟨Z909,Z5296,Z909,Z909⟩,⟨Z1829,(R Z6558 u28 28),Z1829,Z1829⟩,⟨(R u116 Z2647 116),Z7320,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4346,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),Z5448,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1894 u53 53),Z6726,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),(R Z7384 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4686,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,Z5642,Z1177,Z1177⟩,⟨Z2052,Z6856,Z2052,Z2052⟩,⟨(R u57 Z3029 57),(R Z7619 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4889,Z436,Z436⟩,⟨(R u29 Z1557 29),Z5781,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2257,(R Z7039 u10 10),Z2257,Z2257⟩,⟨Z3353,(R Z7823 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5178 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,⟨Z2451,(R Z7152 u10 10),Z2451,Z2451⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),Z5472,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1936,(R Z6760 u108 108),Z1936,Z1936⟩,⟨(R Z2850 u56 56),Z7515,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4763 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),Z5671,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,(R Z6889 u10 10),Z2074,Z2074⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7693 u28 28) u108 108),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z522,(R Z5089 u84 84),Z522,Z522⟩,⟨(R Z1601 u93 93),Z5845,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2326,(R Z7063 u10 10),Z2326,Z2326⟩,Z3424⟩,⟨⟨(R u80 (R Z805 u78 78) 80),Z5241,(R u80 (R Z805 u78 78) 80),(R u80 (R Z805 u78 78) 80)⟩,⟨Z1758,Z6390,Z1758,Z1758⟩,⟨(R u57 Z2516 57),Z7203,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4002⟩⟩,⟨⟨⟨Z88,Z4524,Z88,Z88⟩,⟨Z1108,Z5587,Z1108,Z1108⟩,⟨(R Z1971 u118 118),Z6801,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7547,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4812,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1377,Z5709,Z1377,Z1377⟩,⟨(R u121 Z2126 121),Z6919,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7741 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u80 Z578 80),(R Z5125 u84 84),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1641,Z6002,Z1641,Z1641⟩,⟨(R u62 Z2362 62),(R Z7099 u10 10),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3521⟩,⟨⟨(R u65 Z853 65),Z5270,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1796 107),Z6506,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2590 116),Z7273,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z164,Z4586,Z164,Z164⟩,⟨(R u7 Z1141 7),Z5610,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z6832,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),(R Z7588 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4852,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5742,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2228 107),(R Z6992 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3294 126),Z7771,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5147 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z6102 u10 10),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2424 u43 43),(R (R Z7128 u10 10) u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3651⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5305,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6610,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2655,Z7332,Z2655,Z2655⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4232,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5433,Z926,Z926⟩,⟨Z1851,Z6642,Z1851,Z1851⟩,⟨(R u116 Z2694 116),(R Z7349 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z189,Z4644,Z189,Z189⟩,⟨(R u7 Z1149 7),Z5625,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z6840 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4860,Z387,Z387⟩,⟨(R (R Z1446 u84 84) u90 90),Z5762,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2235 107),(R (R Z6997 u28 28) u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7783 u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u142 142),(R Z5155 u84 84),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u142 142)⟩,⟨(R u65 Z1701 65),(R Z6134 u10 10),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2430,(R (R (R Z7133 u10 10) u28 28) u108 108),Z2430,Z2430⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4368,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z5456,Z982,Z982⟩,⟨Z1902,(R Z6737 u10 10),Z1902,Z1902⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7493,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z267 14),Z4708,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1204 u56 56),Z5655,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2058,(R Z6865 u108 108),Z2058,Z2058⟩,⟨(R u121 Z3048 121),(R Z7639 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4903,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u29 Z1568 29),Z5821,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2262,(R Z7044 u10 10),Z2262,Z2262⟩,⟨Z3373,(R Z7850 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R Z5192 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,Z6270,Z1743,Z1743⟩,⟨(R (R (R Z2478 u16 16) u64 64) u176 176),(R (R Z7159 u10 10) u108 108),(R (R (R Z2478 u16 16) u64 64) u176 176),(R (R (R Z2478 u16 16) u64 64) u176 176)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4482,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,Z5487,Z1086,Z1086⟩,⟨(R Z1950 u166 166),Z6774,(R Z1950 u166 166),(R Z1950 u166 166)⟩,⟨(R u120 Z2856 120),(R Z7523 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4773,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),Z5686,(R (R (R Z1363 u25 25) u28 28) u155 155),(R (R (R Z1363 u25 25) u28 28) u155 155)⟩,⟨(R u57 Z2089 57),(R Z6894 u10 10),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R Z7708 u108 108),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨(R u107 Z535 107),(R Z5095 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1606,Z5862,Z1606,Z1606⟩,⟨(R Z2342 u125 125),(R Z7086 u10 10),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3489⟩,⟨⟨(R u80 (R Z810 u78 78) 80),Z5250,(R u80 (R Z810 u78 78) 80),(R u80 (R Z810 u78 78) 80)⟩,⟨Z1763,Z6418,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7234 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,Z5593,Z1119,Z1119⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,⟨(R u120 Z2914 120),Z7556,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4832,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z5716,Z1386,Z1386⟩,⟨(R (R (R Z2160 u10 10) u58 58) u170 170),(R Z6949 u28 28),(R (R (R Z2160 u10 10) u58 58) u170 170),(R (R (R Z2160 u10 10) u58 58) u170 170)⟩,⟨Z3255,(R (R Z7750 u28 28) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u80 Z589 80),(R Z5131 u84 84),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1649 80),(R Z6030 u10 10),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2377 126),(R Z7104 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩,⟨⟨(R u26 Z875 26),Z5285,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1818,Z6530,Z1818,Z1818⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7287 u108 108),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4321,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,Z5438,Z940,Z940⟩,⟨(R u116 Z1860 116),Z6686,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2700 116),(R (R Z7358 u28 28) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z194,Z4654,Z194,Z194⟩,⟨(R u71 Z1165 71),Z5631,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7601 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4867,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),Z5768,(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R (R u107 Z2239 107) u108 108),Z7016,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3321,Z7798,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),(R Z5167 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z6150 u10 10),Z1712,Z1712⟩,⟨Z2435,(R (R Z7141 u10 10) u108 108),Z2435,Z2435⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4429,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5462,Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z6741 u10 10),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2790 62),Z7501,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4755 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1212 120),Z5661,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2064 120),(R Z6878 u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7669 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z493,(R Z5062 u84 84),Z493,Z493⟩,⟨Z1585,Z5827,Z1585,Z1585⟩,⟨Z2310,(R Z7054 u10 10),Z2310,Z2310⟩,Z3382⟩,⟨⟨(R u80 Z790 80),Z5214,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1750,(R Z6362 u28 28),Z1750,Z1750⟩,⟨Z2488,(R (R Z7167 u10 10) u108 108),Z2488,Z2488⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4490,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z5493,Z1095,Z1095⟩,⟨Z1955,Z6794,Z1955,Z1955⟩,⟨(R u117 Z2862 117),(R (R Z7527 u28 28) u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z5692,Z1369,Z1369⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6898 u10 10),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3205 126),(R Z7727 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,(R Z5101 u84 84),Z555,Z555⟩,⟨Z1633,Z5962,Z1633,Z1633⟩,⟨(R Z2347 u125 125),(R Z7090 u10 10),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3500⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),(R Z6434 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,(R (R Z7253 u28 28) u108 108),Z2560,Z2560⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z141,Z4562,Z141,Z141⟩,⟨(R Z1127 u118 118),Z5600,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1987 7),Z6813,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7568 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4839,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,Z5730,Z1391,Z1391⟩,⟨Z2180,Z6965,Z2180,Z2180⟩,⟨(R Z3259 u125 125),(R Z7756 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u29 (R u14 Z605 14) 29),(R Z5137 u84 84),(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨Z1654,(R Z6062 u28 28),Z1654,Z1654⟩,⟨(R u126 Z2388 126),(R (R Z7114 u10 10) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3633⟩,⟨⟨(R u26 Z884 26),Z5291,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1823,(R Z6546 u28 28),Z1823,Z1823⟩,⟨(R u116 Z2643 116),(R Z7310 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4340,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),Z5444,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,(R Z6721 u28 28),Z1873,Z1873⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7371,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4670,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5637,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,Z6851,Z2035,Z2035⟩,⟨(R u57 Z3019 57),Z7613,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4882,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1554 29),Z5774,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2254,Z7026,Z2254,Z2254⟩,⟨Z3328,(R Z7814 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R Z5173 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1728,Z6178,Z1728,Z1728⟩,⟨(R u107 Z2440 107),(R (R Z7148 u10 10) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4448,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),Z5467,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R Z6745 u10 10),Z1925,Z1925⟩,⟨Z2843,(R Z7512 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z298 u78 78),(R Z4760 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1224 120),Z5666,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2070 120),(R Z6885 u10 10),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7688 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z517 u43 43),(R Z5068 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1597,Z5838,Z1597,Z1597⟩,⟨(R (R Z2320 u61 61) u173 173),(R Z7059 u10 10),(R (R Z2320 u61 61) u173 173),(R (R Z2320 u61 61) u173 173)⟩,Z3388⟩,⟨⟨(R u80 Z802 80),Z5235,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1755,Z6378,Z1755,Z1755⟩,⟨(R Z2501 u108 108),(R Z7178 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4510,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,Z5501,Z1104,Z1104⟩,⟨Z1963,Z6798,Z1963,Z1963⟩,⟨(R u117 Z2866 117),Z7539,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4802,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,Z5700,Z1374,Z1374⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6911,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3211,(R Z7736 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z574,(R Z5120 u84 84),Z574,Z574⟩,⟨(R u80 Z1638 80),(R Z5990 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2356 62),(R Z7096 u10 10),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3506⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),(R Z6494 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2585 u58 58) u178 178),Z7267,(R (R Z2585 u58 58) u178 178),(R (R Z2585 u58 58) u178 178)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z161,Z4572,Z161,Z161⟩,⟨(R u7 Z1135 7),Z5606,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),Z7581,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z363 71),Z4847,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,Z5737,Z1427,Z1427⟩,⟨Z2187,Z6983,Z2187,Z2187⟩,⟨(R u126 Z3291 126),(R (R Z7763 u28 28) u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z638,(R Z5142 u84 84),Z638,Z638⟩,⟨(R u1 Z1668 1),(R Z6086 u108 108),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2404,(R Z7122 u10 10),Z2404,Z2404⟩,Z3645⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5297,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,Z6578,Z1831,Z1831⟩,⟨(R u116 Z2648 116),(R Z7322 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4348,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5449,Z969,Z969⟩,⟨(R Z1895 u53 53),(R Z6731 u10 10),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2761 117),Z7385,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4688,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5645,Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z6857,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3031 57),(R Z7623 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z470,Z4892,Z470,Z470⟩,⟨Z1560,Z5782,Z1560,Z1560⟩,⟨Z2258,(R Z7040 u10 10),Z2258,Z2258⟩,⟨Z3355,(R Z7827 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5181 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1738,Z6214,Z1738,Z1738⟩,⟨Z2454,(R Z7153 u10 10),Z2454,Z2454⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4468,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5481,Z1076,Z1076⟩,⟨Z1937,Z6761,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7516,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4766 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5680,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2075 120),(R Z6890 u10 10),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u116 Z3106 116),Z7699,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u107 Z523 107),(R Z5090 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1602 u93 93),Z5846,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2332,(R (R Z7064 u10 10) u108 108),Z2332,Z2332⟩,Z3425⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z5242,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1759,Z6398,Z1759,Z1759⟩,⟨(R u121 Z2535 121),Z7209,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4528,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,Z5588,Z1110,Z1110⟩,⟨(R Z1973 u118 118),(R Z6802 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7548 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4826,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,Z5710,Z1378,Z1378⟩,⟨(R u121 Z2128 121),Z6921,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7742 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z580,(R Z5126 u84 84),Z580,Z580⟩,⟨(R u80 Z1642 80),Z6006,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7100 u10 10),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3524⟩,⟨⟨(R u65 Z854 65),Z5271,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1799 107),Z6510,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2602 116),(R Z7274 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z165,Z4588,Z165,Z165⟩,⟨(R u7 Z1143 7),Z5611,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6833,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),(R Z7589 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4853,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5745,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2230 107),(R Z6993 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7772 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5149 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1694 65),(R Z6114 u10 10),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u43 43),(R (R Z7129 u10 10) u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3661⟩,⟨⟨(R Z915 u90 90),Z5306,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1845,(R Z6614 u108 108),Z1845,Z1845⟩,⟨Z2658,(R Z7333 u28 28),Z2658,Z2658⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4236,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z5435,Z932,Z932⟩,⟨(R u116 Z1854 116),Z6654,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2695 116),(R Z7353 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z190 u84 84),Z4648,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),Z5626,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z6841 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7594 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1461 29),Z5763,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7001,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3306 126),Z7784,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u142 142),(R Z5156 u84 84),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u142 142),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u142 142)⟩,⟨(R u65 Z1703 65),(R Z6138 u10 10),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2432 107),(R Z7138 u10 10),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z5457,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R u117 Z1903 117),(R (R Z6738 u10 10) u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7494,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z270,Z4730,Z270,Z270⟩,⟨(R Z1205 u56 56),Z5656,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),Z6869,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3055 121),(R Z7646 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z5058 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u29 Z1569 29),Z5822,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2264 u43 43),(R Z7047 u10 10),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3375⟩,⟨⟨(R u71 Z748 71),Z5210,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,Z6350,Z1744,Z1744⟩,⟨(R (R (R Z2480 u16 16) u64 64) u176 176),(R (R Z7163 u10 10) u108 108),(R (R (R Z2480 u16 16) u64 64) u176 176),(R (R (R Z2480 u16 16) u64 64) u176 176)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4484,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5488,Z1088,Z1088⟩,⟨Z1951,(R Z6775 u108 108),Z1951,Z1951⟩,⟨(R u120 Z2858 120),(R Z7524 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4774,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u155 155),Z5687,(R (R (R Z1364 u25 25) u28 28) u155 155),(R (R (R Z1364 u25 25) u28 28) u155 155)⟩,⟨(R u57 Z2091 57),(R Z6895 u10 10),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R Z7714 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z5096 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5868,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2344 u125 125),(R Z7087 u10 10),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3491⟩,⟨⟨Z811,Z5251,Z811,Z811⟩,⟨Z1764,Z6422,Z1764,Z1764⟩,⟨(R u121 Z2548 121),Z7242,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4548,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),Z5596,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1981 7),Z6810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7557 u108 108),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4836,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,Z5725,Z1388,Z1388⟩,⟨(R (R (R Z2161 u10 10) u58 58) u170 170),Z6950,(R (R (R Z2161 u10 10) u58 58) u170 170),(R (R (R Z2161 u10 10) u58 58) u170 170)⟩,⟨Z3256,(R Z7751 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z596 u108 108),(R Z5132 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1650,Z6046,Z1650,Z1650⟩,⟨(R u126 Z2380 126),(R Z7109 u10 10),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3550⟩,⟨⟨Z877,Z5286,Z877,Z877⟩,⟨Z1819,(R Z6534 u28 28),Z1819,Z1819⟩,⟨(R (R Z2637 u52 52) u179 179),Z7307,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4322,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,Z5441,Z942,Z942⟩,⟨(R u116 Z1863 116),(R Z6690 u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7359 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4656,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5632,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,Z6848,Z2024,Z2024⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7605,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z5769,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u107 Z2240 107) u108 108),Z7022,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3322,(R Z7799 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),(R Z5170 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R (R Z6154 u10 10) u108 108),Z1723,Z1723⟩,⟨Z2437,(R Z7145 u10 10),Z2437,Z2437⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1025 29),Z5463,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u117 Z1914 117),(R Z6742 u10 10),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2792 62),(R Z7502 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4756 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 Z1217 120),Z5662,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2067,(R Z6880 u108 108),Z2067,Z2067⟩,⟨(R u121 Z3059 121),Z7673,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,(R Z5063 u84 84),Z499,Z499⟩,⟨Z1586,Z5830,Z1586,Z1586⟩,⟨(R (R Z2316 u61 61) u173 173),(R Z7055 u10 10),(R (R Z2316 u61 61) u173 173),(R (R Z2316 u61 61) u173 173)⟩,Z3384⟩,⟨⟨(R u80 Z791 80),Z5216,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1751,Z6366,Z1751,Z1751⟩,⟨(R u80 Z2489 80),(R (R Z7169 u10 10) u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u150 150),Z5494,(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨(R u117 Z2863 117),(R Z7528 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4779,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z5693,Z1370,Z1370⟩,⟨(R u121 Z2115 121),(R Z6900 u10 10),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),(R Z7733 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140),(R Z5115 u84 84),(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140),(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140)⟩,⟨Z1634,Z5974,Z1634,Z1634⟩,⟨Z2348,(R (R Z7091 u10 10) u108 108),Z2348,Z2348⟩,Z3501⟩,⟨⟨(R u65 Z840 65),Z5257,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6438,Z1788,Z1788⟩,⟨(R (R (R Z2581 u52 52) u58 58) u178 178),Z7259,(R (R (R Z2581 u52 52) u58 58) u178 178),(R (R (R Z2581 u52 52) u58 58) u178 178)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z158,Z4564,Z158,Z158⟩,⟨(R Z1128 u118 118),Z5601,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1990 7),(R Z6814 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7572,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4841,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,Z5731,Z1392,Z1392⟩,⟨(R Z2183 u108 108),Z6976,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3260 u125 125),(R Z7758 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u29 (R u14 Z609 14) 29),(R Z5138 u84 84),(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨Z1659,Z6074,Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R (R Z7118 u10 10) u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3641⟩,⟨⟨Z887,Z5292,Z887,Z887⟩,⟨Z1825,(R Z6550 u28 28),Z1825,Z1825⟩,⟨(R u116 Z2645 116),Z7311,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z5446,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,Z6723,Z1876,Z1876⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7377,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4672,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5638,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R Z6852 u108 108),Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7614 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4887,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u29 Z1555 29),Z5777,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2255,(R Z7031 u108 108),Z2255,Z2255⟩,⟨Z3351,Z7818,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z5176 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6190,Z1729,Z1729⟩,⟨(R u107 Z2444 107),(R Z7149 u10 10),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3753⟩⟩,⟨⟨⟨Z35,Z4450,Z35,Z35⟩,⟨(R u117 Z1056 117),Z5468,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R Z6747 u10 10),Z1928,Z1928⟩,⟨(R (R Z2848 u53 53) u56 56),Z7513,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4761 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1228 120),Z5667,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2072 120),(R Z6887 u10 10),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7691 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z518 u43 43),(R Z5071 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1598,Z5841,Z1598,Z1598⟩,⟨Z2323,(R Z7060 u10 10),Z2323,Z2323⟩,Z3390⟩,⟨⟨(R u80 Z803 80),Z5237,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1756,Z6382,Z1756,Z1756⟩,⟨Z2507,Z7182,Z2507,Z2507⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5502,Z1105,Z1105⟩,⟨Z1965,Z6799,Z1965,Z1965⟩,⟨Z2868,Z7541,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),Z4807,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,Z5701,Z1375,Z1375⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6912,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3231,(R (R Z7737 u28 28) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z575,(R Z5121 u84 84),Z575,Z575⟩,⟨Z1639,Z5994,Z1639,Z1639⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z7097 u10 10) u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3517⟩,⟨⟨(R u65 Z849 65),Z5267,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,Z6498,Z1792,Z1792⟩,⟨(R (R (R Z2586 u52 52) u58 58) u178 178),(R Z7268 u108 108),(R (R (R Z2586 u52 52) u58 58) u178 178),(R (R (R Z2586 u52 52) u58 58) u178 178)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨Z162,Z4582,Z162,Z162⟩,⟨(R u7 Z1137 7),Z5607,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z6829 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z7582,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4848,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1430,Z5738,Z1430,Z1430⟩,⟨(R Z2188 u108 108),Z6986,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7765 u28 28) u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5143 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1672 1),Z6090,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2409,(R Z7123 u10 10),Z2409,Z2409⟩,Z3647⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5301,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R Z6586 u108 108),Z1833,Z1833⟩,⟨(R u116 Z2649 116),Z7326,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z5452,Z971,Z971⟩,⟨(R Z1897 u53 53),(R Z6732 u10 10),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),Z7387,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z247,Z4692,Z247,Z247⟩,⟨Z1183,Z5646,Z1183,Z1183⟩,⟨(R Z2054 u56 56),Z6858,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3033 57),(R Z7627 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z481,Z4893,Z481,Z481⟩,⟨Z1563,Z5788,Z1563,Z1563⟩,⟨Z2259,(R Z7041 u10 10),Z2259,Z2259⟩,⟨Z3357,(R Z7833 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5182 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1739,Z6222,Z1739,Z1739⟩,⟨Z2459,(R (R Z7154 u10 10) u108 108),Z2459,Z2459⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4470,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z5482,Z1077,Z1077⟩,⟨Z1940,Z6765,Z1940,Z1940⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7517,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4767 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5681,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u120 Z2076 120),(R (R Z6891 u10 10) u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u116 Z3115 116),(R Z7701 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z525,(R Z5091 u84 84),Z525,Z525⟩,⟨(R Z1603 u93 93),Z5852,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2334,(R Z7082 u10 10),Z2334,Z2334⟩,Z3427⟩,⟨⟨(R u80 (R Z807 u78 78) 80),Z5245,(R u80 (R Z807 u78 78) 80),(R u80 (R Z807 u78 78) 80)⟩,⟨Z1760,Z6406,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7217 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4532,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,Z5590,Z1113,Z1113⟩,⟨(R Z1974 u118 118),Z6803,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7549,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4828,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,Z5711,Z1379,Z1379⟩,⟨Z2136,(R Z6922 u28 28),Z2136,Z2136⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7743 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u80 Z583 80),(R Z5127 u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1643,Z6010,Z1643,Z1643⟩,⟨(R u62 Z2365 62),(R Z7101 u10 10),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3525⟩,⟨⟨(R u65 Z856 65),Z5272,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),Z6514,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2611 u118 118),Z7278,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨Z166,Z4624,Z166,Z166⟩,⟨(R u7 Z1145 7),Z5612,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z6834,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z7590 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4854,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1443 u90 90),Z5746,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2232 107),(R Z6994 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3302 126),Z7777,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z5150 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R Z6118 u10 10),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u43 43),(R (R Z7130 u10 10) u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3663⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5312,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),Z6618,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2659,Z7334,Z2659,Z2659⟩,Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37179 ok37179)
