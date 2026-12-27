import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 972886381901316166) (lf 57349)) (node (lf 2886000675) (lf 85767678558232) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 9150566939844758159404) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930430971941) (lf 7231979435594699227144) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 7969930279830390702118) (lf 79791760605864921497911300)) (node (lf 11745452195) (lf 981901273039798296) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1035940071326974010) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 909815095054909452) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 112159246352424) (lf 7674737355146901635140) (lf 5436219409)) (node (lf 12416491669) (lf 8486403079600620503068) (lf 12416491669) (lf 12416491669)) (node (lf 119311307530389) (lf 8412670172889455689804) (lf 119311307530389) (lf 119311307530389)) (node (lf 892989) (lf 7453367392674450538516) (lf 892989) (lf 892989))) (node (node (lf 50031738707987) (lf 112155286831115) (lf 50031738707987) (lf 50031738707987)) (node (lf 1441187619047702576) (lf 1035940071326973992) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 120410684874907) (lf 6272568599774962565128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 882793498230161434) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3359067) (lf 7010528450110397169700) (lf 1597573)) (node (lf 55528357437477) (lf 136347495235608) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 981884780365217846) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 8781541966586139164680) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 100064618266648) (lf 891813893100847152) (lf 1269899)) (node (lf 792728653582860428) (lf 85765799608348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1117019159478976570) (lf 7449747535) (lf 7449747535)) (node (lf 17181573296) (lf 7969759128750899150860) (lf 17181573296) (lf 17181573296))) (node (node (lf 3422773267) (lf 94562295316491) (lf 8191327257303536304202) (lf 3422773267)) (node (lf 105015777091751) (lf 8486529180390187106332) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 9150566961834990714964) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 720660612841160726) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 136348770959424) (lf 33537050976269) (lf 33537050976269)) (node (lf 8338874188302428700867) (lf 819749694074175532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 738678308946083848) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 909828290133966874) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 8191327236412815376420) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1026920777309929496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7969930299079227113608) (lf 9150503894947532996662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1108012517094375590) (lf 6124985642184786214924) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7526974222789667537028) (lf 136348770959384) (lf 972881985465417790) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 8043555121041219354652) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1026937269984591936) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8781541968785162420236) (lf 1728691) (lf 1728691))) (node (node (lf 10182981044251920580612) (lf 100064886784054) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399027) (lf 981884780365135912) (lf 34638710399027) (lf 34638710399027)) (node (lf 48934106505241) (lf 96767761621040) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260685) (lf 1071944682311630870) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 116557292945492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 1026915279751823404) (lf 125908377182403) (lf 125908377182403)) (node (lf 778271) (lf 7453223270889304653832) (lf 778271) (lf 778271)) (node (lf 3506491) (lf 882796797167697958) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3359091) (lf 972878685722574886) (lf 1105927)) (node (lf 57727649128487) (lf 125351036977176) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 116553870213178) (lf 1679437) (lf 1679437)) (node (lf 13282196222757367775272) (lf 7453160222693544607756) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1302667) (lf 1026906486007955484) (lf 118759604682840) (lf 1302667)) (node (lf 11215908654132681342992) (lf 954848888547131420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 8486421118188385828936) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 972865490375082004) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 5771837451) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592315) (lf 5771886632) (lf 4362592315) (lf 4362592315)) (node (lf 16644776148) (lf 7969624018563054534664) (lf 16644776148) (lf 16644776148)) (node (lf 3277079) (lf 855766399552307222) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 8486403088396713525292) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 114361558630480) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3244369) (lf 972891879459455056) (lf 548869)) (node (lf 11476967587) (lf 1116978477548142616) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 900819985864540214) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304280612) (lf 7969849198544423469064) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 79174032212100) (lf 3383707) (lf 972868785957175334) (lf 79174032212100)) (node (lf 26941055131661) (lf 119852807929880) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1026937269984591930) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 7010501415318493364236) (lf 1958063) (lf 1958063))) (node (node (lf 14026940557) (lf 125353386082344) (lf 936856481612562500) (lf 14026940557)) (node (lf 11946721428) (lf 8412634117704157593628) (lf 11946721428) (lf 11946721428)) (node (lf 121510599237781) (lf 1035940071327055948) (lf 121510599237781) (lf 121510599237781)) (node (lf 2097372) (lf 7674737328758622568468) (lf 2097372) (lf 2097372))) (node (node (lf 85232590957989897410068490) (lf 9060401216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1026937269984591912) (lf 4765294659) (lf 4765294659)) (node (lf 990912328639266970) (lf 7453160220494521352200) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227943) (lf 999887088542007322) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7010555471708161441828) (lf 1204363)) (node (lf 11611185315) (lf 918828887084204056) (lf 11611185315) (lf 11611185315)) (node (lf 99135164195684672269221896) (lf 7527172402059630149686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108203214782563847118798886) (lf 7969930263337716285448) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 24740957921293) (lf 9328607256) (lf 7969849220534656024624) (lf 24740957921293)) (node (lf 96768634421388) (lf 954848888546983964) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989319) (lf 981894675969933376) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 7010555458514021908492) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 918828887084204043) (lf 999913473465630800) (lf 14161191059)) (node (lf 135802102669479) (lf 918828887084204072) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1026940568519524438) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 8191048005539336503318) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606860) (lf 981894678989979720) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55531042054213) (lf 7822239236948668891180) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 855771899257929736) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 855768598575562778) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 7010528451209908797478) (lf 4630683653)) (node (lf 100617059360931) (lf 112155286781976) (lf 100617059360931) (lf 100617059360931)) (node (lf 972891882211803272) (lf 8486457137089800208438) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 57731273498697) (lf 7010429357724455305228) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 819740903416971292) (lf 936856486981271620) (lf 253969)) (node (lf 11745452199) (lf 819740897981153308) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 125351037157440) (lf 114912858317001) (lf 114912858317001)) (node (lf 958549) (lf 8781650055176219508748) (lf 958549) (lf 958549))) (node (node (lf 10537312389) (lf 100064618528822) (lf 10537312389) (lf 10537312389)) (node (lf 11584834534455804051482) (lf 4295442472) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973385241) (lf 936853183950094398) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 747680008495218710) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489035404) (lf 1035944469373550603) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377215173) (lf 918828887084367916) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967062686) (lf 8781388844198808289288) (lf 14967062686) (lf 14967062686)) (node (lf 3375425) (lf 91270203375654) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3408249) (lf 7231979452087373643814) (lf 581639)) (node (lf 57727112224777) (lf 954873077803057176) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 126450682822714) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040681643) (lf 720660612170072076) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433735) (lf 1116978478823964700) (lf 7969876249829001691198) (lf 1433735)) (node (lf 97318457409680) (lf 1116978477548388380) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 9150539933640156676168) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 828753600833699860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100065692762246) (lf 125351036928011) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576148527) (lf 136347495432232) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 720657313366704136) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 7674737329858134196246) (lf 3490073) (lf 3490073))) (node (node (lf 14966579351) (lf 1117018060974129252) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 8043699245025388494892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024035) (lf 7674638242969750470664) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 130854233047150) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 1071975469308297304) (lf 286739)) (node (lf 12013854883) (lf 4295295000) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 981884780365168694) (lf 57729259986953) (lf 57729259986953)) (node (lf 125909316706469) (lf 7453367386077380771848) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 109960827576454) (lf 3539327) (lf 7010555475006696325162) (lf 109960827576454)) (node (lf 90673421238059478307651620) (lf 1026940568519524376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936861435992506508) (lf 125351037157434) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248936145) (lf 6494001588452941152268) (lf 17248936145) (lf 17248936145))) (node (node (lf 11879587985) (lf 136347495235591) (lf 8191291226307494019142) (lf 11879587985)) (node (lf 11437260579116744491030) (lf 8412670146501176623132) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990910679573217428) (lf 9150566957436944203852) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 210014640521278) (lf 8781541973183208931348) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 120407194820755) (lf 119852807749643) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 125351037157416) (lf 13624713411) (lf 13624713411)) (node (lf 6241869909) (lf 6125012661583527231496) (lf 6241869909) (lf 6241869909)) (node (lf 3375401) (lf 828753601236353050) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597587) (lf 3408225) (lf 855785095276511268) (lf 1597587)) (node (lf 15369347237) (lf 1026915279751708696) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013063) (lf 8412616117599299239990) (lf 119311039013063) (lf 119311039013063)) (node (lf 127008828350631) (lf 8191327221019652587528) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 109960491499544) (lf 8191327243009885143088) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 1035913683047612444) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 954875276826345536) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 101164465848332) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1026915279751708683) (lf 1071978764487688286) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1026915279751708712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 1117018059967332438) (lf 5973401685) (lf 5973401685)) (node (lf 3211529) (lf 101165808402454) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 1117002667811340360) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 8486322023603420708908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 972865489569775624) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 882795697656070180) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 7010555472807673069606) (lf 11074084997)) (node (lf 1035923583015338118) (lf 125351036928024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 1035927976699150390) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731273269289) (lf 7674512144379207122956) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647199) (lf 85766202163211) (lf 972886383511928902) (lf 647199)) (node (lf 16040452263) (lf 7822239228152575868956) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 1035947767908483136) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147479) (lf 747685509006147604) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 1116992772206690358) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575931) (lf 5771837480) (lf 4362575931) (lf 4362575931)) (node (lf 8120901705) (lf 720652915320127496) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 119856096297046) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1026915279751872556) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376104025) (lf 7010510420318724866056) (lf 6376104025) (lf 6376104025)) (node (lf 3506497) (lf 882802294725836848) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1630343) (lf 3506553) (lf 7969849215037097885734) (lf 1630343)) (node (lf 10920940892388331913224) (lf 1035937872303685656) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 59928551661581) (lf 981894675969933370) (lf 59928551661581) (lf 59928551661581)) (node (lf 15973564586) (lf 7010456379322219577356) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695919) (lf 100064886702120) (lf 891817186803892286) (lf 1695919)) (node (lf 1499315) (lf 85767678853148) (lf 1499315) (lf 1499315)) (node (lf 46734814781461) (lf 1117002666804428872) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 792714905257377812) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945346069) (lf 136347495383047) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015575691422) (lf 981894675969933352) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955624935450) (lf 7010429355525432049672) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244315) (lf 7674755344256643710998) (lf 3244315) (lf 3244315))) (node (node (lf 10805821596) (lf 1117019160754192486) (lf 10805821596) (lf 10805821596)) (node (lf 127007083520195) (lf 8043735273822407524396) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789603) (lf 855785093397463048) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 972881983854805054) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 828753601907441700) (lf 1106053)) (node (lf 8338730055520019054755) (lf 5771690008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 900819985864589366) (lf 57730333745221) (lf 57730333745221)) (node (lf 125909249589412) (lf 7674737322161552801800) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 221195) (lf 85771235328024) (lf 7305766430581369323562) (lf 221195)) (node (lf 97318390292645) (lf 1117018059967332376) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1035947767908483130) (lf 1695823) (lf 1695823)) (node (lf 17181819088) (lf 8191102043237306908684) (lf 17181819088) (lf 17181819088))) (node (node (lf 1204243) (lf 819749693805658123) (lf 972886378143219782) (lf 1204243)) (node (lf 11437512784544503480342) (lf 1035913683047989276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106587207) (lf 1035944469373567060) (lf 48934106587207) (lf 48934106587207)) (node (lf 3187075) (lf 936830093333495828) (lf 3187075) (lf 3187075))) (node (node (lf 981870491076804746) (lf 126450682822667) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161600707) (lf 1117012562409111592) (lf 14161600707) (lf 14161600707)) (node (lf 761933) (lf 7010456377123196321800) (lf 761933) (lf 761933)) (node (lf 3195179) (lf 8191102050933888303130) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3539297) (lf 855774096133701668) (lf 872488965)) (node (lf 30239724216359) (lf 900819985864507416) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 918834385313693750) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479093893) (lf 125353386082328) (lf 882809992917844030) (lf 112710479093893)) (node (lf 7449468971) (lf 774704902110019612) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1035940071326974016) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 855760901994168332) (lf 2023635) (lf 2023635))) (node (node (lf 15944596496403) (lf 100059450884103) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 900819985864507432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 666609718516678668) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 936836693490270230) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 1035940073541779532) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 918828887084318764) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087583) (lf 6125057697579801018376) (lf 6376087583) (lf 6376087583)) (node (lf 3522871) (lf 90170691747876) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 882806693175001126) (lf 13221601413)) (node (lf 26940786663461) (lf 112155286831128) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980291) (lf 9150566945342316298294) (lf 13758980291) (lf 13758980291)) (node (lf 66527500509225) (lf 8781316788803793485836) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187975) (lf 954848891969896476) (lf 972888582535184458) (lf 1187975)) (node (lf 35737416605737) (lf 9150404801462079504412) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 1117019159478976576) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 882793497827508244) (lf 974903) (lf 974903))) (node (node (lf 47832447000599) (lf 112155286781959) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 136347495383080) (lf 4362575901) (lf 4362575901)) (node (lf 103972048106303450790821912) (lf 6493884492663606050824) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326229) (lf 7305766419586253045782) (lf 3326229) (lf 3326229))) (node (node (lf 10805829787) (lf 136348502523990) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 7822320301741961707564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520355475536) (lf 8191102041038283653128) (lf 193520355475536) (lf 193520355475536)) (node (lf 3195205) (lf 96767761514544) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 7674737338654227218470) (lf 40133852274697)) (node (lf 10994466657705893576714) (lf 1026932871938015256) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939107644646129676) (lf 954875276826345530) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 765699906978791436) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 4295294987) (lf 936853183077679166) (lf 3288473613)) (node (lf 12282388627) (lf 1116978477548437532) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 9150611991234194735176) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153058410315055288) (lf 101165002719252) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1261056275853262856) (lf 109960223064128) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015575691422) (lf 954875276826345512) (lf 105015575691422) (lf 105015575691422)) (node (lf 121510733439179) (lf 7969660047360073564168) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391773) (lf 999881587628425238) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 85766202163224) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 1035922479141011500) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859779) (lf 936849886690279432) (lf 1859779) (lf 1859779)) (node (lf 3293515) (lf 972885282389688388) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 108862389420102) (lf 90117)) (node (lf 3422871587) (lf 981870486713761816) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 8486529189186280128556) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139018789) (lf 7305766411889671651336) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 936839988938145830) (lf 79791760605869319544422404)) (node (lf 783720904639398026) (lf 1026937269984591896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849541) (lf 1117004865827602490) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648378493358686254) (lf 936836692819181580) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 9731940489) (lf 116557292929064) (lf 7969885260326791331908) (lf 9731940489)) (node (lf 12349489316) (lf 9150485866255372320796) (lf 12349489316) (lf 12349489316)) (node (lf 121510330785941) (lf 8486457149184428113996) (lf 121510330785941) (lf 121510330785941)) (node (lf 761917) (lf 7674728321559367811092) (lf 761917) (lf 761917))) (node (node (lf 85231410240267290920763402) (lf 112159514787904) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 1117004865827602472) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253867210) (lf 828744803935240200) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227941) (lf 891800697484918810) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3391835) (lf 7969759141945038684196) (lf 1138823)) (node (lf 55528357404677) (lf 94561892663320) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729796874249) (lf 1026920777310011446) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 7674755336560062316552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 100064886702104) (lf 972878686393663536) (lf 1400971)) (node (lf 96768634470564) (lf 85766202261532) (lf 96768634470564) (lf 96768634470564)) (node (lf 5302214727) (lf 918844280247222336) (lf 5302214727) (lf 5302214727)) (node (lf 974965) (lf 8191120057635816423436) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 900814492534374444) (lf 972888577166475338) (lf 10134659219)) (node (lf 105015777091735) (lf 94561892663336) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 8486529211176512684116) (lf 52232641470535) (lf 52232641470535)) (node (lf 3318163) (lf 6125012669280108625942) (lf 3318163) (lf 3318163))) (node (node (lf 10478020865789331144716) (lf 954873081225707592) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 819749694476828716) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 747685508200841224) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 101165405372442) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 972867686445547556) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 1035927976698888216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936859236700815496) (lf 954863182332723254) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720617126) (lf 6272559594774731063308) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046280383705464964) (lf 85770966990876) (lf 999903583229689918) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 8412490002516081475612) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1035944469373550656) (lf 1712209) (lf 1712209)) (node (lf 135255098540210) (lf 8781559983183671934988) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537312403) (lf 900819990092513334) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399003) (lf 1026920777309929512) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882073) (lf 111061412782154) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 6494001593950499291158) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 981901273039798283) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747322053) (lf 1035922479140782124) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 7674584199774221926408) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 891803996422455334) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3391859) (lf 999900283486847014) (lf 73735)) (node (lf 57727112241161) (lf 126450682822680) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 5771886650) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196222757233557544) (lf 7674521151578461880332) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1433739) (lf 1035913685262712860) (lf 122058139566174) (lf 1433739)) (node (lf 11215908654132681310224) (lf 85767678803996) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698586323) (lf 9150503904843137646664) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 999887088139354132) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 9328836666) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 119852807749672) (lf 4362592311) (lf 4362592311)) (node (lf 136354006204616) (lf 630578721601978376) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293463) (lf 7453367393773962166294) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 1035953267681312868) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 9150485875051465343020) (lf 1630279) (lf 1630279)) (node (lf 6778806339) (lf 8191120055436793167880) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 118759605141592) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 114359947558992) (lf 155659)) (node (lf 12013838499) (lf 94560953106456) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 918834384642457654) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678058756990325784612) (lf 8191210127429340741640) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 900799099506311300) (lf 3408255) (lf 999890383721447462) (lf 900799099506311300)) (node (lf 24741897609229) (lf 125351037157400) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1035944469373550650) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 7969732107153134878732) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 125353654517800) (lf 972885278631592004) (lf 10805715081)) (node (lf 12349374612) (lf 9150503880653881835548) (lf 12349374612) (lf 12349374612)) (node (lf 119311307415701) (lf 1117004865827684428) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449862207) (lf 7969885233938512265236) (lf 7449862207) (lf 7449862207))) (node (node (lf 87421711769747) (lf 5771886603) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 1035944469373550632) (lf 5033730115) (lf 5033730115)) (node (lf 999919527894007962) (lf 7969669054559328321544) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 87971265839130) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3539291) (lf 7969786163542802956324) (lf 1335435)) (node (lf 125905692565667) (lf 954857684640038936) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 7822320307239519846454) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214755541699262988326) (lf 8191291192222633558024) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42333143965709) (lf 9060220952) (lf 855780693203468336) (lf 42333143965709)) (node (lf 1433647) (lf 85767678656540) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1026930672914726976) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 7969786150348663422988) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 918828891312324652) (lf 1071971067906293840) (lf 10403111059)) (node (lf 135802102669463) (lf 954857684640038952) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1035947767908483158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 738678309885607958) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 981894679258415176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 819749695953223724) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 882793497022201864) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 972862188887408666) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 7453250308979743342630) (lf 4630814725)) (node (lf 127005875298467) (lf 116553870163992) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 9150539923744552026166) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 7231790286609372577804) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647185) (lf 85765799510027) (lf 972885284000301124) (lf 647185)) (node (lf 12819226795) (lf 819740898383806492) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 126450683002944) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 720658413683654676) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 981884780365135883) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455803985946) (lf 109955995090984) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426865737) (lf 5460866824533992112136) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 7674638250666331865110) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 954857684640202796) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610177917086) (lf 6272640657369000624136) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408193) (lf 972870988738527274) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 3424633) (lf 7305766428382346068006) (lf 1122439)) (node (lf 57727649128457) (lf 109956934729752) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 136347495432250) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 6125012663782550487052) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695879) (lf 94567328481320) (lf 882809987549134910) (lf 1695879)) (node (lf 1466419) (lf 900805692213428252) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 981894675970048072) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 7305658332095684329492) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100066162565254) (lf 125353654517818) (lf 100066162565254) (lf 100066162565254)) (node (lf 4228341815) (lf 918844280247222312) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 6124985639985762959368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 7969885235038023893014) (lf 3522841) (lf 3522841))) (node (node (lf 14966841503) (lf 1117018061242564708) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 8412634126500250615852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023779) (lf 7969786148149640167432) (lf 15504023779) (lf 15504023779)) (node (lf 3424585) (lf 882809991307231294) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 122056528953438) (lf 548883)) (node (lf 15235080355) (lf 109955994943512) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 1026920777309962294) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369781444) (lf 7674728314962298044424) (lf 15369781444) (lf 15369781444))) (node (node (lf 109960827576452) (lf 9059893259) (lf 7969786166841337839658) (lf 109960827576452)) (node (lf 90673421238059478307651596) (lf 1035947767908483096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990906280989769868) (lf 126450683002938) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17248936113) (lf 828753600296828940) (lf 17248936113) (lf 17248936113))) (node (node (lf 14027071633) (lf 136348502523944) (lf 936857581124190278) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 9150539909450900865052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 972894631594852500) (lf 9150611993433217990732) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 210014103650366) (lf 7674755343157132083220) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 711654513434574986) (lf 119856096297024) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161584323) (lf 126450683002920) (lf 14161584323) (lf 14161584323)) (node (lf 6241869901) (lf 6272586614173472079880) (lf 6241869901) (lf 6241869901)) (node (lf 3457321) (lf 7010510430214329516058) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3440993) (lf 101166076461092) (lf 1597603)) (node (lf 15369281669) (lf 1116987273641295896) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614601) (lf 8486403093894271664182) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941383) (lf 972852293282758664) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 112159246352408) (lf 972874283515314224) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1116978477548240924) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 112155958018112) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 7305766414088694906892) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1026915282369413164) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1116987273641295912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1117019159478976598) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 855771900197453846) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 1117002668079775816) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926681115941660810297348) (lf 9150404810258172526636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376087639) (lf 999887087334047752) (lf 6376087639) (lf 6376087639)) (node (lf 3408183) (lf 891802896910827556) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 7969786164642314584102) (lf 13221568645)) (node (lf 1035927981061849222) (lf 126450682773528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 1116992771199778870) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 7969660049559096819724) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 85771235622940) (lf 999907981276201030) (lf 647215)) (node (lf 16040583343) (lf 8043600157037493141532) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 1117012562409111616) (lf 14027432081) (lf 14027432081)) (node (lf 8121147447) (lf 765699907515662356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 4295442443) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 119852807700520) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 6051162634893771505672) (lf 5973286937) (lf 5973286937)) (node (lf 3178773) (lf 972878684648833046) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 125353386082390) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1035922479140831276) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376071249) (lf 7305658325498614562824) (lf 6376071249) (lf 6376071249)) (node (lf 3522881) (lf 891809493980594224) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3539321) (lf 8191210143922015158310) (lf 1122313)) (node (lf 1400875) (lf 1117002666804314136) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1026930672914726970) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15168258218) (lf 7453178237092054122508) (lf 15168258218) (lf 15168258218))) (node (node (lf 7600842271574581133446) (lf 3892641803) (lf 909831585313407038) (lf 7600842271574581133446)) (node (lf 1466531) (lf 981870486714056732) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 8486484168583169130568) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 891813891221798932) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945346057) (lf 136348502523962) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819284142) (lf 1026930672914726952) (lf 12819284142) (lf 12819284142)) (node (lf 12765561280206010400794) (lf 7305577260705321746440) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277083) (lf 7969930271034297679894) (lf 3277083) (lf 3277083))) (node (node (lf 88521290514576) (lf 85764591550488) (lf 88521290514576) (lf 88521290514576)) (node (lf 927851487757353094) (lf 9150539918246993887276) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1892579) (lf 882806691161735176) (lf 1892579) (lf 1892579)) (node (lf 3195211) (lf 999903581619077182) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8191102056431446442020) (lf 1138821)) (node (lf 1351717) (lf 119852807553048) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 918834384642506806) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369535652) (lf 7969885227341442498568) (lf 15369535652) (lf 15369535652))) (node (node (lf 352267) (lf 9060024344) (lf 855777394668585002) (lf 352267)) (node (lf 97318390292621) (lf 1117019159478976536) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1117012562409111610) (lf 5436465227) (lf 5436465227)) (node (lf 17181819056) (lf 747674510937079820) (lf 17181819056) (lf 17181819056))) (node (node (lf 1543675923) (lf 94561892663303) (lf 999907975907491910) (lf 1543675923)) (node (lf 105015777091763) (lf 8412697168098940895260) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106587159) (lf 1117009263874195540) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 972858890352525332) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 126453166161984) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 1035953265466703912) (lf 15235342531) (lf 15235342531)) (node (lf 761885) (lf 7453178234893030866952) (lf 761885) (lf 761885)) (node (lf 3244331) (lf 6494019610548032061466) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 7969885242734605287460) (lf 1409359877)) (node (lf 56628003282983) (lf 954863182198259736) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502109321) (lf 8043699250522946633782) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720846534) (lf 5682263784414951669772) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112711552835717) (lf 126452897726488) (lf 891817192172601406) (lf 112711552835717)) (node (lf 4228243495) (lf 7379472334386467536924) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1117004865827602496) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7453376395475658784780) (lf 2023603) (lf 2023603))) (node (node (lf 46731190542357) (lf 100059450884107) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 918834384642424872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 87970326421516) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 972865490509299734) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 1035940071326973963) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907571876035) (lf 954857684640153644) (lf 125907571876035) (lf 125907571876035)) (node (lf 778327) (lf 6272631650169745866760) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 792724804620124198) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 891813892429758502) (lf 11074183301)) (node (lf 22542605918217) (lf 116553870213144) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698520779) (lf 8486529194683838267446) (lf 14698520779) (lf 14698520779)) (node (lf 13282196222757368004680) (lf 6272568601973985820684) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1302673) (lf 85770967367708) (lf 111063023288394) (lf 1302673)) (node (lf 35737416605713) (lf 85766202408988) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 7822338331533634011208) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 891800697082265620) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 112155286781963) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 109955995140136) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026697) (lf 7231754255613330292744) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162391) (lf 7674701301061115166742) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 1026940568519524363) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 900814489246040108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520355442768) (lf 747672311913824264) (lf 193520355442768) (lf 193520355442768)) (node (lf 3227973) (lf 104465953980478) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 7969885243834116915238) (lf 40134926082057)) (node (lf 10994520702000933650442) (lf 1035940071326973976) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114897932) (lf 112155958018106) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639370194458083372) (lf 855771899526365196) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 5435957261) (lf 9328656424) (lf 8191327250706466537534) (lf 5435957261)) (node (lf 12416606373) (lf 7527172387765978988572) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726246480931749908) (lf 9150620998433449492552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905708208312) (lf 7674701299961603538964) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1261056275853246472) (lf 109955995140107) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015575691422) (lf 112155958018088) (lf 105015575691422) (lf 105015575691422)) (node (lf 121510733373595) (lf 666607518621007880) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 747685509408800794) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 900805692213133336) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1116987273641639980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859747) (lf 972878683709308936) (lf 1859747) (lf 1859747)) (node (lf 3342667) (lf 999906880153960516) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 972888580924571722) (lf 155653)) (node (lf 6644097059) (lf 1026906483658555416) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 9150611975841031946284) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162274341) (lf 7453340364479616499720) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 79791760605869320014209030) (lf 3539325) (lf 8781587019075087368230) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 1035944469373550616) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 116554004594746) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 972865489838211084) (lf 1958119) (lf 1958119))) (node (node (lf 10805715085) (lf 116553870016523) (lf 891820485338775620) (lf 10805715085)) (node (lf 12349489300) (lf 7822338307344378200092) (lf 12349489300) (lf 12349489300)) (node (lf 117112149942421) (lf 9150539935839179931724) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711431637323710524) (lf 7969876226739257507860) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85232590831888008332066826) (lf 116557292929088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223011888) (lf 116554004594728) (lf 175926223011888) (lf 175926223011888)) (node (lf 999920078253867162) (lf 7010438362724686807048) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162407) (lf 936836693758705690) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3440987) (lf 765702103586127908) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 94562295316504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 1035927976698970166) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808136231) (lf 7969903241739952013320) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 9060171800) (lf 101166881767472) (lf 1663115)) (node (lf 96768634470540) (lf 900805692213231644) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989323) (lf 954873077803057216) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 765688909446594572) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 900814492802809900) (lf 8191327260602071187536) (lf 10403094675)) (node (lf 135802505339063) (lf 94562295316520) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 9150611997831264501844) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 6272586621870053474326) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 109960223178824) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 7379517379178834346028) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 792721504474628104) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 7453340374375221149722) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 1071946878650482724) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 4295442456) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972888033719779464) (lf 8043735279319965663286) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870067985174806694) (lf 6493920523659648335884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 85771235426332) (lf 104465953521726) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 8486276978811053899804) (lf 12819243183) (lf 12819243183)) (node (lf 5436448841) (lf 1117009263874179136) (lf 5436448841) (lf 5436448841)) (node (lf 991349) (lf 8191327223218675843084) (lf 991349) (lf 991349))) (node (node (lf 117108525670547) (lf 900819990360948790) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 1035927976698888232) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 101166210785318) (lf 5973385289) (lf 5973385289)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084556) (lf 1026937269984591883) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840344261) (lf 1116987273641410604) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967062734) (lf 8191093033839028895752) (lf 14967062734) (lf 14967062734)) (node (lf 3309887) (lf 972868789715271718) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3252619) (lf 101166210678822) (lf 188423)) (node (lf 26940786647049) (lf 136347495432216) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162635) (lf 119852807749690) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040878283) (lf 8191029985643268849676) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695883) (lf 1035913683047514123) (lf 7305793463174249873470) (lf 1695883)) (node (lf 11879702701) (lf 981870486714007580) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 954873077937373256) (lf 14295916739) (lf 14295916739)) (node (lf 136356019617974) (lf 87970863185940) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 819742003734659206) (lf 119852807700491) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 125351036977192) (lf 4362592303) (lf 4362592303)) (node (lf 16644776136) (lf 5534689829625983565832) (lf 16644776136) (lf 16644776136)) (node (lf 3326231) (lf 7674728322658879438870) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 1035953265466703883) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 7822338316140471222316) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778806307) (lf 828759097586614280) (lf 6778806307) (lf 6778806307)) (node (lf 3260743) (lf 122058140024926) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 999917875270238296) (lf 286731)) (node (lf 15235063971) (lf 100059182333976) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 954863182198292534) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076771388835266596) (lf 855758702970912776) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 900799099506311300) (lf 3441023) (lf 8781650069469870669862) (lf 900799099506311300)) (node (lf 26941055082509) (lf 126450683002904) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1117009263874179130) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 738667311682322444) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 126452897726504) (lf 7969903275824812474438) (lf 11879456905)) (node (lf 1499191) (lf 954848888681562140) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 8412697194487219961932) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652382) (lf 8191246162823429537812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407194837147) (lf 9328836672) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 1117009263874179112) (lf 5033746499) (lf 5033746499)) (node (lf 1810525) (lf 8191029983444245594120) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 1071944682580066330) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3318163) (lf 792723701350400036) (lf 1597579)) (node (lf 15369281699) (lf 94563771711512) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125765) (lf 900819986804178998) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526599) (lf 936823496263729160) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 4295163915) (lf 7674737344151785357360) (lf 42334217805837)) (node (lf 3288719403) (lf 981870486713860124) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1035937872303685696) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 792710507210866700) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 954857684640038923) (lf 999917871512141912) (lf 12013723795)) (node (lf 100617327796375) (lf 94563771711528) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 1117012562409111638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 747685509140365334) (lf 3383707) (lf 3383707))) (node (node (lf 10478164998020038557708) (lf 1035937874518523976) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 55531042021381) (lf 8043600165833586163756) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832738461) (lf 891800696276959240) (lf 14832738461) (lf 14832738461)) (node (lf 3326257) (lf 747687708834709540) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 8191120071929467584550) (lf 9463472261)) (node (lf 127005875364007) (lf 5771837464) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 981884780365398070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 7305577262904345001996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253963) (lf 85771235573788) (lf 107764488405060) (lf 253963)) (node (lf 16040452267) (lf 7379517370382741323804) (lf 16040452267) (lf 16040452267)) (node (lf 14027448521) (lf 136347495612480) (lf 14027448521) (lf 14027448521)) (node (lf 991351) (lf 7010438369321756573716) (lf 991351) (lf 991351))) (node (node (lf 14295474325) (lf 981884783653765174) (lf 14295474325) (lf 14295474325)) (node (lf 11584825526706189451290) (lf 112155286781992) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48933972287513) (lf 5534653800828964536328) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260687) (lf 792716004769005590) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 119855827861590) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 94563771875372) (lf 125907571875973) (lf 125907571875973)) (node (lf 14966964382) (lf 6494001586253917896712) (lf 14966964382) (lf 14966964382)) (node (lf 3440961) (lf 999892586502799402) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3449251) (lf 7453340380972290916390) (lf 1237127)) (node (lf 10920940892388331929636) (lf 981894675969933336) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162629) (lf 954873077803057210) (lf 59928820162629) (lf 59928820162629)) (node (lf 15973761226) (lf 6272586616372495335436) (lf 15973761226) (lf 15973761226))) (node (node (lf 1433759) (lf 100064618266664) (lf 7674737351848366751806) (lf 1433759)) (node (lf 3959873587) (lf 918820090991345692) (lf 3959873587) (lf 3959873587)) (node (lf 981901281160872082) (lf 1026930672914841672) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1693419988264583256) (lf 747678908983590932) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 819742003734659206) (lf 126450682773515) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309039) (lf 954873077803057192) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625001034) (lf 6493920521460625080328) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395))) (node (node (lf 88521290514576) (lf 1117019160485757030) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768226848774) (lf 8486421102795223040044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876195) (lf 792708308187611144) (lf 1876195) (lf 1876195)) (node (lf 3457353) (lf 909831589071503422) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 130852622024808) (lf 548899)) (node (lf 12013887651) (lf 112155286634520) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 1035927976698921014) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369781412) (lf 7969876220142187741192) (lf 15369781412) (lf 15369781412))) (node (node (lf 1138699) (lf 9060401163) (lf 792726999885283370) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1117012562409111576) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 136347495612474) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040730801) (lf 7010510422517748121612) (lf 16040730801) (lf 16040730801))) (node (node (lf 14027202705) (lf 136348770959400) (lf 8781587036667273412678) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 981870486714236956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990909030104334484) (lf 9150621000632472748108) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105593) (lf 909808495569223700) (lf 2105593) (lf 2105593))) (node (node (lf 8043492070650799079562) (lf 125351036977163) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 136347495612456) (lf 15235326147) (lf 15235326147)) (node (lf 6241869853) (lf 6493947543058389352456) (lf 6241869853) (lf 6241869853)) (node (lf 3522857) (lf 7305658335394219212826) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7674701308757696561188) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 100059450884120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 9150485880549023481910) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805726941351) (lf 999873891047030792) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 116557292929048) (lf 8781623053369664536624) (lf 112711552868493)) (node (lf 3154468903) (lf 6715389547731715719196) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 981896874993221696) (lf 16040730831) (lf 16040730831)) (node (lf 13651122103079349665842) (lf 7453340366678639755276) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7748434236364146507923) (lf 1035922479140667403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 100059450884136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 8486529214475047567450) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 882793497961725974) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 981896874993221643) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943860034904068) (lf 94562295431212) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376087631) (lf 87970057879560) (lf 6376087631) (lf 6376087631)) (node (lf 3424567) (lf 972867690203643940) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 792724800862027814) (lf 10000375941)) (node (lf 1035927981531652230) (lf 136347495383064) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893214411) (lf 8412697182392592056374) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 8191020978444014092300) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 900805696441352220) (lf 108864000032838) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8412535038512355262492) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 1035953265466703936) (lf 14027399313) (lf 14027399313)) (node (lf 974951) (lf 101165808386068) (lf 974951) (lf 974951))) (node (node (lf 30238650343447) (lf 9328656442) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 125351036928040) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 6124949611188743929864) (lf 8120901657) (lf 8120901657)) (node (lf 3195157) (lf 999900282413105174) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 126452897726550) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 1116987273641459756) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585318752055656528) (lf 7674593206973476683784) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3547567) (lf 936845490254381104) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 855775195645329446) (lf 40133852209157)) (node (lf 32438613270563) (lf 954875276826345496) (lf 32438613270563) (lf 32438613270563)) (node (lf 100344237589254090412032012) (lf 1035937872303685690) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 8191048000041778364428) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 9328607272) (lf 7969930293024530235454) (lf 1187857)) (node (lf 1466515) (lf 1026906483658850332) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400632900) (lf 9150566955237920948296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140754200477912) (lf 972878684514615316) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48929945329673) (lf 136347495383051) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819284126) (lf 1035937872303685672) (lf 12819284126) (lf 12819284126)) (node (lf 12765570287405265141786) (lf 7453151213295266594824) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 936831192845123606) (lf 3293467) (lf 3293467))) (node (node (lf 10805821584) (lf 774704900767711256) (lf 10805821584) (lf 10805821584)) (node (lf 8486430125394151096454) (lf 981879282807259180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 891813890416492552) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 104464342908990) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 747687705076613156) (lf 1204357)) (node (lf 55528088969251) (lf 125351036780568) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729259970569) (lf 954863182198341686) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 9328459800) (lf 972870984980430890) (lf 614411)) (node (lf 95119232770189) (lf 774704900767809564) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 1035953265466703930) (lf 5436465223) (lf 5436465223)) (node (lf 15973613744) (lf 7010528436916257636364) (lf 15973613744) (lf 15973613744))) (node (node (lf 1812111379) (lf 94561892663307) (lf 8781650087062056714310) (lf 1812111379)) (node (lf 101717107957927) (lf 8486484144393913319452) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 8412697198885266473044) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 999880488116797460) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 136348502523968) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 1117018059967332392) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 7674539163777948139528) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 828755800259641370) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 7969930278730879074340) (lf 2483101701)) (node (lf 56628540153895) (lf 100061329932312) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013001) (lf 8412634131997808754742) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108016365720846502) (lf 720657313635139596) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552966797) (lf 126450682494987) (lf 909831590682116158) (lf 112711552966797)) (node (lf 7449468967) (lf 7527046286976412385308) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 116554004594752) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7969885229540465754124) (lf 1859795) (lf 1859795))) (node (node (lf 10182728842672787832836) (lf 100064886734902) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 954863182198259752) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 792710508083281932) (lf 5973401625) (lf 5973401625)) (node (lf 3195149) (lf 999887088273571862) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1117004865827602439) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 94563771826220) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376054815) (lf 6493992579054663139336) (lf 6376054815) (lf 6376054815)) (node (lf 3391803) (lf 101166211137574) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 909828290939273254) (lf 13221666949)) (node (lf 57727112241189) (lf 5771886616) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504387) (lf 109955995140154) (lf 14698504387) (lf 14698504387)) (node (lf 13282128667113555558440) (lf 7010438364923710062604) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1433745) (lf 85771235803164) (lf 972891881070067792) (lf 1433745)) (node (lf 35737416572945) (lf 900805692213379100) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107603027) (lf 918844280918343752) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 909815095591780372) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 112159514787898) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 112155286831144) (lf 1564735) (lf 1564735)) (node (lf 136354006204616) (lf 7453115184498247565320) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211543) (lf 7969849206241004863510) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 1035947767908483083) (lf 12819112095) (lf 12819112095)) (node (lf 8412670170696942895236) (lf 8043681230626878980140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 193520221225040) (lf 8781397851398063046664) (lf 193520221225040) (lf 193520221225040)) (node (lf 3342661) (lf 107764488863812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 8191246172719034187814) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 1117004865827602456) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 981896874993221690) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 882793497290637324) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 109960223064104) (lf 972881980096708670) (lf 3288473609)) (node (lf 12416606357) (lf 7822320292945868685340) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400518164) (lf 954875276960628812) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754200232120) (lf 7969849205141493235732) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1269787) (lf 112155286831111) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 981896874993221672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610245066955) (lf 5682272789415183171592) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 765699907918315546) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 918820090991050776) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 8412697176895033917484) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 999900281473581064) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 107762877792324) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 999910178688843850) (lf 286725)) (node (lf 11208532131) (lf 1035913683047514136) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 100059853570102) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304280644) (lf 7674701293364533772296) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 110510650499205) (lf 3359103) (lf 8191327237512327004198) (lf 110510650499205)) (node (lf 26941055131685) (lf 1117009263874179096) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 981901273039798330) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958095) (lf 87970326315020) (lf 1958095) (lf 1958095))) (node (node (lf 11879456909) (lf 9060401192) (lf 7969930296323065118788) (lf 11879456909)) (node (lf 101167016476820) (lf 8043699236229295472668) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510599237829) (lf 981896874993303628) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105565) (lf 882786897804951572) (lf 2105565) (lf 2105565))) (node (node (lf 85232590957989897477251082) (lf 116553870213131) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 981901273039798312) (lf 1597507) (lf 1597507)) (node (lf 999920078253801626) (lf 7305586267904576503816) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 972865490777735194) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3473755) (lf 828759099465662500) (lf 1597575)) (node (lf 10773348921001831055364) (lf 900814488306286616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485877828) (lf 1116992771199598646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214782563847118798918) (lf 909801898499457032) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3892510731) (lf 7674701315354766327856) (lf 1155085)) (node (lf 95119165653132) (lf 918820090991149084) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731147) (lf 109956934729792) (lf 7449731147) (lf 7449731147)) (node (lf 958515) (lf 8781415867995595816972) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 918828891043889196) (lf 972891875701358672) (lf 12013707411)) (node (lf 101717107859607) (lf 900814488306286632) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 9150621005030519259220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 7010456384819777716246) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020038606868) (lf 109960491614280) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 55530505183301) (lf 7527091331768779194412) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853149) (lf 101165808287752) (lf 14832853149) (lf 14832853149)) (node (lf 3178801) (lf 8191210137324945391642) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 828755801064947750) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 109955995090968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819656) (lf 8412670160794827784246) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500755045) (lf 828743704692031500) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 819740903148535836) (lf 891820490707484740) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 9150359765465805717532) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 119852807929920) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958565) (lf 972854492306014220) (lf 958565) (lf 958565))) (node (node (lf 14295408787) (lf 954863185621057590) (lf 14295408787) (lf 14295408787)) (node (lf 11584834534455804051498) (lf 1116992771199516712) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120901717) (lf 91267317694502) (lf 8120901717) (lf 8120901717)) (node (lf 3162383) (lf 7010510428015306260502) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 1035944471588290644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342661) (lf 900814488306450476) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610177917086) (lf 738665112659066888) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 999890387479543846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3375481) (lf 1071957877524906022) (lf 319495)) (node (lf 57727649128485) (lf 918844280247222296) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921869) (lf 125351036977210) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040878251) (lf 8781325796003048243212) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 7674728344649111994430) (lf 1302663)) (node (lf 11879686289) (lf 1026906483658801180) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 8486457146985404858440) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 6494001592850987663380) (lf 2039929) (lf 2039929))) (node (node (lf 86871553228934) (lf 119856096297018) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592287) (lf 126450682822696) (lf 4362592287) (lf 4362592287)) (node (lf 136354006204616) (lf 5682263782215928414216) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424537) (lf 7969876227838769135638) (lf 3424537) (lf 3424537))) (node (node (lf 12819095703) (lf 1035953267949748324) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 918828887755554860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913024067) (lf 7010555456314998652936) (lf 6913024067) (lf 6913024067)) (node (lf 3293511) (lf 12349341800) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 118757994070104) (lf 548875)) (node (lf 11476983971) (lf 3892641816) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 100061329965110) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304034852) (lf 7305793433487435923464) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 109960357789828) (lf 3506559) (lf 1071947978162110502) (lf 109960357789828)) (node (lf 90671650296583557193433100) (lf 136347495612440) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990906280989769924) (lf 119852807929914) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911023) (lf 6272640659568023879692) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940553) (lf 126453166161960) (lf 7969930297422576746566) (lf 14026940553)) (node (lf 34638307581975) (lf 8043735265026314502172) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217476) (lf 8486484170782192386124) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014640652350) (lf 891794097059708948) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120407060603027) (lf 119855827861568) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 119852807929896) (lf 13356277955) (lf 13356277955)) (node (lf 761947) (lf 675614717875765256) (lf 761947) (lf 761947)) (node (lf 3326247) (lf 6272640667264605274138) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8781442902787499622436) (lf 1335443)) (node (lf 11611185285) (lf 981879282806915096) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 8043681236124437119030) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526567) (lf 8781587002582412951560) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 109960223064088) (lf 7969885249331675054128) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1026906483658653724) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1117002666804314176) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 981879282806915083) (lf 1071975465952804952) (lf 14161207443)) (node (lf 135802505322663) (lf 981879282806915112) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1035953265466703958) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 792721505414152214) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 1035937872303685643) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926090784102505085681668) (lf 8412535047308448284716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 995415378645057692) (lf 936836692550746120) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3277107) (lf 792723705108496420) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 828759099599880230) (lf 10000343173)) (node (lf 819750800901554310) (lf 119852807700504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175202411205714526218) (lf 1026920777310191670) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500754985) (lf 7453151215494289850380) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385035) (lf 85770967187484) (lf 936857586492899398) (lf 385035)) (node (lf 12819226791) (lf 7527091322972686172188) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 1026940568519524416) (lf 14027432137) (lf 14027432137)) (node (lf 8121147495) (lf 693635713455046676) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 1035927979182309430) (lf 14295408773) (lf 14295408773)) (node (lf 11584834533905444192282) (lf 116553870164008) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426865689) (lf 5682227753418909384712) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293455) (lf 855785094336987158) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 119852807929867) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 981879282807078956) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610177917086) (lf 828753600028393480) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473729) (lf 101166882226224) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 3473785) (lf 7674701309857208188966) (lf 1368199)) (node (lf 10920940888539839889416) (lf 1026930672914726936) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388872717) (lf 109956934729786) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973761194) (lf 828747003226963980) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695903) (lf 100059182333963) (lf 7969885257028256448574) (lf 1695903)) (node (lf 11289668611578869858322) (lf 954848888547180572) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1744981) (lf 1035937872303800392) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 7674638249566820237332) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 13745439023113) (lf 126453166161978) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 109956934729768) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765570287955625000986) (lf 828743704423596040) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195163) (lf 891795196571336726) (lf 3195163) (lf 3195163))) (node (node (lf 88521290514576) (lf 1117019159478976523) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 9150503889449974857772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 8781442887394336833544) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 936853186835775550) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 116553870016536) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1116992771199549494) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909249589412) (lf 882780300735184904) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 106507) (lf 85770966892568) (lf 101166479114282) (lf 106507)) (node (lf 90673421238059478307602444) (lf 1035953265466703896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989720716) (lf 1026940568519524410) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17248690353) (lf 7453232280287582666764) (lf 17248690353) (lf 17248690353))) (node (node (lf 7674638256168252833928) (lf 819749693805658119) (lf 8191327255104513048646) (lf 7674638256168252833928)) (node (lf 11437512780695877238806) (lf 1026906483659030556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990910679573102740) (lf 1026937269984608340) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3162371) (lf 7969930269934786052116) (lf 3162371) (lf 3162371))) (node (node (lf 981871590655615114) (lf 125353654517824) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13624729795) (lf 1026940568519524392) (lf 13624729795) (lf 13624729795)) (node (lf 761941) (lf 828747002958528520) (lf 761941) (lf 761941)) (node (lf 3162411) (lf 7453232287984164061210) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3514795) (lf 7969849213937586257956) (lf 1089541)) (node (lf 1368103) (lf 100059853537304) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 7822338321638029361206) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143297191) (lf 1071931485487693832) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 9060401176) (lf 1071953475720249392) (lf 95118293049477)) (node (lf 4228243499) (lf 774704901707366428) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1026932871938015296) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 8191210129628363997196) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1116987273641295879) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 100059853537320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 9150621013826612281444) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293449) (lf 891800697216483350) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 1026932874555457612) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342723) (lf 900814488306401324) (lf 112713432342723) (lf 112713432342723)) (node (lf 778331) (lf 1071944681372106760) (lf 778331) (lf 778331)) (node (lf 3473719) (lf 999889287967916068) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 855785095410728998) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 109955995140120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8486484158687564480566) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731139051561) (lf 666609717644263436) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187979) (lf 900805696709787676) (lf 1071965575314260038) (lf 1187979)) (node (lf 35737416622121) (lf 8486322014807327686684) (lf 35737416622121) (lf 35737416622121)) (node (lf 941365585509941392) (lf 1117018059967332416) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974935) (lf 855771900063236116) (lf 974935) (lf 974935))) (node (node (lf 47830836387863) (lf 109960491499578) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 126450682773544) (lf 4362575917) (lf 4362575917)) (node (lf 66526426767385) (lf 6272523563778688778248) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227925) (lf 101165136936982) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 126450683002891) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167502018) (lf 7527172396562072010796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 193520355475544) (lf 7969741112153366380552) (lf 193520355475544) (lf 193520355475544)) (node (lf 3178821) (lf 972874287273410608) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 882796793409601574) (lf 22541666230281)) (node (lf 90067113590792198824411146) (lf 112155958018072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 1117002666804314170) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 8781343810401557757964) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140957193) (lf 9060220968) (lf 8191291221909447508030) (lf 1140957193)) (node (lf 12282388643) (lf 1035913683047809052) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632852) (lf 8486529204579442917448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477880) (lf 999900282278887444) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1261056275853262868) (lf 136348770959418) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819218590) (lf 1117002666804314152) (lf 12819218590) (lf 12819218590)) (node (lf 122610379350219) (lf 7674512142180183867400) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375389) (lf 972859989864153110) (lf 3375389) (lf 3375389))) (node (node (lf 10805805200) (lf 85765799510040) (lf 10805805200) (lf 10805805200)) (node (lf 1035937878814244998) (lf 1026915279752052780) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007331) (lf 909828288926007304) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 891820489096872004) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 8781397866791225835556) (lf 1335429)) (node (lf 55528357404707) (lf 126450682626072) (lf 55528357404707) (lf 55528357404707)) (node (lf 57730333810761) (lf 100061330014262) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 891787499989942280) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 94567328481304) (lf 855785096081817648) (lf 1155211)) (node (lf 97318390243469) (lf 819740897712603164) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1117018059967332410) (lf 6376005711) (lf 6376005711)) (node (lf 140753461969072) (lf 7305676342096147333132) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1812127763) (lf 94567328596012) (lf 7969930299621600002122) (lf 1812127763)) (node (lf 101717107957911) (lf 9150566931048665137180) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 8486484175180238897236) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 1071938082557460500) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 136347495432203) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1117019159478976552) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 693629116385280008) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 7010528444612839030810) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 936838889426518052) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 981884780365135896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972891882211819716) (lf 8486421108292781178934) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1071983720075411622) (lf 6051198665889813790732) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 6346382602072256233604) (lf 136348502523928) (lf 936853188446388286) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 7822194192156302082076) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 981901273039798336) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 8191246158425383026700) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 100059853537291) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 100061329932328) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882121) (lf 87971265945626) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 87970997403670) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1117004867103031372) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 981879282807029804) (lf 125907840311491) (lf 125907840311491)) (node (lf 778319) (lf 828752500516749320) (lf 778319) (lf 778319)) (node (lf 3440955) (lf 855775199403425830) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 936849888703545382) (lf 13221798021)) (node (lf 26940786663433) (lf 119852807749656) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 112155286831162) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751456828358694338600) (lf 7231799293808627335180) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1695889) (lf 981870486713761803) (lf 114361558171728) (lf 1695889)) (node (lf 11215841098488869093392) (lf 918820090991296540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933395) (lf 8412634141893413404744) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 936836693356052500) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 116553870163979) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244535) (lf 116553870213160) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564360392) (lf 7674476113383164837896) (lf 14564360392) (lf 14564360392)) (node (lf 3227927) (lf 8191210135125922136086) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 1035947770391609434) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 8412616112101741101100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 6494019600652427411464) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 108864000491590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 891803992664358950) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 116554004594712) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 1026932871938015290) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 891800696545394700) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957257) (lf 109960491499560) (lf 999903577860980798) (lf 5435957257)) (node (lf 12013838485) (lf 900805693153017884) (lf 12013838485) (lf 12013838485)) (node (lf 119311307530437) (lf 8043735291414593568844) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 7305793440084505690132) (lf 893021) (lf 893021))) (node (node (lf 50031738724379) (lf 112159246352448) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028284) (lf 1026932871938015272) (lf 175926223028284) (lf 175926223028284)) (node (lf 122610245001371) (lf 720658412878348296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 855771900465889306) (lf 3522845) (lf 3522845))) (node (node (lf 6644080675) (lf 954848888546885656) (lf 6644080675) (lf 6644080675)) (node (lf 44535120453701) (lf 8486484153190006341676) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930430971973) (lf 101164197412872) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440973) (lf 936857584882286662) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p36865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c06a922d0e351e76416879c8fb721943ed47e98f8e1fa2392c72501a91d263a480d4a5670b1c34c52b1a51e0e12957c10705d14ab6520836b14a148de1039236a557018c07b80af00fe4aa6399873e84ef0d1413b52a78b1e13842d9856ea50701bc94152a583c648a2951c09b04ed4a8693f826d0f2621ba93fc6c524fd4a7e1ab82d907094a7616182e8a5370d441b0837ca533222c3dec87d0f7948ce0f19232a52f16dc388529580d6013c900527b80d649ea949c80b0f8e1d123a1c79d105a1d0a948c107053e0ba2928c09f020e0a7c928528f90d61f32946c11103e94a2e10d8308a5130b0c12752878dd61c14434887d10f51e4e42f8792a50b16dc2b746ed8d8a13742a785910dd91ca63948812a5070b0c9055281a36e175a93fc6cd0dd549f6445882390fa208a8fbd2450f351eee93987bb111247da8f5d1eb22b521ae436886a8e9f1d3c06a481b903620dc447480f90fa203a93dc10d2495478e1be91e30f7549e636b85bb0e2149de0f1837aa4eb191c8b1527385da0dac1a4523b820a48ea938c23506111d563aa88770e6149be26085caa4db0b4c935c1e306ed483e06d80e1241d49a608581ec8f33035491687988f2f21d43cb526784021894123478990ca1e22399c8650e65496e033825f24b5489e0ee922701ba07d2044c1030111499603280d524860582931c8890f75498608981f4a4bf03bc1bd525d83ba07d292dc03b00f91cf643b873ca427484c16f51678d6a1c148b38860a4b31c44443c70522ce221a928c057017d490643b8798a47b49043c4478580ce4942392c74710ea1cea391c7e901aa1c943a847198f0a1e3438c87230e5e1f9c91e52578e96035238fc0d50e8e1d2c38c871f0e5e1f8c91ed23d0101495643287e2a4a71e3441687e6a4a30804120524f871a149c1f7524d80fa00140ad524b809e0222924c0a5248f12bc079523fa47e0352922c8650ebd490e3af924190ca1d2a91fc74d234a056a170c0fd01aa1d3c17087ab8e461eaa91ec00907d148ee04f81b9241d1d6e43a875aa47301f4908c0d524221cba91bc2cf00de0c84127477390b21dca91ac2cb06ed48ce1678376a44348843c25231839a056a917c8750f091dbe43b876ea40b036c90247df90ea1f7a916c8770e9148ae0ee9229858a0dda0cbc0a1032d489e0ee83768f17048c0b247618ec221643c5522582b601f4911c75b244321d4397521f90ee1d5290ec7230f19486e3c680d50e461d3a90cc32306e5485e21d808e833702840cd5215840208fa0cdc12b0335484e06a87a7242321d43a3520f80aa02fa906c0db01ba0dea905c207049d023e035808ea4130cf437b520780de0b3c1038250a40b03741bb52038d9a1c3c8aa86e8a2ef014c8bb5201821602228acc0a103350dd6366915886e70dd40768372a3ff03bc1bb51fd87861ee62d4850e8e571cac3dc51fb8422084c36146ed89ee204c37687298e5221c28fcc59b0bad47de3e4837ea3eb1b3c32686e8a3e705fc0d3472d90ce1cb444391f18d9a1c428e3d1c70f751c9e43587270f9a0df28f7c2f10609474e0f591d706ed176638285d923a621ea37cc6e10df147b637087150df30cf437c51eb8d561c428f4c8870e5a20bc2eb51e78e2a1bd28f2c20b0069478e39687c8a3c31f24396888723b9477e10480570469477636c8710a3b70dfc38185d6a3b31f243d8c8890f61475e07885cca3ab203c8e9c87d1061474636286eca39f169438451cd82b20c52408c86d1021472e0bd87698e521da28e4c80d1043222441051c79112219a8e2c11105d1470e39387b506294706295880d102f222440b51bf8dba14f40ac852ca37b0b2c14151bb875e005c3eb88750e2d46e62d2845b091d46de435886d106546d636c8363062514ce364853309b613d28d9c01d00620f628d8c06b021a02228bfc39722fd46be8d78e290812386a8d7d1a91c5a103470c51ad897a46ae0f485c6a353107c2038e1e87e701c41f9408b80d6042c045400180120014000849d080e14841f3815d234f1f948d2c8590ec1468e07280eb00694686363860f041b1c1441e886d10fd082e105820d0d85467e03884b707e5467603886f50dbe0fea8cdc06b022610f40455199898203ca8cbc12909d946560ef85c6a3271b7c37d51918b6e17628c7c10b231b076c0f7518b821646260358088a30f042c035843b01154616091815083ef036407381f283e307dc06d81f0a30703b40f9518180d60434046517f814a12dc22f517d83be07ba8bac0a5072245d22e4c4b100e210ac1c783f48b8b172407785c4a2f7077c25985caa2f301ac258843307e945de035810f0872022a8bac47d095e117a8b9c4b108660fca8b8c70506fa21ec43e87caa2df08cc1168034a2db1b4c2aa86eca2d716b438451698ada1c144109167911221e28b2c20f0505458e36286eb0c124586434883b90fa20ea8afc7050f46217c440515d8c6e450a8adc58f0add456637591578e1e455643391539112221a8a8c6c50da2150c376514f8d7a1ae4320863b05a2093a8a6c6c50cb21544377514b8d8a1b4c376514989ca139c01a514785da0d7c8a2c351068d450e10782c904ad45062c7913f8b6644f6270856ca26714e42629132a27714ec2a88ca6a27314ec2a88c2ca26f333429c8caea26b08f413646e98d8a1ba2899c3e5084d) (ReplayFast.packedGroup 6 0xd140e78182a6a70a9c17453518d2e1c228ccc1eb23314d3e2f98672a69b0e241f3534b8d0e03ca9a4d26707b94d1e2ce8704a68b0abc3108682a3330b4c8cc53438bda19ca929d25307d94d0625e83f2a67f1db40c2533d83ba4bea99dc46f01614ce62d48510a66f12c41f9533582ba469400b53338962135a245c109037e122c060533180660f6a996c8370ea21cbc3f4932ca65f082c11a532d810200241f343eb84821e1c3c787d90fd221441d983eb0a6a197a995c52702c14ca6279813ea64f0e3c1fd52bf851200e495f53258c3a0fea991c73301014c8625f838f07e94c7e028918886730ce43cd531d87120fa298dc4b107f54c5e3e98704a5eb0b4c25f80f2a5d707740f652d7899e1a82969c20d0c194b460968304a59f0c341b852c18212122406152bf84f24b4403e52ab8e0a1f4c1bf5267872a0e4c361524f83a220da925c4a1098d48f61698378a42b1c5437e51a9809e462289bc879106a1752444c11309ad2216180931686731e2490a433186621aec19c4883848a494c1f4474b80de1d2a392c0970e49220603392be90ff019c91e487d89464b3a38cc0690e3109de04d827690f70274975487785764b5a43ac06924cd21b6252924e90cb025c9554861a27644da42fc07125e9217604b92d290b710848d4408180c6020203ec06300f9020e031808280ff018c03f408580c60212305c6c70c151836363860c830702640c1423f80ce08fa059c097016509e604d8278830b02640c24189813206221f5c06907d50fa603483e8815f025c057444f813a113a1f3c06907cd0fbe03483ee87db01a41f641878132061a121c0670485091e03382468483019c120424580ce09120b0c06502c10576032815c82bf01940af415b80ca056a226c09d089902c604b80b089f31b2427c44fd8d9213f227dc6c909f513de36484f684f7026c13d4451813a1142375c6c50dd51bbe36286ee89eb1b2427a460f8d8e183a303c6c70c0d1826363860890ab01b4925484790da211a40cc86d10311fae43687ea8f6b21b43da476790da1d9a41ec86d1079213643e88608ffb21f43fe47a190fa1e823bcc87d0ef11c76432871c90932194426478390ca1e0a3abc8650ead20de43a92c08e2f21d438b47f190ea21523eac8750fe11f4e3ea87d28f871f543e147958faa1e523bfc7d50efd1dae3ea876a906b20dc41a4829906e20a2409c8371025200e41b88028fdf20dc3f7477d906e1df2422c85f1091200642f88008fdb217c3f6483f90be20fa35ac8890d691f1e44488448cf71f1c33d48598f8e2172428c7c710a1202e3e3880a8fbb1f1c3ee482d905a216a427c82d109d0bbe42c82ee903f216440f471b90ee1c6a3ecc8770fb11e0643b87808e0b2214382487991061c12430c87b0e09214e43c87048f5f2204382472190fe1c1235ac8610d6919ee429867a85df1ebc17740178e42005a38ec71d002d1c6e38d80168e2f1c5c00b436f868a073c15b836ea42b019c90a5231823e0194918528980de4a228dec0a3237945ce038917288bf029422f40c7813e031a061c09f01854576037915c849f01bc127425780de095a129c06f04a50946037825084ab01bc12a428381460a0a8b2c0a322c90fd603883f482d701b40b5416d80da05b2048c06b0121030604f80c0817f027c05f40c5813e03120b4c06d02d1059e0368166811b01ac0464195814206520c9c0a103250666050819887ef01c41fb43f980e20fe298cc6df23cd467e1cb919ea30301448c0518780a6461a8a1c06f228548060369200a62f35d40cf8d5ca62b076c3c5c06d0f154c4e2fc80348f47217c3d1525b81fa496a988c10503e9059603681db02c93b76740819f1db91d7e03681db0ebd48060269200a61f06e40f843fb80e20fea3e2c82d0f894c362dd8bf48ff71f1c3fd530b899e123a3b6c8750ed94c2604b80f9051a010c0575307814207949795305824a00d2981c06f03b60c9c0b2530183b603ca97fc20704691e663cc827aa5fb01ac028808ca5f7042c0fa474d83b607d206ac74d01a90226026806b01114be6028918aa5ef01448d84b35966a2cda97ac115096203ca979c11525e312cc07947258e4a02ca962cac906c62b6a3afc165003a4802049c05301251d2e03180d500c61d2c432875f258a056a977cb2506c22c8a966c7df0e5d1d1e06a92cd0e8d4b3e031809d0e464b3a976c76f0fc14bae1c68450a5d31b141ba523da47a035290ac2b524294b9e3f087f390ee1fca972c0a3058203ca971c06301aa1d1c43a872f0102001c95f52e1822207ba96fc0df03e9490e06a924302b91f8e06a87470e9621d4432872f0fc601fc00483e6a5bb01bc16180f2a5b7130c35052d7839e026496b52d991161c323c6c30f0f194b5e08f830f24c94b562fe8234a5a700e405952d18e661e6a967c49b00c60e3420583e8a5974b2c06a52cd90ea201426352cb8e961ccc04047518ea20352964c50b0acd4b1e06d80ed05d14b16186824ea5871ccc404471f80c61c7a960c74701a94afe90d8240a57b16dc60852bb829a1452431c87d10c61ad259ac36116694ae61b18c0ea56f018c12d803d00f91ea639987a8a49b122426b522580c600fc20e807ea41703b4073920a8f1b018c926882d0f1a08fc00880072449493603187370ec6493291ed23d04894ad61b08c10a45b)) (q (ReplayFast.packedGroup 6 0x508e37186c2a8430ab40fe828704f1507e255861f07d150660f0812b02d9501e25e83f8935f12dc4d75403820e030a9fec36b2296455438853e78b5a02f40e453e58e06275c2dd880d13df454c38649e595c20d6463049dd8bc218224ebc4db0a6213da4e4c5bb23d249e24b6c835111d2396408888c904f1c5437b47a5824a064a23ad40708ea25b43be87a488eb25b423a89c90d92209ca038878904f11d44e4870113ba1dfc41c882711ca275c2dd853123f127764b687a5904e500c472447592da209c4728099012e1e9438084750a5e275c2dd91f9035226ee3bc883088eb1e9423a93e50b5226ec33a89e5126b17b49f647a592da501c43c87a5126925b6413859b11c924d6a03809701361b1c4f285ed0c2a086c11882951269209ea0c93e713ba25b44f78099013a163c2b8882510224ff44e484dd104e279438a896d13de1bd44eb86b70a62184ca09c3a309e9209e9f389dd0b1e027404c8571104e20049fe89c9012e4f942d689bb0cea504a9fec09d01324f9c4ee858f0ae2209c40094190b5605349fe541d8a1e506e35e8612a7fb11d404e80970a2e4ff41d183c313ca26ec33a8478a8334f9c4ee852f013202742c785b70ae25046411940b9062175aa04c4e323f94fbe271850ea7cf169c9f24ec586a2502223ac96d13de1c5423a49af872e0fd223acec5026e26bc04c809d012e1c242c68475139216a42d585a3137623944ee84c50ae2209c41588010efe11dc38081aa87c31ffc27e43d787ae00841f04ec5935e3b144e4847527cb25b44f793e38e2a1c229efc10901854f2602c848522430e441ec48bd8dea1adc30a47ff902621e223ac58d0132027404b854522424ef49e489dd11ca16944dd84c5074a11d43ff881109fa04ec45e51218b1a027404b8827100244844ee85a5137613141d28474a243209440885450b1a1c1c4b689ef09ba13d41d183a913ca184c35b86f49d8b026404e809713322774762858d0b5226ec2628571104e200423b84750cea0e8c9ef4ec59332277404e80970a2e1444a0889d71046170c41893e30b8a163c2ea91211d8a131424289baa7c7150445e53c78b6e163c2eb49998b46138c288496d92da21a49f7496d92da1c043de80990136502c4cc496d90461ef441d93e313ca4f9c04c809b278e4f9438185990b2e26ec4e494110a2a0e8c1e1896d135e0d3432986b10c0d4f96362940710994f1e41186c5013202742c6884d278e4f92a0bc80f1076181c35784f4a82b1674a09c3ab08f1504604c809d09b2138c4ee89d7281f170c2ba540d89c61452a05c96d28130d841a5540793320d444b653e3a7c650161d1935ea807026404b81a8a7c702749f78869104602649f387fd27c627249de89dd0b2e151c4339153101e13d426c940313764fee2d286cd0bda116c2c193fb0cd9500e9f393ef10d21ff441193e31392165c04e809708f219e449a94018bda08c430a53e38132027404b940127c615c44ee85a30a2a0e8c1e483cf135e26ec2628474a80316342c7859913ba26ec27183cf0a294fbe36693ef23a14ffe2dd853b0bad4ff61e48516a7f719f42d8870ca7f31af430a861300be0e4c1ec53e7a7ce4fe42cb89c8a7f30534472859b27cd4fde2f6866ca7eb169422d8582a7e71df443c53f18bba46dc8e853e7a7ce4fbe2aa88bca7db0f2430953eb8be200d29f4d28123a14f9e45e89d70b764a048a853e593ba15c62db8570a7c7026404e84d909c615cc4ee53e1902621c48e853dfa6be27929eec6cd23a14f6e3ec8806a7b320c4419880f10d613dc35591d0a7af052c28a53d58be217bc01a53c38b364f0a9e9c4c30ba94f462a384f50746125c26185dca79f138c2c153bd8b224ef29e6d28f06fd4f2e0a68308a793026404e85ab0b4e27749de89c8a78f169c472835913314f162ad91e6a787026404b93c186b206a29dfc86b23a14ef626e8572a4ef0b2c93b53bb80ce1f9c92a921d24ae003412053b9813e04140794fa78b4a16227afc38f085a0fca794c05901813c9e79381cd1ebd3c9e7948f2703aa3e9a794c1d3039e075c79453b7822607ca7afc1d1039e3d7a9dac3e9259a0202978c1df02264bc29d9c0650a4e21b48d38160a7631d6c39d53af807e03f4135841d01014eb62f9866ca75700fc20283e91d874b3403f4ebb9d86189475d53a9809a03029d3c1e10256064a9d2c61f0d054e8e0988192a743074c187815aa57f03f412f82b504024afa9cfc23505e60c129a0c38f26814e7607d804508de02ca9cdc193032e04cc2c1539982221d3219cc2b504020d141878338a72f10f404853958a3e05829c2c43102d24e1499b539383d61732989c5fb26254e462b485c4a71f00c4093812907f618b631686330d854e362b485cea717027c0e3538981da07d29c3c5ab0e114e1618f832b27070e6c1cc86c2a703026c15b87990ea200543f483e68f33026c15b83450f3148869108240a6ff499c1ec537d837a4d429bdc4b107e94de621883f886730ce413d5377858a47129bac4dd0ad9494e910823e8487494c121537385e20c0a9b8c43501194dbe25e83faa6db0b14174536b8072105c237936980fe4d9e95480b0a6cb47641be5363803a46229b0c01b23114d7e2f68612a60301b4980535d8572495a9adc0f109ad4d662d48708a6af0d1415b876d0f2e4d54008827aa6ab) (q (ReplayFast.packedGroup 6 0x1084261807100d655040b98447115d550e370833d2a1d550607380d903ea01b48988f3caa7f039c06c806b03ea44c46d953ab87124eaaa9ec07100de01ac20384211ba554ee298854513491ea63d482de915744c4455553980de3f1283ed07d0a7a154c4d2507d915e14e445b48ab915641f407380d903ea4032a9ac263225941f683e9534aa671f641d7507daa661484455953902e6226c037807120fa098c88d553980e201b40358e311b1a148470e5533aa66039c06c806b2a6f07d46d95533aa6654d607380d900da07d479e55339156039c06c81f5116e05cc80655318b9a37f2a97c06d1daa01ac6d34ed59daa05bc7985519848e1d840b048e3a2d6238a898c0eb01ce173288ec06b1b653bde07388f781b207d2455c0eb01ce03642e688ab03ea01b488e8f3c91571c5445580e701d6173477b951911ed3bde03580e701b201b40f78709037637f47aa816f1ded447607380d903ea546419e88eca11b4474845907d0c3e423288ed1312236188488e51318c461894898552d93de20baa95c6df104d434e03890d2915754aca9688a101d603a407388ab06f20d8c2e690c2aa5b03a4073806f00da0ddc198552b8a5e1bcca95833d114154ae455836323ba223c41a85d52a531634384552786c64774a92c37d2a471f4c44854a984b237b28dfd4a9237d54861878ff4aa3f121c384551d9b4609846d2551b84c609ac7dd551980de01ac7e38db304c6404aa8bc29905d154562d38708a90301bc03594809adb3bc46b682631dcd544e0388fde91db226c483815911d9544612f825b204d543e037806d05e20cdaa86c07100de542e2f58640a14301c40358df504be4282a54c817105d23de47b890701d603a407386f70dc223b41bc85cd06c652a2a84d1892a0f007c12740098e6a1f9420583e7001201faa82c6690cd618eaa81c2af2775540615788808e331c6412054ffa3b20dfaa7ec6bd0d820862a7dc5a7039153e61c4840107cd53de0fd94f5857a0902a79c5ab0a1d4c8e9918808a9a30134a68521780a6485aa78c021004e00b401991490a2553be25f83f4a9db3f6412f8fc8a5bf03bc96f54eb8d1a53a62f9863aa9cf1214a72c39108bd538e8fd824e8e87113c341882d0ff11d061a282890e82060c00280110e851d063ba87730f3a1d0413b8007015d53862b581888e870ab43a154df839a047c0b054dd80ca07543a754db873e1b0aa6cc2b5048d535e02e83db07be142c22354d5836a1e92a69c1d302c15346081808c8f3f09e43cf88590d05533e9e686eea99b20443e654cb80da059c01480f2a99301bc128802b01e5531e434883b0c0d4c6e222931b08915316027808ea987156c8fe54c183ba50c2a5fc3a9282d13c635784f10c1952e61ad94b8a97b116c24a54bb8bd6184a890c6150c26017c89054b98cf202b4a5bc7af100211eaa5ac2f5028e0c22a59c58f0b6e15b2a58c3bb079a00d2a57c67706ae088416c8296a95b0d8ca1f54ab80b2031a9a7c0a501464d3aa54c5bb2185529e6e79059080a416aa52c8430f2a09b2a51c23d20c952869b089eaa4434884040549f8d8a15442cd90289d63425c7588289214952760ac8e5ea937029405186b70ce552662cf813b2905525e30a86bf06053d96110860e9cc716dc4e84e5f9eca398c2318e5e9ecb119c2358f64a92b038ca49c02b049d52463608304a86750cc2eb548f8b5a124a4dbc679136d523633e870ea8f71a1434d5479909a4efe43486ee926702940518675268624ca9b0c09f014651e273cce7928ea0d147bd49e7813e02842d5814d038d243e06b936086eb1b141b583749217279c4858647121d279e327865513cd3dee0508f7b28e940a69df87209d530a2c1438ea89da7039407080a5014217342c34e899d120a248144e79814651ec73c819f1da539e604f80a31cf1522e390948990d64f724dbc0a5014619dc4db54878a92521626e84f6a8ff029405085a328fd473636e91cca907136c29b84f6a9033b446b482631dc951fe27185889ef73dec1878f209ef702847bd547d8f5e20fc303547b814602847be494186d60d844a0547984620a9a443c8870e1d26de9a189b6a8ef1afc1845475813e028476bced71efd51ce36994729daf3b5c0cf8e7aa387470c4465473862a4744a38c72b10e551be39484f682db00a4070816c8fff1ffc27a546d833e3a12a35c2c9041e0942a34c41d04d2180c5b9546785865172a32c0590185518e5c48b79074e2db210ac215042e1b0aa30d1410a7616cca08545f81360ab43a7545d840e0942a2dc4a3071a0fbc9738450a8b3047c9215457813a129441b545584d64192803c2bb03ae495a6a8c0f91aa1401680285d3200d514e083829b0185514636a870ea89f0444a26c1dd01e5512e088944983be03caa23c4bf07f151161609444a5ab0a1496a54458532510e1048282a88300c4a12914902a150fe1ab837ea87b017c9a4543b88ce118c7254ec39d860f9a3aace5302e638e209ec13d0eaa01fa18cc113020a3942188c3110d5a0c62951c03908ce02c23a1c289015e1d0c95154398c6e095aa1bc1cd023e060aa1ac2c506f14b0e96184c6a86720d443c532980924ca2a18c0a3059603caa16c41b09e650b403f542f8236047c71d542d8eaa04faa15c13122b1490e0329242a853017c01a542783fa0a2c95154258bea) (ReplayFast.packedGroup 6 0x12246ba838d1af6188c43687e10fe611342b4856b1ace065477b81c89b170814035840b081235ea102c07100d6362c6f582051e11388e0fd823e9bd735444e083fd004e00642858d6f07b1365e39486ee9b170ff46a889c101d6036426b8d6f00e23bdc76d4d798de6159a6b7d2c90de6388a6a8c07100de01ac6c58d791aa237d4aa587090e2a1a4486a89130c7e55ea6a8cd7907fa37ac6c5806b0c863af46b7806b004e00641ec847d1bee12242308dff071a01ac0368d8303aa01bc6e784a901ce0184012862310da1f843f9844d0ad215ac6cb819526a206bc6f28d5104c2540a75ec3fd004e00646f583d9138255ac7118e258e2a159a6f5c06b138201c4285956d1add35e60358deb1c4a35e46fc4e259bd6102c4a14deb80d601c46fa90cf084643526c5c3fd138201c438385071bd6362cabb8ef29bd701ac28387072aee35ba6c5c3fd004e00644e0850707b2121c2058d798822437a6b9cd731bea106c8634d73881e10046f94d618da247424e0c9c11ac20ff407580d909ae121c6b9907d00e201ac6bc8f0b080a3c126b9cd6107fa270407580d909ae1c1cab849c19ac2190c03890dd1ae6362c6f5958720020ff4038806d2a76106c21091011ed2143428f89c09bd7362c1fe806b1bd654ec20784070a3a10044e0850d1c2537ae037806d2b12102c8408f730602149c81e825b120d362e07380d9037607ba6b0c6432b1a35846c5910f00e201acac24d8b80e201b4ac18f0f1b1610847b490ad0a3e37aa6c5c0711dee40026b0c6432b1a35847128d8a912b12a403081d50a4e2254002c0fd04be0abc41b92430e5e001403e4e25aaea01bc0368ebd082242cc8448e251eed3af6aba83fd01d6036426b807100de01b40308f0b215e3dac83d910301fa075412f82af08fa12248868ebd013a1294909828d2075362e6b080712b1a190c037806d1b1643447a99061214638962938deb84be241a6c5c0710c8601bc036840f1ea2416c850851f120d3586ac6864307fa41f41fe80eb01b2135c038806f00da01ac0308deb1c36362c6eb84a903aa38cc201862304c2385423e84891c4a358443680f92a0555f620684191c1d55d61fe907c9ae701c46b995751e1610847845575881e102c78b4d7380e201acaba8d72a1bb01c4abe958f081e102c86e558fa1a21084867558d80e201ac9a8910f0d6a56168d78e1ea21f01c40359583235e56142038e2ca207443c88184252209443e20d910eab171014208840f2215560e2079582ab1301ac6d8558780e201ac6d6558580e201ac8d78e32ab07102c2089126ab0308044404785856a1e1281dc301207555fe396927eaaef009c00c9576aafb01c40358df51bf6101c6fc557b8c9a2432abcce1f0802385aa8fc2592a01388e285951e9abf388c2358d5ea90b1644a425577aa3e0f62a9ecdff080637ca4f7c6e913de219a887c41d22313c3e038806f20f654f483c46b58d6a108421191188d6b443c2129112840b35cc2118f0e8407081410186b4aaeb35e42038d76aabb1ca437450d38806384a321c64321a613e4aae85db106621ac3b3817b1136453445f55738bd618524f1c64d0ca6278aab8c5a92a3d52a6a548ddaaa3f009400c916b02a13c7e2f086069e230aec3c647438d22547a321c64307fa039c06c80710e863bfc212841d1e2207d48004f1189f201c49648f079dee3fda77fc0711dee400a3a1c40508221d0c775cef71ff91d0e20784110c860ff427c80e701b24b240fa900e8c87434c1fe80eb01b201bc321840508223c647768f0709ae11f424384611e2a128c1c6956f1e3e0af431287428c87434c1fe80eb01b201c40378f091dd63c3c26b841d04c63bfc24386431e2255be34887088c8701c4787806f1dd619f4310890d0c7f190c35b863eaadb3bccab5c4111df155a6ab4841d080a4352ab4d0c708224332aa5c07100de416c13190d48473025c01c80b10e7e1cec3999245106e01f411c815a9f073e0c0cf8e7ea1a7434c21083fd09f203ac07385650b9a552aab3c07100da3cdcab2c16f1db5558e33e95618d9a1c32aafc45b0cd955762a88553117d556e2bf85caaaab039c06c955383ea36b2aa3c0bd092d434e07380d903ea434aaa0c36123e154fe1c6844ca8b30734a2c55358b461c224a3c0e701b207d4a9748b381ce03640fa88b2928701c40358df5081237fa455c07100d622aa459d55321a522ae6bd84091ae513e645995352a8e5504aaa815909f2156c4a144f9aa8222ccaaa81592a7e05bca9a852f1156130c038806b0abe110c1d184f92a86251a27cc4db09f2556640788312aaf165c2eb5555aa7e22ccaa0816f2a8e54d429788ab098601c403589a50ab6110c4e083a30b2e175c8ea84fca76b005400393b4aa8f039c45580eb0b9a551aaa9c0710846502e2059002a1a701c40358db5081236b2459d53521a61bcc455940b2a8e03ac07385cb098a473c45950d3a1a6502ea9a852f1156130c038806b115e156c22188b7116a0e8c26d859709ea203ca0555518762553e3ec87309ecb19dc7b24943aa86250aaa6c58f24b1551e038806b2a8a446c2118e1ca1a722ac035913121a6551620584091c6954d6aa688ab098601c40359547226254fcaa2806f2a6a421aaa6d545115644c4aa5c07100d638c42059116aa93136c27a5547888e23f2aa2d53f1156)))) (q (q (ReplayFast.packedGroup 6 0xf14a5d50b58bd61b7c31d50b18a92559a854d0b1216a1c2c85455a18a761544672485b89ba52ca35ac6b510b5472626e93bd239213d2acfd189088556760808746ab372084417559982761bb2acbc54709f956568db86eeab2746dc2ee55918e5a4742ac7c5bb0bad327e1b08c9eab1b16ec29883612b1749e44b69556ab130ea4299558780be125aac2c3c7092d560e9e6914aaaf721ac93f557783b203caabac84d10d249faab8c8690dd1268e03089a2aadb15142988ca6aad710c431f55698a8a151c2988cf0aacf15142988a6aaaab14ec53f41f383b207caaa5d2990e1d546e29d90288e830ac43a054b98b4252e2a76c555299d4ff636c93fc8f33073c3cc4141809205026b7c6471add002607f80089d53546ca764e899d523a22a51c64f2945551e08082e2a00f019c80353e58dae4f929d9c1d527654e9625593a4a71f12fc9c7487d81fe21f286ec4c321b941f61aa907c9aeb04746ba4d5180863542a84c2c32a1122ae20888aaa207562c88154878b22521aa70c1d129c152f62d294bca72b07549ca533b81f64ceaa27c2c5289d54f60ef85cca81f1384a0745718b1e15c29b5c0fb26d509de15b8276aa77128c43d4875857221d2436c06910d9219601c8864a323163c8c8524d842249327b9c49b1ee554c60f28f0eaa3f16b4aa3550d83b6059aa1cc2d12871540e1b191dca9eb07ac91e49d78b2e275a9dbc1df276d217607b885ca2db1b148b649338cf224ca245c055091545961649164a9b3163c2cc89b48e33189438c54c7898251b616680f2a76b14c427a53a9840e093a92dc64b044219dc4ee4ec3858609520a0c4f302811f8e3f18003001e3b0a926c31d04a547ce1038252a35f17b430a51318212031238cd3b50e31443e10094d893cb27941a8835515dd44361a8835515e1441667f867917e13e1ea368f8695032a042ca89fea2031b8c1fb50dd8816270286dc6e30bd618ea35ac6b5235d216e35a8e2d10b638ca35ad5830d69434e1d583a916d5431e08193a8a15f082411a50ad89c61612851c1e50f49428607d84a10e4941f62ca91f2a0f717dc01a49ef8d9a27ba81dc38f266d3dce1c5846308993dae099858122b13da602584150c060ec2787c4b92ab53c262fc84590cd91e061618250844f07ec11f82270f021e1a783c059017d3bce048808f01be00841f94d798cea181a6b7c6cf0bc2531c3754d678bc220c4417883b22a6181c30f870c9acb19d48b147838c4a53d2030c06d00d601846b787831dee35fa3c1c41100da3bdc79f42258e7e1e0c11249d585e20c22030cef713aa35bc208840500c23ff24f1c5a90a2927566b780611acd250e0d880c091c705743ae921f028122ce26c84f4840b164426e84f480c322cc1fe8061128635bc10280eb01b201bc0358ef302de359447189d51af23bdc6d18daf0c4627b44f183cf09ad35e60b7807100de18fc6bc806b1dee1a446d74d7982de0ff447189c78a0e1c22471c02700320f741ec8d7911c65434378856291c701bc0358d6511c6188c77b8da291c7271c09d88e293ab1bc41fe84f90a4e27544e98d650cae241a6b2c06b1ac9275607580d900de01ac1e7950d09ae275471686231ba93bce6b78f071de613e2783c06107fa159275ec70d22aa47426fec1fb2a3d1c9e39386ee9b071a1431f4239880a4422030c2051b0605bc6b78ef300c2360c102816f09f222fa030c3fd01d603646fe84d708c235bc6c1840f040a05bc208840b023604dc03780610dde21c441a958b21123af478391231d8e128c07b85db0bba07542cd82389bfb443c6b74d83840a360c6b781710a4222da6fbc3850bba362e41a87d09b0701ac77b8db0928f1ae4360833a9287250c1028137128d250e0358d8b1b06250c6fc4d839ade01ac6c18d8b2a79360e035806d1b16360c6b78f0908c211f46fb84a3071a3d443ae8f0f03aa44c46fe4f518fe6113a787cd8b00d608140368d831ade046c07580e702ba149ca984f0987fa03ac06c84d69e0f03ac06c924c9b1735bc208840b1b16437a77fc47d09ad362e6b784111dfe0814037906524b642941fe8fe701d6036426b8d8b26a13bfe6b7841108160ff407580d900e21cbc3ea956921be135c230847d21b6128c1c6844e9de7149c45b4eeb83aa149c0ae4ebd804e006473fc47d22ea37ae4cc83d89adf3bdc6b749c19382105c20e91129b17039c06c85ad03e535be6b7820500e2362c7e98e7f1bd6400c03883fd01d6036421184d71ffd37ae0388deb200539fe038803b1cfe03dc7758ebd0e7e02bc14280e901b20ba275ec0711cfe03dc0378fc3026e559c01d8ebc9dd701c40738025033a064c7c14ebd8e6601f413190029b1708146b78071026e01bc7e1825f1b1537ae211841d1ffe12247fb4d8baace226a6bbc5a5092535d6020819f027d190e30986bd0a29081610286431ace35be03580712aa9359e0358d671dee36aa6b3c06b0806359677b8db4915710248694643915610743218efe9aa30a3405949c1a202108c88248ab80e20814783864388221014775820593820ff407580d9004e0064102864307b2142c455840b0822135c78c48ab80d60ff4013801907b2142c07580d91156135c6bb46439aa227041fe8d6f1b16190c1028d6508223bdc7724d6580d6118425480e700de01b403080251aee35946b5848708fa) (q (ReplayFast.packedGroup 6 0x5c56b1c8ee094ff42c453f57138b7616dc5c74de5a09e54446f247e380d21f8ab88c1bd0e115c3e630836b18395c361b18361182d5c2e3da888c824f049c09486c2adbb1b34b6e570985f20ccab7bd6f7209e098c6f2570783be070ab82c5ad09295c0e8ac81c0ae0307d40e056ffad6e4f8c2d3845ea36b0bb411e91b4adfb08f483a56fb84021e62b7cc4eb0b095bde130826b1b9d55eeabd9560ade75bcc66256f5adea14d4b7a854f14b95bd665e854314b55bce666853714c95bc6b78854b0a9e289ab78cbd90aae28aab77c4472b6e4622b76c06112455bae35c850eadd31b5469956e7871e0fdab72c5910b3a30eab71c6e30c795b6e1d596daad235a4442956e18dae14b438656df867e0c0ab6ec6d70db2314ab6dc3a919c55b662d58510adaf14ec2aa8a8aaa371b14a8d46a58b6e1b64a8183631116496441186a522b541ee2fa907aa6170f0c985562dac5a00d2b6ac3bd0a295b4e02f83db2da300cc11a481b8dae0564a81852d903614b2b67c6b30add56463669590ad9b165c5c35489a4f25224446567f86ae59fab65c65516c11b7627086dcad931e843e5527d8b2e16dc942927d23b95b1ead18204ad7f203cb5f546fa8de1bbab62c81710cd58e66d8816f1e751b7636e81592c7150fe19f8304a62f0d5c98b943eac7316ccb1c856ead870d8c1be4827867a209ab60c33d23251fbe3f78840ad7f0eac10256bda3d21c42b5dc357262e52b2904c7150dc24822b5cd1d504095ade2d693e2ad6b0e8c306552daa5a175ab59c6d70db2313ab04c5972c114c362db930cad6316dc2dd8a88ac9716dcb2556af8b2e163c68e476b8ed620e2b56c10b03915aae11e8628ac7358e429644d1999e0d5c5fe44c989921342b3ac8252ce95aa63b387ccad4f2f3c1108b62ad4b1a8497b8442ad4704dc29784f6ad4305f48e44ce585a2538a53fca7f19ca14f4534569f8b6255faa66d4cd09f95a7606f85cca2af455c8e8569b902621c49ee569981de135a8dfd1bf0ba957e636295f8abbb20c444595dcad2f0d5caf5d5eb0e095a5690f87e0ad270cf48f75691904215ba53fc5390aa629fab47c14904660c22b46c55f0df9209641288110409577636b85bb2bb95a2eb39968980b2071ab43d4b10c255a1636a8ceead070f3430b56818d721622b3fc2d92a4d59f61038640aabb213496c45338da25574299567b898616c42ea567985a2093ab3bc5eb0c2d33fe2cb8cfeaceb13748ad56738386071c08280c2ace3007c01983d899ff16642c78cfeacdf17aca1156678b32336a942c4dd25092e2e5c5864d0c9e2db2673c5492ccd2e2e6738659171559b62a28c34acd70b641be56698aa23292b33ca730a8a2a1ab32c4b308a6123aad0c4b90b9922be03088aeaad355a4ad0965eab2f165cacb51c98b224722b31c58f1a4159861f9863eacbf346c29c8ce8a0531b14814565d8aca143ab2dc1dd03854aee2d586130d7a4aeab2cca330a7a2feab2bc5550a761544535565581be171ab29cff30ba63fba9c5c0a1271559468e8964f8da61b4460f564d83ea0712988c1c32622071ab25c5bb198d592635c84ff0de95496a92870eac8f170cab056458c8218f4b21c4bf07e55906ad283632a4927be2dd853b13dd58fe0be8572ac7b1f2c1c255598a625562b1dc5bb23f158e640c8824ac6f19f434d563585b24a82ad5c5b72b5558ce2cc858f1a1958c61b19278ac5f0b0c34d49bb937606b2b16c6e30bee1b0ab15c055020e02fab14c58f0b362c7ab13c07b02f5589626285d4ac47163c2cc8cb4ac43163c556561f8b1e2bcab0ec3a30a2945868b086e8ac37166c47356198b362be2a45c6c52915585e2cd8599161558561b195a90ba247868f0837eac2716642cd8b08ac2316642cd8aecac1f168c271805f00b61452b06c36322e1582e16c9170ac13163c5f856078b1e166c58756058cee2132ad9d5b30dd1580e41687e6abbb1c34aee85d4ac0315141d484f4907b20f43e655ff80be0f72afec4dd0ffd57ee1d59416abf31b341ab9028abef19f434e55f58a4e3952a84c10d2a1157ce42787e6abe316ec38655ef8b3a1eba313c3e50c9a14fc31391d08f8f1f1c433462790de211431352758bc21b3c93a53eb8c3618541e993eaabaf19f4aeb52b3a5661a82af6c6e3066d57ae3e9929eabd3157c37a55e78f9a1d9c0bd558b8b76562aaf2c11123060ba23ffc6c90ffd578e05381acabc320543b5817aabbf133c34c55dd8986576e33e8698ab7f1b3cadf55d980ae031aaebc2d50d39536e1ce94daabab1c5434c55d3822a0ba296dc2d525b557468af8294900702b443c880308f12c162cb859b0b322c12ae7c0570181573665885a115dd572e1b1837eab930b5415155c782120302ae2d417277d570e25784bb0d3d570605382a8ab7f191c37555bd8cea35baaacc5bb2ab2275aaddc5311a6156e61d59548ab6f10fc0298446ab6b083430455b390d2208c8a055b18cb219345cd55af8dae170c92c55ad92da17528dbc5d7236e1ba2982c0a50a1e14441c89304ab5716ec69449b180c226c24bcc06112f156a61b19582aa371b44a8d4d8b9b160e129e8c54727a21bbaad3c02f22b1134626880f2a5634ac48e855a58db20d8c38753d18b5a21a4438880f106a4f42ad1c81310810e7e1cf83910c25085e10b82090c2955eeabd888caacf) (ReplayFast.packedGroup 6 0xaccaa357898b4e5e22b82c0bd2e094c2e2d4930aac0f165cb0357b38e2a4b5a6a8c0f91aa15be62d396f8a7df168c9f757b182465432a20c03328814e060e793809acf1b546b3523f80ca48fabd7c417007e01faa2cc09928b158163639604af5b17544b68710af57013c04657a98da2150c37457a78436183abd2d3cd0dd55e8e163944a8e5b1cb437757a18b6e4772322c66f22ca1912755c0a1013e3aaabcfc09f014a1252bcec0a1014a162270dd1031c2a386c7195117a25a445c2088e30ae03028404f80d701c25c02bcdc68b0d395e6635c86bb0269040e08180c2af0317bc1e086128e8303e43a055fd8b2257f2b74c6cd2dd118d631a86c2aef30d8451a576b83d60ddab33c5972ccd59b63718640a9cf539cb3643d3a8020f4ab99c3d52e65546e2cc951a845717c41158614a71303749c4575b83b24562b2fc5b72cbd428602290a0a717410c719825b211147262dd9136a04708ccba64825904a216a1e9d02307a5339e0e481c502864722636c2f128490f4e1e98c6d271626c4030853b134931b61e98ce707a659a45c5927f10e61f4cbb08c6cae6b0cac36153c98d125e1c34f4ed58c9e32b247bced51b4d0f4e1e99779279205340e381c903b223dc9c5d779279205349c585ed2eb60f3cb9a575bacea145430c84e722dd5cd60a6967503924e2c1ea973322de5d74bc492df08bd59d61e084e50a295936342866eab4f1ab438851c9814200d2849c70f20572244638c7d32ec10f4e63889b10bda408c1e98612a04717b4ab986852eba19bc8b2978487a717b4bbc90932eb60f4c9a182172a210f4e1e983a30bda4f2422580a508b626bc23e97450ace18548b7974d0286071c0be953102665df481186c30d6a40ac37283252e6a43ea849d09307b20e44bae91aea12708cc8d750918b2e1664682502bae9e0d84b3a5023998a47246695021ab4e0a0a744ce8921223a7414690209d57035c070964c98e35e042f68c7129761a1434e93f708fa4482750c0a52ed531c62f697810c2a184cbae89af2242116c23e869d0cfa5df475e91570ace1ad46384e8b9d16424c755828b20553a2e7458287051a3a82745ce8b0512408abcbc36306c22e82bcac36106915e4e2cb8bcaaf2312cc2e6578f8b2e1772bc6c5970b3232c2bc5c0d701c60ba2bc4c143031e071abc2d19f0c7d5be60c796f8aee703c4bb95781aef24f242f697812f0e471417480d701b2134c2498459038a0724bc28614af0f0b04163866eaf0b04948b75783a88a19babc0c5ed0e121a4c89093f6aeff0b04141577d80a6023ab4cc0db2d315dee0f08166ae070bd4b8157798b5616b4bb7d76f235d5dde902936caeeb017c309577381be0ba299dc04526755dc6b8a96b0aedf17b4890975caedb078c8ac576b872200d2636c54718d95da608d815caecf0e7422f5765866e0ccc0f38166a9cf1544a73575186ae5d42b35c3572cd5595606d9654add31b5cb745763859e0942ad0d5a10b11062e0c581c303b604d2a3cc6c528f14f269e4935eaec30d441b0837eaebb17b4bae575f86a249cabadc5ef00661164a88572d8b6e308270dc4031c3553be9bd94ef0d395c660c68584a9cf30ac2a38c348a8b2ddc2a28b8c9dfb5c6477e53c9a9ce55cc02c809f2eb65cb49e483cf0782519406c822d2e3d5d368b797452e994f269e4972d29ce17acab9975d845a5442badd4e70ace0f3cb9692c128ca041c342869caeb31b8cba086c2ae6308c4ab9570dae1a5cc2ba6c1430609539ea738285235e1844116974d27925442babc36118112e2e2a38b8aae9b4b0402c809f0b560f3c1e0814d28ca59cc06c80df020e00d434e818f08be5d32baac5bb19295d4e01d807e98e3592c1b08c70966b5cec59a5511ae964fda6f2cde51b7e544480c575185b20a3a636c55118d95d3e662836119195c5e19b96ed825e1b0aa73c05929a2027cb9692c129ce041c06182e90b5a0f3c1df80e901da03c41fa97492dda45ba894d11b2a8a44a2b76c1430ace07d498886b502565c5c5134df58812108c6fa54e7ae5a4b0402c809f0d3a1a8438396ed27920e4424284bb28ca1994a7380d90c2a05348b7818f2ce55d362f68673042e5d2ab76d72d25821a7402c809f2dda5d2411686112e9719cc3448282ae93185435f85ef0be20c24ba3c14300695d1617982f500695cce1e09732ae830bdcba052c180b24b02b93d6f119cd3796b938de4ae8744bc87e870b22595d0617c8034ae7f12cc26b572d84625cb2855d0ab1c1a097c83a573d9b1e149c70f573b86c60dac5a4573980c223f2b9bc2d104a1455e3669156ae6b16dc67a4ebd8d9a3af2002c06700095cce0a69728ae5b5cb42b2814d0b56144435e8614ae5f1664b975707ae0e4c42b98cc6b06d6309ab97c4c50bb95cb602c80bd07b217bc30a565f8b7634b2673cce72cbd5cae0c7858886970d841a8871125320d2ab94d4b506120bcc01a572784ca09646e7572586be0d44ac15723829a0c2ab79d6f52de55c866ff90a504be419295ec70f257a1c32b8fc5ab229200d40a28510ae3b16c4abd571b86160c24178833ea57b56941b092bcaceb326c2db9674a91f02f4a47554b86c20d44aa5834a98e331c42e18c6ea5730d8495c566dacda312ab34d669195e151466256698a8e59a2b8cd7191eb945161b09144ae3305bc704571794fe))) (q (ReplayFast.packedGroup 6 0x38146cc92ed1b0a378c70552ed81ca03842e64de38a4e15aca2d48278dbe209a6efc97701c2035c0fa89a106c236a26ddc0a30142364c6c08de310da4bb4a704d579aae36ec1468ddeaaa7038406b9552b1031aec18156b589b21abcb5a984295c3166c2cb8ae0b03300c42748fa73032160ac3fc59b15dd233e2cd88ceb0fb165c589587b8b36165c58858798b1e166c572561f8b36587a9a1c0a3014a4d0ac3bc2a7020e0302849c361212561d61ad859b109961ce2d893f4a32b15fc8ca58718236057a40ec7df1039580eb0183eca59b4b34bf2586f8e5e01f2c36c0b5055161ae9668082b0d31f7c3eb586789123ca2c32c1d32ed1618e2f0947caf5f03fcbd758618da65e92c2fc55515095f8602497e0b0bb1b8c19d585b8be619bab55c6db2d5561665f68ec30d35615e8328f57061e4312ae4c35106be451c1be82732b91615622593acb0a7049c01a50a39f4e428c2c151c187c64702998c01f266161461ab837cb09f0bcc181584d8b520f3c28757a389825e8abe7c4e327e952a61b586d328e3193c80e947124fd407611e97ce9b8f4074a548dc6a03b407412f825b2059407680e826520a9361e0318d86b09703f40808dae9b0f01940348d86aac316dcab0452d8dae14b438857f98b565fe2081c04d02054f7e02b93deb093017428751c1aa92136c8e0584786d60bb41a3564d8be65932c22c12502521612c21c5ab0a29610634293aca17742ec3119056b07f115c1d0583d855e188cc0248838c460aec441583b98d20dac612471989561c62aa8c03f071611acaa8983981ee0202c1bc4b107f142968a3835f23c5409e8139033214a09648325027a04e099c12e904ea04f409c1309018b06b16a428b54ad874e35e27c0d5a52a4652b273ecf81033e39f2112c19f1f15010e021828d044a3542a49d49301e560ce12f8e9ab04300f4c10583184d60212c17c25504a20ca48fd582d805a0f6ac15c039015d60a608f815cb04f0854141582589725392c11c39507b56086132807ca07710ac81d581f807201fac0ec193302b0074c0a581b85da0d22c0cc1e50325605e0f4816a9cdb026c04c8e6cb02b00c41ed43399c9238e471d8e410672390a171c2ad05c5604e82d830f21751d163ee8744a72f043c9cb581182161d32c07c20f0592093ac06d3a900a2602e06e9188b0134c440ed81c2aef704acbbd4d239a46151c69b5807896e0e5c1fd54f78c4253dc3c788510cb960169dd83e92e9b003c00a8880ac07580c341569b88b63e9aa44c12302d12fb616882548f5303f43d480808e531ca46b04be78936131a594c59b2865249e29d94888d171f4c1c144298b3e04ec27e4311924e24ac594831108521a2c5f786550cb22fac5eb9573297608cc1d183bb07925d14ba68be5157a167c18281371452153cb4d84fc8fd7548cad2468b885254ac188442986222ca421486df17de60145f3442986222ca4c038ba708522fbc32a865917d62f5c2f5957329760f2417d83a317ca28a42a7859722da21a440784f509b21b0a214c3111652601c2148beb0cae2f5c9e28be50b2e28a45d38be702b22f2438a868b0d424acc96391c506f205ac1b18f328d172f245f393190a5e130c2ee882f22a658c2214d3190a5e28a45e4871516522e9c2f5957329760e8c5f68bd700f6602434d86a10cfa1a2c26193a90db20d8c3878641111a0f8c3f58428b0135dcc94186412dc30e3c1f94beda97655cc2f593190e2a10dc21686a125061902188cb29300e2e9c493892b17da193c328864b0db608f45f78bd717d61c545f396e11452056418893c523ce2f9429786c909b6165cc0486bd0bbe5fbcc0584c30bba20c443182ed1771602e35092b3258e47140b58f2cb013185430991f3045a0beca5884370d424acc36191c5025e3cb2188cbe7145205645e486b70c260e8c1e4836327c62f94188858d0a6e5eec3d956e197ce1c5437b86fd0d6e14bc2ad861317ca28a42dd843709b60564aed96e0b00f601c9048beeb00f2ca43278bed0dc62ca45f3882717de601632a865917d62f5ca5d83a307922f942cb97f2a8df136c29a946eb00705348f752db8b4e4f8a40ac815101e1f4c418838525b61772af0d5e109f9600625c845eafff0d64ae54a2b8aaa151c51557fd8b52125abfdc5f30c795fe68a4850eab87570c343866cafef11742c157f580be3a82bf9c5352f7b5ef49ee524783b202840899246afe3040426340178716012c00b52cb80c64b2abf7d1fb04a523ae051809f054223aa3d6c10105be131c40587ac9ed3118c7b457ed83aa147cbb457eb895253e2bf4c3970cde17cc1fd57e781460b2407957e589460e341f3534188564d029b4c41b08d64da2a16c03b28595f8e0e6815ca657075499557e18712100427983aeafbf042425784810182008422f57dd8bda19ba856c5a32159447607e80809e7b1f6c1d84ee380da4474771816f1e79470e36b91c324f15f6e90e8246afb31ef4bebc7cb2ec15f5627c85bb13115f4e2cc884cafa3112c33657cf85da0c4abe6c4db0a5527362dd85b713995f2e2dd88b6af9316ec4d257c78b762522be2c20d1af147d62a8928123e94fa62cb854727d15f0e82d852720c55f060b78db4af7f0bb41af8312af7b21a4bddc80f2a915ee61e494baaf6f1a4c15457b58c6e5cda004c49d001151862c79460aa8f) (q (ReplayFast.packedGroup 6 0x36e4789846b1ca136e623784631c9d36761a2827a9b3703fc9918d909b330e24a0f4d95897e5ed431b803307f5364e02f83de900f131c7a888069b23118c5f34d8d857a098c9714d8b9a6619545c94d89a526131a6c0c2b70e8d35f61ac859b1bed35ee36f8d6d8d0a5fea6b5c01307cd358e6ac903320ca096c6ff4d599ab2098c12e8dbe9ab340641348dce9aaf3b0cc07964c9aab355c6b18d5904c235526b1c26304d63a426abcead3066358a6a9d6f72e41353ebbc8a3693833aa4a8e8db48ff319e442645778aee1c543fc89c09a9b09741318dc899cf3f2412d8db493d727ac4f0c9e11f5a098c6d049eb9e7e54847e449e184d209746d149c193821bd2464cd6d119235ec12f8eec919323241308d6a9337371c4f5899b13c2371c4f5899b1b792b7608797aa93e30d8cbab49eb9b8e099c134825d1b9927861308db8852b19e414a49d1af0e23c6344869a8ff31ae425985c50b9a5a640f2969a8aef1c542bb95350b8915de38a870913821bd437086cb0d6e1aec3fc86990cfa1a8416a85b10b8a4b6c2d285770ce651148d788f113ca0c2409b897727ca329a4bbc35906a22b72478d2d9101e599c4bb870d13a223c44484977994a55b44bb49d19812549c62e49c18e2a1714a9a855e937f1b5cb4249938cea2f5a4bbcca7194632acadc8ca492df362c2eb496786ae0d6455d48fb91ca08123fcc7150d321a8434294070ff223ec4b3896f0a0e4f8a4b7c7150d321a14a0387f90d42157c47d496d86c23052343c6870b99259e38a86990d0a501c3fc89671156253488484051c59253620583ff1c2d23ee35a810d011a014c47d840d0806102488348fb91f64424200912691f70ffc203910a8ff3253447d87150d321a1c95986a112ce387c4e087f92896400a3fcc01b005a4d0c3fc83dc92cf1c544b386a0929b1c54350894d12cf0434048494d91f61c5434c868725661a84008944b129a36b24b1d12107ad253647d87150d321a1c95986a10022512c2118ffe9283120c2bb9824927b08b48d7490b9c56104488848fb89f20184be448f592da4642478c7d3253523a626d853509ed23768a591c7228d00469a180a32c9a0042462cf510fc1172e7c38ee08023242c008402398e21c12008c0e101ae00442e589e111ba008c0f785a71da5008e460947f13961524474947f0046027c0168029003600ac462815091d3027c05081c11dc204ec47448dda8fe1582462c5a719cd172e00885cb11d225dc2c788c101c2035c04f80a1134207d47558351038216ac2d68137139626fc3649487102621e449986752941172e2b4801101ca038406b80a1033a07bc2e585b71f1205fc4bb40118022039401683fb01ca00b400888c507e5234e04f80a3054d2326131826b1dcd231600886df01ca038c06b809f014600ac98c84310ab63d7c9f187070dee0cf412788c52e020c0415382e90d41231607180e106e2027c01480d703ea006c0508151118a3b5c464894112792326052809f0922038401481671ef639e476e8963115252744ae48c581c603841b8802902ce035c0fa889911a6237446688c906be0564799486d8d761afc31d46638072198cc1c88510e7111ee056847a8e4710444e04011802225bc904872311ea1c8c4f5894d118a23c447d80e301c20d7c1b8886d12ce0c04a3a496781c2035c0f6486d81c603841b8872311f623c41af80d7013e028c436494d91e223ec07180e101ae027c051970106020dc447a835f10db4d4c43688ea8ff30394070947f0b8d1c8e07080e50b9a029405087230b161af43fb47238046038407280d701c6524c13189f106f2029405180a10e463e3c82590490ad6259c4c9835f12991c8e01180e101ca035c071949304c627c40b680a106f23c9c03180a5013e02543fc8f971f2a39ac7918f93094a104407b8527056e1c8cbf247f982da038c070837904c6008c07280d7292602943fc906d1e8e41ac2b5852713a127c607180e106f2028c050904d20e61fe47cc49eb8e2a526c37b499b84c609ac134901692df25bc48a4997813e028c152496f81464d0c4f5864b2c9a27c24b5c6231c41253e6d686231b45243e7c18eda910b355c4428d53050e3562442c289051636f2008d343002121b604f80a31d11209e71f86031c9500464878827002221b490489f090db209c00895530c4621b43259209122921b607180e1005625ac1bb899706c209446e848278022554c413862310da0294051867090db253c36c867d1336424c4b7482781c600ac12b80e1014602846e58d9106f637443fcc34512aa0d8c49e47f7814a028c33940118022061e07180e106ed02a628583dc8023554c03480a5013e025405180a11bbe209c0b68d9925da3c9c4368d7d1a9a36046c68d890ad612a41c68451056e15ac1a287f90fee1fec3ce87730ea253840c380a9002209da436c8272a5605b46cc886d01c2035ca9b486d8c3a0294016801b01460284254852710da366c6f08345056e22141f783ed07120ff470883dd28fe398a442c0a1014a366c0518de1013e35743f092410ede509ca1b88851b8121b630e809f014221b43f0876f1b2636546a78345023e53826c9c86d0fca469429380a30142364c08f94df06d636ea6cac61d10da495425481d300d2025405082b71bc6495c07c80fb1b2a3674a4a86950c7d366630e80a50142) (ReplayFast.packedGroup 6 0x39226cec1e91caa12943348e4e8f2f1e5c7818e491e26032c06982111c82072c2528e4f135e10c43c681e11c7619a472182011b39527607e949b9c7a022c6a54f0383ba38f2108cf031f2e0842a49cf891c913c0e78194071cb13c0e71c80ed1e06093cbda830d1c9a3e546a58e3d03b2077c0ee8e3b285e3954724949b26553c0e06d801f2312352c71e8f03040e38fc01e820f1c86026ca4981cb1c7a07640ee8e3b1c920d1415b949d0d2a395c728842301fe127c965549d9c8638fc72282a1050e2c8aa4dc75d0eca49043f4949b03f2081c1078e3f1c8609dc1428287238a3912a4dc2512f6a18747268e57095210449f254959c8a511472154939f2a395c6a580ed04d209ac71f8e4528ba38f48e282992c99521e0ef8e3ca8eb1d54a18c1db1c7950a625584a1094e39347288e4f284f10c48cf54079c7a077472481df1d214f9629383ec842303b4108824ea7b7180c5c853a5b01e026c72153958d2a39129a9c30d049d4bd603182bd0c42220441b800730dd2166038801101e650c415582cf058a390c7208e4504024bd4120878f10b24d12981d1891a95462e25f83faa0db4acc7225049855a0ae47228e59022a12d496e501790161d927cac08b1c79371e088930089db01bc19686c324ce04bc8a484ec904f126c1c5844e8b7b0e341f4408b9b8e022c72680371cae16f472990491ca245dc72583891c8e4be48c58827003e00749818e390a42405cb9b8f951cb1405eb3b8b909b8f022c726803726a6392472b801100d64be471f826720da391472882c30d2a4bc41f5ce911cb1022e72b803700d6042c0458e5503be004425e80f305a24b7404884330d39022e1f5808a96631c2c72c43eb806e0844bda408b9cb200dc9a9870b1c9100de7208e570216022c72c80371c8a4bdc04891891c7e0ff4029825d07d500de01b8e4d1cae0984085809125f20ff4217871b9c7e0fae41394f68117390472b810b0e36391401b8e4d0116024497c842f104e186c59840379cae09842de8e53209239448bb8e4b0712103431182af0216462497c80371c7e209c0fd83ea8b7b395c085939701224be472884351c7e16f4726471b9cae042c6e393970122394421a871b1c99371e7209017061a394c0358e5700225e8c72a82c70216471434a82851ca21c6c72684bf0116513c8fb93011c8639240ec8e39040238ec28f8dc6a02f394c0358e5700225e8c72a82c70ebe38e428f91c50d2a0a14728871b1c9a12fc045944f23ee390c72481d904020c3c6e38e3a8b7b16f48249016a6a7391c16783212a0e462a045c4bf021601ac05194c1059a392407993010576077c0ec8e391caa0c3ca17808b0ec648749a981fb047e097472b408ba72a394c21a808b0042590a97ac0110c46188472692f51cb14d4e97c8e3ea6470b4472c80f101da1c2c94952ed80160034a8c52d9848e1d84a6f52b3822238f2949c5cd1ca948de3ef8f8922ba450c726861d07da104472b52219c8e48dc71f4eff895e3bfa8fbc06b021a03ca8e3c09b056e495a8b9c49d093e39343d38e54a2230e5c8b95033a4ce50a27ccc3ff1c96014c1fe808e9f27188c72b4f6982160c646a5903304ca00f48264211840e08441844b319c8638fc72282a1050e099c59845bd871240cc24e80110b7a1c6c3018e4502023e4c3118e4105a23e641f391110976393c6c893db1ed14446085806b260203cc71c81df2be93e66301804b07121f843ec8f691f32393a836c26904ce352c38d8e449f331fa439c87e7109e40cc8268d4b0b7a1c6c25d8e451f321972826c0ff01013e6630f8e590c463904168806f0fd21ce492a8011093a01a408093af1f32352c08580f30396077492b82b11c913e4e7c983e88e37412472991871c964bdc71f804b0b7a01ac00897a31caa0e24819849d00d24a340ec81db1c7638e404c811f0a4e0f9c3f087d90e363da40fe904b9c9e19a472145bda092394c8c38e4b071240cc72c85bd0c3e507c72287e725ee213c413865b0dce5c6a824c10b07c6130c2979049087e0242824c053231540ce205840707fe352c80bce53230e392a7ccc09d1c9e026c72185bd0cd239627cbc3271c8d3e5630f8e4b104e100ca0f8f93abe619723cfc2b90f3d3e261908e469f0f10bc0494f8380ce1d4444087fb002a11427bdc09b2b013d1e1308e569e4f189425592550f120fa400a87829e47040415e825f08161c62789ce3d1e07077c72a4ee7a5e238f26c6c6211db6363276ec3191c793b6e001800d24411e9e25e953c8f1b38e43aa878c8b7b1e9c2de8edb2a8d16f62de8edb84d6099c6a588059c7e4be471e45bd8c3e1024159849d0b7a0fa43f3882d274916f6159861f081212742de96028cc320b434145bd8566187c24e85bd10ae1a0a2dec00f056604043d382df06ae187c204849d00d234e4424865d0cc219dc9d288590fe21d4440297f10b3216f429d94328f4f0acc3d387f127493b5e71e8165025638ec0e783731c913aa672b825d25ee38fa748c70b1ca93a265188e6b8cf229e2731c675145138862a38cc09c0b09ac13290429bef33041b08c889bc73784611836b18cd37861b18361182525b6c1d836312d9377ebcb8ba306d62ed26e6cfe31b4e05cc7984dcb82e605d47654dc784ee47dca6f4dc19796151c5ea4dbf8b4e5c626dec5ad091d36eea1d8f029b73))))) (q (q (q (ReplayFast.packedGroup 6 0x392c228cd4b06df4ebc72b4277893200c40128029006e03cc1fd86371cb2128476e412d8eea1f143ce87710f1208041878277047e0b641b740678062019c72c8f9726de11440338e5905a2390409682cd1c86080415a801d01ba0b1c722862d1f260902316c25f260504b622880671cb20b44720812b1c760b4c72482cd1c860d1410082b5280d019e228812d1c8a0b041618e431c821c643c380670c3a1e1475488811a95019e38c878708a204b472282c31c82019c0958e3b058a39241608e43068a08043168099056a41243a4884f1c9a18943c18ea91a9601dc529484f88a203c438dc03107f51c660958e3b08a204b472282c51c920b0472183450586390410082b5272904b622880f1025e04b401887191c821c6c726871f8c720fea38dc7191c82527438d8d4b109e391c0958e3b025a04bc15a802f064e1c7c129484f84d6395a38dc45101ba4d8a38ccf47293a1c6c72a84ad0e312016a4e86251bfa201238dd49d056a00c400e802f10b2128425584a7209239447268e4f0c3a4cdc9a0911107fa392c6a58e57275e1c6c39b87ab109e0b7c96a865c90b3527438cd49b0c5a04ac71d8099056a11440788031006e1c64726862510fe0c340b5471987f60fcc30e83fd25c518b622880f101ba04ac71d812f056a009401480c901a207440e78e551c7a39248cc808b289e0b3c72c8d4b1c8a390412f862d1c9a1c6479183fd080a3944725973f08fa3e9c8d5462d806e216472b445188a2486472444519dae3904033812b1c76026415a81cf1d2248e42288499097e130425d87511c9a395472787fb0ad621ea228ce91247204ac71d81cf1dae390404c812f025a0ad4014803708a218743168e4d1cae47dca178e430b9a19a472a8e4f095215ac7c1542f856a08041a28785280f1e1c9cad24104f547de01b826104c639148fb8d4a88a33a4491c812b1c763b5c7208031272a1144a038e4e88a300c4748942f2316393491c812b1c76026415a81cf1dae390403393950ea21fec1c68037271a1142a17ce91247204ac71d8099056a073c76b8e4100ce00c49ca87510ff63954a178e4f0ad611441c6936ea85f38eca03c0670cd25bec7215395a5b23954254936fa316393296cc0370b994ade76e80f2a4730094014803701ea21dc07984b51ca13a460128029006e396491c80f510ee03cc72884b31d2148e672c8f971d224124018936f1c9a605c76b8e410c4a019c0958e3b01320ad40e7874f243a0c34887824710fe390c0fd8f471c7e511472250498956129c72698071c9d3e5e01b8f970dc605aa7cbc12f025a17cc3614ed79f2e48e231cc6310c721b0a38fc6351cb212ac30e80991cae104476b871e856b0aac01782b5049e4b6472c92b71c9a0ad40698119005200dc18682f9272a187434686351cae04bc2758e390b9e395499593b30eca393c3f4866927ca390c20490491ca14e5615a82ab270b00bc12852d9856a0aac017824f057e4b6472452f580624bd295bc2b5256e524c15a8031057e396497ac63723154b667c482b4a56f0ad41559239805e093a912c161234e5f927ccc40b1f32352a31ac62f0c690ad672080370576392415a92351c85412682482b51c81486690c8e46a23b00dc0b3504ba56603ca803c2bd0a4e189496c485f894212ac2538e511c9a393c052885e9e27128415f92569e0712ac31283e89b1b097c88e478d85f204bcb9a4245806e0dc203ec10f012100de03e8d4b006e0ff4122407d806e01f472882118846395a01bc07d1ca200dc24f8f12806f38f403e8e5110ee1e341088e41039600dc0ec81dd1a9638ec724809905764b8c440c2631cad21de07f949a8f1b526c30e88771c9a01f472882111c82019c0e580ef11021e341fa89af071e393c04e943b0e8d220610888811c811e361088e411b1a394ca3a8e5704c6401c001878c9b1b21dc72682111c82072c2168e571c96098c6c6803f1cb24b2c6cec09b013a412a441c3ff269921de43b94311c7121de71e807d1ca212741088e41006e07640ef81dd1a9638ec72a8e4901fe149c43b407d80fa526a122c0db012101f672b807d01fa3914a0386951cb1090e18782630c4610442938883002a090a03ec2450422390413181cb00fa39343118411300a220615d94a080fb08447208263048a072c6ce8e4f013a4e5403e940728ea39647818e49110238e4b218031270a391a440c2bb061e21fc30e944680fb3674727809d0422390413194871caa09140e592f51cb248e491292b700fa392c71f80070b9218744409501056a525291cc2111c82019c0e5872f2472515a852c3512149401e1088e4104c6521c72a8425200d4e566ce8e4f013a08447208263290e395412283fd0862394ca3a9007810a1cbc399875b200e39240f381e31c7238ec28f942f2fc536761088e4104c609140e58d9d07fa10c42158e4b007e363472c878d24730abc9ca478da8ea08447208067039648e404c8e3b03c2078c3c64d8d84c60af46c64d9d872e03bc1f947978be619a431e42458422390413194871caa1294727824507fa10746ce42458f2e396406594871caa12a472682450e5e12947278085010251d401f84311b3b392c23e96988f2f032c06982111c82072c25694291caa07a40f5878d8f1a3922122d22f01a6084472087970c3a1e141228e431b3a38e418794a19e06) (q (ReplayFast.packedGroup 6 0x4b4720802f1c9207ec100949d1c8a0b0c120c2e30407187412842019c920554726811900ce38e40fd81d50a4e0ad49328d9d166107ee0968e41061a00bc991824e825b019c71c812d061e080c724412d825a39140aa8e4d03f63964312820100ce38e40ea8527056a046417192ed24c9080e0968e4502aa39340fd8e590c4a080401b92ce8403055472680671c72046416082c51c86392418783eb265507ee0968e4500ce38e40ea81551c9a149c15a8119006e0b1c91c8d9d24ca0c34253412da93652740338e3903aa05547268527056a097c7c993bb2e9a0fba06ac0d503f639640128029006e0b1c91c904b03f639640338e39039a02640aa8e4d00ca0ad424c84bb098212d43a88e4f1caa39443f4838d0a4e3e641f340d580ce38e406a8e4104020c3c724830d1c8a04b412242019c8a04b40aa8e4d004a00a401b82771c8a52740fd8e5900ce38e40e6809902aa393415a8119006e499429386871ca904b6a4e81fb1cb2035472080671c7207340aa8e4d056a046401b82d3059a39247218345025a09040c484a90ad249bc72a41fb81aa39040338e39039a02640aa8e4d056a1894255820304023914a4e880503f6352c18782cb1c91080610180f102aa393406a8e4100ce38e40e68119006e0b041628e431c9208041a2830f200e21d472a87870ede4e340c4420382aa393406a8e410c4a019c71c8037040609c417184a7861e0dc4724427180ce38e406a8e4103f60c3c7248203048907ee0aa8e4d0956019c71c81cd056a026403287510fd21d3c90e80d51c82189408c923f10fe091c7a3801503f639141f48e3f07fa01ec8c08d4a8407055472684ab01aa3904312806702fa38e40e6809900ca0ad408c8025005200dc69c830d05f204d426c82e30e9e1d4491f926510fe48743f485270a523d1c1238e551c8a00540fd820325e60fa43c88e5100f6102413842e382aa39340338e3902320094014803701ea21dc0798e51096612bc72a93b31c9d035601780d505c652743c08e4485c705f406a82e3094e0b241678e4304823922253c0d527090b8e0aa8e4d00ce0094014802f006e126425584a91cb23954168825701e60be409a84eb2ca909ee7c4824e8483019c71c8099039a046415a80650e921dbc9aa819d03e238f206ac17d02aa39340338025005200dc12082d101aa09de24c849d256d0356033815502fa090416892390c5e38e40e680991c9a019415a8119006200740128029005e00dc06a91a5094e4cac72a84c10b9e13acbac824e84835e64436863b0d7a04d20aacf951a961c6430e827b061a019c71c82b50062009401482771c820c3c72482e3019207540e681551caa38f471d84bd24ee513c7218e450402097c120922f0e5e1cd2171c0671c7209ec13b8e41061e39247ca8d4b0c5a1c6430e830d056a00dc1b882cb858a0b2c7228e43293a097c7bd42779f2a352c316827b061a019c71c8065005e4a24c07824f1cae391472182cf293a09ac72481d304ee517c1af87ab05c518b6a4d827b061a019c71c802f006e1c7c316875528523964a1c8e41061e48f4724471f893209ec1868029005e00dc38f80dd1cae09ac1318e4525ba390238fc24f0e3d18b631680cb093200c439ac08507fa0fca316c27b061a019c71c87351ca2128424f8e591caa18b4720830f29ea392239ac0310932046406880671c721cbc3ad815d07e600dc2188e530a3e4a4a38cc0310e320fea38fc8811c811c6613d830d00ce38e401780f101be095c720830f1c92497471e427b84f612f472a80671c7212640ea84b11ca221dc08c82b5096e393c04e85bb24c90ce6728803724c238f213dc03107e6019c1fe8339234a1cd47ca8d4b0e32390413d8e450e3e1d54216836f86de392a38fd49d3062395a316c4a125ea396213dc02f006e09ec161862c8e333e546a58339234a1cd43b1921d07fa0ad438d87191c8a032c13d471987fa0ad4440871901011c6e12f8d8d0e33001c11f433980ce38e419c81d525b2395219cc7191c920ff40338e39056a046401880250052056c7ca83fb1a9618743aa84311c7a394472b944f10ee45cc19c471987fa019c71c82b5023200c40e9815b07f618747ca8d4b0eaa10c471e8e511cae45cc43b827b06730ce472086370d390ce61318edb10fd09ee0338e3900ca0ad408c803104f60b1c16182c5058239647208e491c86074c04d833924ae21dc72883f30862395c310910f243a10cc3b18d4b0eaa4e821f5c761221d09ee0128029006e412a13bc029006e09dc722827b1c820fac95992dc8c5b217c72c863704a1129e017935284f70fac13d427780ce38e40e9809b00ca0ad401882771c76129c727862d1c820c3c1f5833924ae126c2528e3d1ca239549db818f22f518b631683eb897a12fc1f5462d84ee38ec09881330c721c6a253c2771c7604cc0988031096e129c38f8e40894f12dc13dc0671c720ad40188201061e0ce43cd827a86731e24992910e84ef019c71c81d306ba09cc08c817d04ee062431684a71c823d1c19c462d897a12dc72a856b1c9d129e15a80671c72074c0328273094e517c41680310c5a396438d861d0d05129e0188499094e18b631b83fa894f126472c84a72fd2393a13bc0671c72074c139809b00ca0ad401887710ee61ccc06a812d1c8209dc1688e5909423944b2685c922f2) (ReplayFast.packedGroup 6 0xfca727c01f005e0542726c0dd2305392ea318e45074a2dca724c149028641ea723c05d2691391686994629c87041406243b384d2180c041954f07653906257845e88d3118c23491369c7f0474a164e3d80b6015c0e34e3b85e231b4b164e39a7aa184a6fec35527e641f26e2c2312e51065609281949b3b0154ae34d9b824a07640ca4d4f820a353602a80c09a974e0c1fb4d3989d613a48b74ce7ae8a1b0a598d2b9183d2a1e2db952c910319e433a8bfc90ff175cacd856c8adf163c2db94110add21f60198283059a3c2243dc5fb040121de43b887b1b4a096c7dd487b84ca09646d148779f5e368412f8fac90eb00bc00e823490bf014404747978f2e593242ccfb50c063fe2427c5a927c52016402908f208a096c71b48059a9a3774134901e8ff727843fd4803a036098c6e247fb99ce3ee23e2d8412c9a45fca8247ab8d124d2a3c8d7450611185ea3b86168f130eac6bc43d187a2278a3c3c5eb2d051e1634284cf2bbe1e0e38384968f0308bc3bac14906111dce1bf87d30b421c120bbc6ef02ee1da44384771a18a425c1a28fa28ec731941aa8af28ec30d641a88ae48eab15543aa47578a8e617a143c0a509725122006c00d1d5a3a341438ea48eab14f42a48d1a8e9f16ec695474b83b249a239bc735150e14c454747358a8e555238fca750a8e29f238dd7370cdd1c6607682508d0f4fdcc11866c85c701bc171462d86b619e4401452986b619e405685a12ba1129e1e1983488a319f4bee43ef8eae04fa18ac3150a3e47721f5c36b05da05642a1947286df0d8cb3543398a6a09c2197c6bb0d720534c21831986120b7e1d197a6859716acb2e42b58b56144421b98428517559c1e9427189b60eac2ce84f4849f0f0c2b24245a2ee08fe97b86a0842300740a196728403116c339415b845e053c18441558b3661f208bc03522920ef4c2140d38b2e598a040c5ab01720f4424a407585a6513201bcd4f06c60dac522400f809e4dc2006c00d212a0a2c816400d851a0a24812400b8e0e0722003c4552759000e71e8003056a044472282b11c920ab472182b31cb20abc72080d302aa38e47ca8d4b000e3934005872f246e149c1228e5480170ad40888e45000e393400182b11c920abc7208f692441001e00182b11c920ab472182b31cb20abc7208f8922b9000e15a92b300060ce426182b51f2a45cc08b400380060ad406e803706ed000e15a906d00063e546a5800704ca097c0ad8e3f040e3902003c2b501ea3e546a5806302aa38e472481d3000e495c3c488370e5e037c0058e4b001a39041878f1110fe1c6c19c861d00ea09c49938e4c801b000c7ca8d4b001a00f471f8207056a0374127400d8006055471c8e4903a63e546a58063056a03d400388370e5e037471e83192752020471f4007800639240aa8e39056a037406c800f013602740068e431c9e001c71f82092fea392c0ad800b0e5e48bc10093a91c810806187823e82b70ad406e8f951a96097c1278e4080170ad47ca8d4b05963b72003c00302aa38e47248f951a9609940038e41061e23ba003d3a50007392415a80071c820cbc16f8e4b1dba003c04d8e43041e027472782b501b25fd471f80991c76002c001830d02aa38e40e980f501be3e546a584c30402391408b815b0eaa0204397875b1ebe393499582411ca902067ca8d4b04ca0ad407a82110101056e0ad922330410b7e15a906d065e026c72182b501ea3e546a5836f0e6e1eac72b826b05be0a148b2436f9f2a1142197c1551c72074c15a80f51f2a352c03188370e5e0ce4100832f06de3912197c1551c72074c7ca8d4b056a03d406c80d7001e08047228e47063a0ca41718e3f007a099410892ca85c7081c819400782aa38e472481d3056a03d47ca8d4b000e22047884007861a055471c8e4903a60ad407a80df1f2a352c3aa8e3d06320444722825f05c6392c7af8e4d0816001c001800d24a63632171c03f0596105c965872f001a48bc11f42cb807e105c8264085896654f2003c063106e495c965932d0e5e1e24003808502b208fa164c2fb20650ad601b81f51c7909ee01f84171b3509de160951684e3102c8264203a3f60942100c037251a38f20fdc05323110556007911c825b12741ff931c81ab17b430c408b8822507a033c41d1425003e0aa8e4d01aa38ec00784a909463954a988e4e801f055472680671c82003c72a8025005238f404582451a96396409692f11ca23c8c72292df289504b6078953c80cf003c72a812d0592390c04d82b505863914a4e80671c7201941678e4903a61d443fd81fb01e200dc2e741fb81aa38ec0aa8e4d0ad215fca9d8e4e825b04b40fd81551c9a019c71c8119005e3e546a5840b270a18741f687e5234a093c18694d3292504b60fd800f1caa035471d81551c9a019c71c82b5005e04b40ab8f951a9638f41208e4f040621f2096d49b00ce38e40078e55025a0ad408c802f04021d2c0e98e49005e09ea122c4c12a79090625c91948403003c72a80d51c7600dc04e8f0f1c9d07ee0078e55004a00a47738e50825b0094014803701ea21dc07984b31ca1003e017812d1c8207ec1679353025a39040fd82cf00ce38e40ea81551c9a149c06a8e3b026604c415a8119005e4cac3b287e90402499404d809d001e390c72783ef0c3a095c335832f0d850806017824083f7))) (q (ReplayFast.packedGroup 6 0x42c143415f861a04a421d92f91dca403c08d81710a42057a2dec42f25f2400a17fc49d07da16f42909122825310bc94a900322ee402c24e843b201e0144103806b25ee60348c480891fb20c3406b80dd01ea3a1ca2e80970dc60bfc08c82f9024604940948f3f1f1618d429081cd202a0acc93242ff85fe40caa2ac42f0dc653a2a26c3273019512e2829196a8931234794544187ca243aa1dd73d1c6950e621689aea86317ec13f866ea85f05cc808542d82e63f12790cf21039a074c7bf4f219e42073c79952878d8a4a1aa14c4eb0269507e05194c6a49f02649275411a37259ec9fa5407a2964554ad253f380d6013cc2953e580a60f7a9e7c4a12b394f069e081c0a5cf101497353c1a9f6066a9ddc09b055a495a9dbd6570a7a29ca973d34d007e61aa74fc09b012e3a7a95bd2b725ce5f929d9d657151e154c67853658d761afc31e4f0789263c1c2474c05a6ca344c33c8c04a6cb19dc33a8bee862319dc33a8310a52f12eca72507d8c921784a564f958cfa557a10cc27f0bf608627b1c6d5252d37f67ca837e9b030d7c9b291b486931ef441183490d66456a3ddc1e5032d1ab61af87ba8b73154cb1345b5984619d460d45738aaa1b140bf907d1bfa1dec3bb877f10d61d9c4109263107247443778f6302f647e42ee86ab0d5a108c07f85b90b6a15cc1a4834d013a11946c053af803660b29d2c6cf0c9e1baa979c3612729365e3298d9725e54e862db93248e4b03ec3924e558b6e39529b1c4bb08bd3b3641588290f86223c9b14d719ae205cc766539586fe4e36947927ea70b09ccb2653818d1e4eb272ac17f0b2a39528f0c36323c14b169b892c48e83067c3a0537186c20dac565472588ce126c392536f8b364aaa91bc36110a6496493186ad246d4d8ead39236a6ab166c56f53538b362ba29a5d32b06c22b829a0cee5265b5f0479f532b8b2e61fa993cc9d22be335215bc2bb056e411a12bd14304ae0b44bee431b86360dca992c3612b21392e7258588a64713842e1852aa63b0dac93c530386d64772374c6d109c216cc37496c50a55409633a90248e6b155439a52f589524f92979c5972c014bc636b95f0929b10244a652e388ae606296ec0fd30614b660ef81f4a5ab1284bf852cf8b364f023a0c1cf0e814b2e12f9454a56f128ca9f520d88624832959c463104d220e24e8882a3bf0a748ef526183b64982949c5a92da94a2e07b981ea51300e4c1c528582e25fb2940c51d2fd549be03797e6a4d3168c9e74d4f8372353a736c43d15b9366e0d78d9a83c3025c736419b83c2066a92ec10930cd494e01694408d4b163c352523d80d24e0291cc2f92e2d189e3688626a46f0d44bca52238b4a5992910c5912509487638a95dea433194cad8520d89622222675c5bb19d547ee3368673097e51b2082c1051e5147de2159332928704144a151e580b647928ecc1cd305146ae144982aa32b10c49994d99880636628c1c6b70d7e352a8bcd28b0c1d45ce2aa959523f111a643c95fd105211a42b6515faec245769478f10a26717542b684c3089636f23f7c7ef226544de2dd97aca23b530c35c93c4a2231ed4189501d8b762f7236dc6db2039443e09d95e0a1a716ec1b59258a0db056483650b5a502358284bc6df216a542cab982d12751425636893e8a0ef11249938446a0db0dac17691c2a0971524aab504985da4732816c59502fe5a42812c59d2bf5407e3629574a0371784b554f0587ae3c12106c6c70c92178433a820d2959401e1e794ba9f2f194411e907e97bb540ca9197fe97b3138cb07932e852f0d6c05685a122be0a5a4f5c67930e924962f683d312470f14309478b88b6428c275815100ba0154a5e40a980ba02a2162cfaf17ba2f645938f97144e531480382c50d6e1b7c378861517b62f845ef85370c964e2a162cba5164e5314803899b258e2f1c38a82c50d7a18545ef89d11af60de45f08363047a192c83a42c58e2a1bd4297813717ba2f1c5ec892512460b149f1861b0b1a0e8c02e84fd2e92259c40a42c597be3e5c5ee8ba5164e5314803899b258e0bf45ec8e470d860b145f0823d0c9641dc1d58fc917ae5adc97042c5964e53144cd92c70f162e9449289231c920b148e282e9241a27aa162c99b058a39344f55007b01e1c54b2698589f2f1c547cb4fbb8b1a4f8a7d7c33d26e53e5e18186bb0ded2f760a68abb0b361c547dd8bdf026e3ebca9a8bdd1f2e213c4c94fbb828e053c492892327aa18527d7c6c717be3eec8d786c717be1b245ec8147124a248c7d74fbb8d8a2f8c3539693174a289c5ed8159178e0d8c8e14fafaf0245ba7d6c6c109ca139c8b780d50a0a0c227d1c5e10f113e662db91f89f2f37f45db4f95a3b20c4a7c9c2ed10c5211e42396aa9f1312742634f838a62562a3a2c045075e1d140584f7b8bbe1aa4a46866e9ed3080435e969a9ec7019403181789e8f4f74791cc7110e53c462aa93dc9e1f195c5b04ee78a76358276ec53104e13b6e1b092789daf4c4c3394ead85e21b0a754c59d24b13a962cc96249d231a4c38442f78d7e0be417b96869cb3138c22d90a30a29395e1e2861a9cab47c444587bd10465b3c1a44ab79caa2ae41a88ab69cab0d5c1a98ada9ca70d6c1aa8bc487c31b241f04e4b832606640f285829c23384c2338e109c8b397c7b14b7f9c8a392c5bf4e51a706) (q (ReplayFast.packedGroup 6 0x1403087150de213e400c9535278a26942d989a8803313e4002833d048613f407580e7251a01bc45288fd0e2a08c4012948101b201c401380190b8e0704acf83df239e27320e0c8cf05aa130c6be88c711b2224c46d402581d603a427e80e7251a01bc4529291004a226c0e092db22b12296180800480df01bc03587fa913703a427e80e7251a0094b8d929100161c240e085a722b1171e121806111aa04ec4d144fd81d6039c06c806f00d607d44e04243919e090c45f88b72f9614ec99288a484875f2c27c40eb81d6226a0abd22f0e5e3632075c15701ce03640fa84fd11861b9c45a9739048603ac2b08901056a241c48184e30b8d055e07380d903ea13f446186e7116a090c2978901120e3b9c43888351206149c0ab85da920701c403595651b59055e46188cf048622d43738901120e3b9c43987d309fa055c07380d903ea240c297806100d6127429390b50e060e14c25983d12135f0477245c78b8e149c771490389fa230c37388b50486039c06c806f00d607d46d1816f1da224060a6856091db15a422f44fd80de01b427e80e701b207d479644fd89fa243407380d900e201b447681f51e6d23b607380d90c4607d40368f3e918713f448689132e72090c2ad80e701b207d4121800500e201bc0368561067a23b47968f370c463cfa45dc677262d22d64618025003222d40a880e701b207b4121800500da158419e88ed1136240c09d8eca916b090cb9c855b0a5e241c48988c30b365152457c6c10a2913f6037807109fa18fc33e88cf115e22fc4ec85f32cda25441b195a5111a1ed48e682ed12e522be038806f0dbe17cc32044fd800a1b9c4bc806f00e218fc33e82430a5e455a121c8b509fa018407380d900e201bc036806b03ea22ec4d888af135a155431f9539201e3cec6d890010cfa3af48ab84a9048522ee27e807100d6111c26184cf131222ec4f689b90aaa3c442cc959289fb22d427e891291fb01b403588b99b9635fc0b88d68916b13e42dd890689fb13f4367807100d623f443491d12e7211142a3855511720f2445a48fd80c2203c48088fd00e201ac222490189fa226cb9c89090792240c1d1854f01ce0364036806b03ea58e4acb44fdab7e21c441a889b09fa24024a4c14d25e92406038806b2e72110426184cf120215542cc85dc89fb191c2f080052b7e21a441d889b101e1b9c1d1860b1ade35e410d86ff067e5ce448082f107860c2448181370a9e13f2450c26504b2374244bc6c12795225605e82a891270d8c7c14729819201fa1bcc5350e52167c4bf41f78cea1784be2400581ce03640fa8949000a22d41bc88bf119e22dc773886911261ef445081f70b5605340e1817d2ebe22920fbc379129222fc45b8ee710e220d429d86d1112e07dc8fc400592920de445f8949000a224e036806f06620d7449388b6870715847f141f780e207dc7ef806d1e62149c4a488cf00e201bc036806b03ee236c7988fdf1f7a369c1ac8895256100164c78547119e252407380d900e201bc036806b112607d44508f311fbe3ef46d386d322960c3c9f48873095207543e980050705263e2a384ef12920de407480e700da22842b08f5306e2263a4a4cef700da01ac6e6894906f215824a4c0e701b207d41bc88cf01d6039c036952f2a260534798894913b2149c2e68fe4929301b4798806b1b9a14bca89806f1f7a03ac7a789490662543c1ae86cb23a24e4c4398fe50fa6149c1bf835911b5252667291d110e220d44a488c70a4e47e27a7c159061e236c1ac9582933b0534a489842931f263c038806f30260c3c2909060931f01b44c78f4f0a4243021bcd54306f1263e038806f00da263a1bcc0e901ce0364037806d06f213e4be381f51f7a3f6c1878f30931f604c7ac498980de01c46c14985aabe1af49fa497f8a6a55224bcc35d00de01b419f82f130b9233e46797d5133a26244bc85bb212a26140a694570b1e16644c7897f09c60f0c4f154578a7651562dd90b4919f262446785bb09f2267429d90b49a6f0174b444ce58da21b4c4a44b9d86a60d54563494d929a2e7469b865719f52e76328864b19f125365bb8b9d0c922e7a11cc94d1c5a08e4889486d8d7e1aec360864119ca21b2a26c05f273d43763368673059a609a1bdc0f106f5253686e894d1c3d190e1e785a90c8550761e4855b0dea1c1ca0e51358c9644d297ac5ab0a2d489635b93eca02b094c7ecc5f1040e18527c5c35f28e13a0e741819f1dbd3dc605095769ce755cc1ee41298252217a096c46f008a0ffc1c4812d30d20ec2730c097013a39ca2bec57d09725d9a72fc5272449391636386c91a491cde3aa873688ff11fc3844c6d8d861c7e27584e9006904a6c06920902510e761ce8c6c85ff397c722871f1cc104a6c06805123120374a2e810f01ae04a4103806b05fe18dc21f82f10c6a45242b0471f88de3dc22dec7550e3d0bfe0289189021e4bdc34e412980d60144217812923120374a2e980d0dc60bc493382ff0d7a1a1431d42ff802217ccbac415f86c60d64955412982be04a417f82d127524be42de91ee85ff014410382ff0252057c8f98f8b085e21b41824f8ba5f216f6a268f3e85ff515417f415fb01a45dc0af92f92015057e103805102be0bfec05825082bf10ec1fe806b0c3a09342de849d02be1d943f482ff25ea0fb4290900f225a) (ReplayFast.packedGroup 6 0x44a4b85a926160f0c4c7879722ca5932a4bc6e3087e0bc42f991e5a92a1f12571c35915c5021e8f282f1087e254437185f3292a593434298411ada1f1434e85c7073a09341e187850536021aa4ac4e30d8552461e594910891524e4d28ed0a923013c28953f3899a13540795197af76222a317c53b170910fe373856112a21b8c00891e505e2524c125862f27e63654223843f2b6e04a4636863524ce465cb8d53f385e2254437180110c761a741f8964d288a0c2409393f3006a0174224408780220ba40438035046a049c18440878022007c00e808729221122a49c6e31ad9524677b805d061118be318862f088e56dc8d8869ca3cb25443718011099e0bc42f9964d0d0a61046b687c50d86171c2bc8c6d22ca08bc184935123c952368cb9770a3cb015415449d38042274a672d47119c9254634286e323ca1b8c4a894e8a8ab053ca2a54878b9a52060f28588a8ef2b8c2e18ae4a8eb0d6455b547383e23f8aa38d8490a2151b6383869a96530d645945463a2be2a2aa2fc4b11ca142562dd9094a7af16ac3608d6907964f5a14bc679052d51560a38034a89f0b6494d543f8a8614d454154298b3e164458d4e49829239242e38c6ca83f092cb36540d831e50a29fec4e330860f2c1dc93eb8be63b429eac5990b2e34028e5c5550d9a3c44958887104d6472a9dfcf3118d94ee638f8e3aa76f048c2e553b382460cda9cdd2392ec94cb61b093178b765af2989c5bb0a763af2924c927162d491e6b486c299eb04940a84ce9934a226a57ec5970b362bf24bcc5ad12f10d261aa836b2f4216dc0bf8349111526ce9728c35195e26cc5818bdd0b7633c24d9d2e5195e31dc67c8c35136633a46578c7706a230d4356924893670d4436389b30b2e4c4c33a867719c62f8c2d68709017a491c67a869788b65e24a4786910d2e50c47848895045e00d2989c3510db2434c6784e5586aa3952983c3532c094c1622e866ca5cb4b94983930526264c5c52b85551e224ff443385b724a632a298bc8b51e8d33ae2db8ceaa6274c148fd9312a60f47ec98293072ad23d1a989c351260f249c6535305a3f6249c63752e5981230648af8a38a4a70dac8a9926324a647728e1c1592385494e2d8925330354ade2db954c8d5b478435685b124a705f4856524999ea32bc61a92478b6e4782811d0230a213caec0797849a6f34dc05e8f2a920316b4480522f86a2291a347c68d0d1e03ca8fdc9f1183227c41b58c5ca3cb1a34a7584b727594736363947ca33319dcb4b516f80be26928a7c64f19ed1b760bf86dca293269428851358b36166457d498f8a2a03ac27384e5045e08a401a497792ee263c62e50c1b02a3bda85ac1db02d53cae2d589990a22139c4524d5f9b423ed40b98f2a9abb15ac95b44fd89fa357c231846f1ab9229645281c69a6f16ac4cc85110a2e139c27283db1a6e016445250878aca4bd283dc229134941261af94ff209134de69b83daa06740cc9885041aef6602246cc8d918ba0d5c5db5023829a408a72fc1d50236397a819c1e32cb5408e360943e9f5b393c1844107820e03123cac22124b60b64421879522690016002941e9ee300147b84c6d800a31b238fc0050e3d3d6600291e49e9f00148fd4f37800a3eb276bc0051dad37160028dc485ef001417b4791800a1e4269cc0051a7138e60028e38850f00141434f31800a41ea724c0051c91339e0028ce69c77001471d47ab800a1eaa797c00524913bde0029032859300141644ee3800a5fd203ac00500e9045e00281169da30014bac4ecb800a4f52750c0052ff138c600292469c230014bd14dcb800a5d226d2c0051d41363600290229aff0014b8f4d7d800a5d126bcc0052e6535a60029740899300142644d5b800a4faa672c005260927b600294b093d30014a6049d9800a4b924e9c00524a52736002944e937300149dc49b1800a46624d6c005260d26a6002916e81e700140794035800a00d24d2c0052291268e002914e93270d641c2477386b21dca4b3c96715d60d6c5e3498f86a20d5457549898cee264a4bfd39b0b0d25e600280bd27ce547cb829247038d25ce3ff86ab205125461788e5092274094ab8490d8a9e236a483c23d1bf9240e2259840920302f4b8281c7089658fa322c5f30c8923f637c96a32d25239e05e82a691c319543238b7491b740949df48d986a60d445e348d5818e52ac02a8514919f33a4b6d8cf8918f001438f97f70069230e36188bf800a4c4a138c7892b4609c245bc3ab194922d69db93b2915f09cc22848a5aeb6072244dc3bd0f71115600281492e8d0b9600280bd112a0b9417385ad27ce071c7b884cb08aa523a2e3c24b2dc515ce091816689fb38446ad44f987120eba121c231292d0706a22869a81d722bc18440e9829a4f2c360984281cf05349e586c10a2103668208e3104b6421a038c25f1e9100268d2800880df0d542b9406da0ae37c413190c480d70c04b8a40618c963c7a013c5372a9100962d1940c8033369479781731fad001607480d9000a0ba427e4005800a03ac27e80e7251a01bc11880250486229447e82d5119e006447089e906b24ac436889d28033090c27e80eb01ce4a3403788a52902006401288fd119e0b5432a88e72c360d644ec85bb12dd0066036806b26590016036824309fa03ac073928d00d601bc45288fd2e2a)))) (q (q (ReplayFast.packedGroup 6 0x18b62d0862c950f163c543536985664f3a976c04526d138fe0ba8e3e9cb3169472c40cd819a4bb2851c5a52145005e04e80169e6f4d0c79b510da6c238e26c6cd8d29f52b8e8868ae32b01564e1ab835114452f2eac98bcb06a63182ac9c35706a22eea4fcc9f906b20d444fb559195960d6c5d1558b980e0d5456549f993f20d545225581a21a318a5ded549177935e64f38d78957b2af4576835b17912af61ab8359157955deabb8c5f06aa2bb2abbc35906a22b7aabad0f11c1a101487555718e6e4382ab6c05d07bd377e6f186771bbd55962b290e085bf0b7c4ce555793ce03a4a8793caaaab05bc7bb555384360c04b0e860eaa9f553c2cf859115a5553e622859515a14a4e360929305e50f462cb8c4685e70bcca2a83d11af955362c78c86aa8f167c5784ad7984a0d6456b490187462402aa1d54315ce0d64633554386a20d5457a553f87c65f32274c5f507e20edc274983eaa77165c2cc8b788a8729d42a18cfcaa730f0c4c74e1987920534074984304663862a01c29f280540b627085c3205954de8e892b110d20b543bc95e3055154be008952e8f0f08cc3c3552f90da0fc46be552daa5a2a9c2c98aacaa5b16842ca8b7caa4f1b443698c4eaa430f2430d551da8aa5c6aa8cc6c10d76538c9b254638c7e55ac31e903b2dd549963238a8a978749941ab835117854bbe97794629983165c660474f8b6e1d3a9efc6bf05e60bd44f6861295872b0c9ef8af4a8eb51d4323865516cd4ede9db8aa306ae2a72562d519158a0d5c57b551986b20d6c5e947a58f4a0c12811c14d2045544e0a6899d060a543e1e583b91af9541e0a68024aa0316642cb8c36a9ff0d4c51254fb86060c2c0a48d7ca9ef11546be8304a9eb42546314ba1a9ea0d5c1a88ba0a9eb301c1a98ba2959f166c56754ebab9a167c2ce8aeca9d3165c2cd8ad0a9c31c0cb0a54d38b32166c55354cb86c6249aa55d14b10e61f4ca0395d72d853eb61798fac934759f44d1548d8a8e522a567c599159d433e89894aa84870cfc1214e19845a2692707c5ab029a59d4073851109ce26a2455c36325551c8e39188ab1c1e105470c4df59bea37e420890cea83743442088dfa82130424ae753f18b42165461d53df86b62f429e0cc450b2630da9dbc35b06b22c927d3c71f03223e9a977c35106ae2f02972c6e70ca64b928abc6e725c943662e891e09f9717ac00897810c26591412583cc8273184409c43bf877e184a161d46b05853a160938150816b02d42494e5f80ae016c0e44dc58bd6542c1c79644879b0f041e6462f879e184a161c25105860a8a1e6c5eb07aa524a11fd4551b8904be2ca85a11a1d031ea2a8514810f04bc0438935079a1b9c043812f065a004431791af26be08cc118822d077627b42b080c708aa397c86c93b72f124f0411f4e5f84624f7cbc48e412eb9031e72f8087235e08cc11886e7025e0cb406383cd0bda08b438d85610c5e46bcbae98072dde111c06e92f728861a7433e81f122ae3a147e282611fad3a160f892ef1f963a141448fd69cbf021c09783cd0d9a18bc1968e5f09864fc238dd46b0e354ede04480c32447037c83b50d9a5be4be483b423f801608fc2e297152d62403277ad77b276d3b564f68e389cbf4c9c2cb85990c9e2de25c0d18b0d312bee12897372c5d18be3ab864f09db151c31743cd8dc6021c097832d00220bdc2f594bb079a55cc1168c6d0f890cb61e2935e863f2aec33c8afa827313fc361412f825e0cb4373808707a60c343668ef50aaa4744438883509da0c7c5c0864f08ea04e45804b81954a58ec5b744ed8cb21934b978b80863f3b545ad412facae13b4373808707a64364a39831f0656397c1168233244604bc2f686c2a44700447658ef70c25397e86c86e7010e0f4c276965728e60c7c72f8123061143660438f53065a3bd437383d303e213b4b2b8dcd2e2a0c048d74f5390be5df430d4ef59dea193c32c8a709deb284c3268a1e9d7b0f3ca0d984c9cbf00446adc61b077e356a276c6e7010e00442b39781079e190c30985f128a9134e91185cc8997134c26580f2865b021c00886e3297655cc2f5805f065a5e04b22824b29250cb6373808707a652ecab984ed2cae159402f85eb0dc60c344b183d927f246cc047838f02a2542c86d966f0cfa0c7419690d121b237ec77a8f531d7a104472f44ed8dce021ca5d957300be17ac37183d300220f3c1df855d2ad259146b4824b025231b42e2966f09da07c4a46900ca98f059c19a543fa87e151c68b4ac386ae0d6456154aba956040c22454c18cfa0b54a3654b182521112a31cbd106a6319a993c5970b32340a932cbd306a631a28e5d46319213c461dc8d7e85af19d4be941399e2221cc3e98871106a1da41ac91f91326472c2e085bf0b7609ac16b82dd027249940bc47ad86ca1eb2043c08716ae5284a58864f264d52c65aa915f16c92d5e323865516ae287c8af8b66a8eb33543278b64956f2adca3a835506b62ed2a56c033004208d2a50ca1d0c9e2a5a90cc7570c9e191c2aa8a1ca29f144421b851491c348644709219229e2dca2c4c025303a42b2092c4e30b46392c0928588a93b036cb4e549b9be209a481854978d0a1a6283dc6e306660cd4126816329951e5e28a85a30b8910fe0ad907a810f0bc421f86e3010e17cc3cb85010d851e5e371843f12a2) (q (ReplayFast.packedGroup 6 0x4b4a1d0c3a10069226645188991cf222a276ccbf31a0a02b45894e7d9cfa3b62b4ed8371b755a461ac835115d15a261e58024ad0f19bc33885f908bd5a160938034ad070f04a2a4ce9829e33a4a2a55718ac255c2982c7ab0cdd0e8638f83a090fb22fc43e8034a4d749acbb58584a217442c05188bf260a00d2092c12528a959f635494b0957f2afc2cf859517e15746ae8848eacf715b489e84dd1a2d59debaf965d228d59d602c9158957f2afc2c88ac0accf165c63056658cea1c12b31c5b5308e319c33a8c5eacbb09cc0be8f68acb702b469d56578c924d02b22c13b161158fe4408d0cac7319d433b8bc8ac5f1b1cc31562d899e57261e197fc9e670d4442687050f961f0cae44db98b6219f44c244fd9b5205cc79942ff9b7213f40b782fe86f34b144998b3106f25c32b13c3b928a958962859160ac3b26bc990866cab6b440c0b49714a0d743b483555a1a88e55d6c1b86989fe733ac7f94e039c0655d2acfc1910269439677b83069c07380c700841121c9380e20e84031c05155e1d48556a2c33944afd455792da5c3401b8de31bbe3c7c366855722c156560c88584a20f567caca9106ab3f4394700840f21d1566e1ea959eab2b106c2008e02a4a7494c62f557daafa0dac1b18c5eaafb302c1b08c1aa2070dcc88155558ace55a487e5159a2b2229286fcda721be3f728acc0c301b64562876c35306ae31aa875ca6506a22952835cbc506a22f523ffc6210c3e41aa20ac7ff2aaa439420a90ec8fff43c487590f889e31ebc1f087ff107e13c2aa2c5f910fb21f472953a3854e06fc3845111ab36565266fc6d90e1e44444464b3196620dac95c8c629217337c4854d138bc2182a66fc4232a8a38725efc3632cd126264c48cdf0cf22f7a1d0c45d07412bbec3b82a2874b55f41d28d24936f4e8c5774933ae1e0d841b18c0c925726dc499892a874b0e941d48d12aafb0e9c1d48d049cd719dc73550eb87fe43aaaaac4090806439a86fc4051fbd32a61a48ca89afb35f443e90dea9631b1cada540bae9619b2884c0310b4611747255103806e440a883ce09080a43ba881c5c52d6243ea092c45d0249437e35f8e531af9402e2f785a51da600d2780c54f0a852a06540859f0b22280a729c4590ce5389ead085848c830fc493394b10c81386ea7d8229045e53da5cecb9d1ca62ba270bd7811351384e78d95551c6537e602f90de884b15ac7134421a816402a20cc421220e109420c841f1c2536ee70d91032afa37e23a0d0b31f56427487e8f1b0e823b1a471c11b11c536e66dc8dbb1e01108688384210836104c71644219c2e10848844885801a1094442561bade22fcc2a68a32ac2b00c41ee55c78aa61544510499d93ce571c4ce516fabfa0f5c9d79331029a039c8b78510a20f441cb0a8415082e38cab0ace29083a449aafec5ab0b5a0f5aafac14d07ad3cae34298411e565932aebd35907b519163428644861f363c1878dda9e6f3cdcb3750c9abfa373a45ad0c91169435e6be95d6a193595cafa4ddda0c205cc7a24d739ae643226e9cdd30c42188c86b4dd3a0b6187c833496b92d6374c30f8ddc965b2ccc9898b2cac0342bc88555fda0b6102c82f510b8cde19c405288bea20f442c88384231c293a1602e8e84abf701741ee557984c63ef24b5c62112d53d568618f55061e418a86fd6d107b940b61aa902c9ca300c401081508e474e0c8d18e50800700ec01c800284731c8c11c50cd80ba017c1854df9a20655e24d1c6bd0d72268a6f9cdf9219a108c20a8df2a19b37fc20b90cc9beb37d486f55c78a160ef4ae355f58aa614e454755f3a98a217c18555f186121b0428950df9bfe437c20590d4abc71afc2fa85f72baf515418250c9a192432a92fcb3d02b22e12868c0f124bd0dee0f5837b272543266fd840521a137e686f8df9083a43223b5c76b02f51f1e3e386ea8b27164c65a859515d9551e556859115512bbe5778595197d50a6aa38cbc962350a468e8595162150962f78d689e6350947988ed0849f26641278024ab23086c30553c1adca4f02ac5d807091d4f3e2cb8ba8a6474c8cac552eda5da5642303c6eb10d64f3a18cc319131d13ee41d880f0c0e1abc27d4901a90a081409b8900a747167caeb47a5a7461e9245bc3a7116d164e2d0859315e5578614e8490abbf166463c55d78b222bcaae8d8070881573611487909ab70efc4d48d5aa7a302f49e855c785e60c12516c53b145927d61ac835713e9443611883c92219408e2d59022a89b56dca2642df85be5c8aadfc597167956e66f194ecab6f26744f383c11b1956c604894d1298a5ab2ad1c1f11fcd567e1e08d7ca99f0d64a67559daa3e3694a47544dae460534a26899cab370d441ab8bb8ab2b2f241a98c5ea6c34d84ac0c6150d7e544eb478dcaa6470d641a88ac8a5db0d641ab8ab4960f163c583510da96a443430c86bf02b508fe9b097810456186c1ea823ea09303dc97642f38d820bca4a6c3512091236e2a388da91c323844a64f8b8d9e3e2a8d5c6d726451ba629d86e8819f03dc8d540cd819e03326bccd792575512e4f395129c1f279c70745c78bee171a073c5ab01cd4b8e1c9944a8bdf169497143bf8bde0efa730c0991cc139163628e44a267163c89953d18b2e4f4218ac6d706294f3e36387208f1716943c543b3807a0eca43fc58f10fd) (ReplayFast.packedGroup 6 0x177c41d860f07461fdc09281f1067e230c1b9896d1fb53c06037821b0cea166455b8e8894f319d4037821b160a29e273cc5bb1629049609280249bb32af4b1c974116130d8cc304ae7a8ea0d645584a799d121b3437588691076183c1d589e493fb45d4222406fa35e01bc4668cb716120d644fe8c3d010e4bcc63f49fd86b256a42aa8a78919b46bc03788cd13fa584c1a7806f235e27f4b0988cd2a4e1b9c6ec49fda35e01bcaa148cd8cf2233403791af0dfe39e417887010d9a27f418496d7026e3d1ca9b8ae69cf3021c6648aef8da214ec2dd91b693fb1bfc03791af28ae2fda4aac44b04e619ca466c8cd235e01bc6f1952712aa5b5c8e849558e024f32486c927189d23368d7806f0b2733246f189268687264c73c81ac834f2244ad240eb9fc60cfc059c087201d01be037957700de03ac17883090166069c4fc8ae322a221a4433882322a60d441ac88cd15c62adc0a794b50e065964577827f024a1d84a3b96472eb244f20d3c06f01d60bc418480b3010e27e457197a910d221c44118835156e053c57780a304fe04948148adb15e6249c1a192a6816701bc075808713f224344f2406f80de03ac043901f2c224bcc9aa406f8dfe255405980eb05e2164c04386cd24fe21cc3e981a702b60c245778137014609fc092806f2ec25b3ca9b406f98be29640378cb481672c140758087203e25540758087160a164c0598cb125e631e20d3c1a72c7102ce043927f10e61f4c366867705e23c0405981a7061204dca9b41a78cee5d845dc40b390e220d43b48869101e1de4043830d14b204eca4c817b035a05dc0d3978f007203fc05993b129bd25562c98aed0b872b7c8af89fc8b2716640758675069f021c80f40eb8b2655dc2c99323069e0d64b7892c50caa49fc974886910de219c438867d10761ff43f69153106a236c4f294b5156e50c4b78865506b20d4446684272f4225dc0758760869f164c929865526461b4c37588690f7a51f44f2895506aa0bb49b8837529522bdcabf867d0b62616c139834f02fa42b457985c315c525564aa85932646494ca3e89e5296a2adc32a86d30dd621c441a886f0fda21a43fe883b084e25dc80d8c692c9a1a1413f80eb1185406e32a86d30dd621a441d87fd10e220d443787ed084e25dc4aa8adb296a2adc422901b0cfa50c40758c652e7a27e2a3ec65511b5494e55183551691164e2c995cd28fa195493f88730fa6572c605d7611815164eae6947d0caa306c93f967d10ce53ac9298592acfb573460d947d0caa46bc93f901f10d21ef462f966306ea52a4139867d30b632e2ae6c59928fa19d432a901eaa3709cc8a2547da8fa532e5ae8b3b29962deaa3ec67528b7546ca3e945aaa371684a8d547da8fa546ca97c6c502bd546ea8d8aaaa8fb546c59f545baa362d82a0ec675203d181e36286070d5251f29fec3a90a6513ee09b84fa8dbb14f436e501b8c96406a884c4e322112c1e2cc8b06a6c3007cae6523785e254ba7d3c01d1f4d48961189360847f08c411f4e538bf2394a44dc4e5113544de912941ca0f70be483d4fcbaf723f2a898c351246d01be2cd806ea1a71b5c86946dd8b361b727d3c0e11f4d436638190d8a21751fc9fe48c78b0e231a6cbc5471b2d3a9636b9136876710741d948eb803623aa075c5a3024a442c1e580ea9d1359f494344278cea41f42cc85511d4a13141d385b70b7611cca2d84269cd70eac3074baf975e52a45e04587814202942c34e63820e44c4350454b9d1239ac73145338a9614cabacc67d2fa14a5e2f68673252e5f728ffc0f123fd5d5e2d5801d02962292ba6c1e92159150e2a18f019e0214d453b574b821a0aa2ba4c5a108f15d1ebb9869eae8b3024a278ba4ae8319d433b8ba6ae7b16dc8b9573984e658ee33e866ea05314f4b1d4dd9a50e40a4b6b86552d45200e401826904ba3762b9ad2872432522a9aac59926a9230e342964d3082603c8bf863e8a071c2428188c2ae67013c98d570582860bc411484551dee0e74b82505384c6414a6bcd3cb1af22f62a64c87522b338f4452805722b123ae07080a301ae038c07294c9231223aab94c0a311d7004404f88eaae4728948b98ab8ae434a542235659917e028c57740d5a68626a406a48eb801a266c4754a2d945a5962b8fc4cf08815c6604492f705495b269338d92861f0c3c70656a3ad46288429e8b94a1970e94865536f86b24dba148c35705225b24b35518bb00e462c3385717991a14c464a4e3d9c7a59cab87c5a7031e0842b7dc229045e0bec63656f793ce05344c783cb0772573401a4be58b32165c5f2540380ae500a811d02316c935e66bc95b71c1e4aec17d8138a0472d7446d8b5e933b0cfc4ce9022aadb56645204d93aada364c18456f186a20d6455056eb85b24ac2b72c25906255b8ea3f93ef2c4e2662b6dc22129615b5612991f3309d56eeadd8d24ada309cc46e41f7875607da86bc15b060608a486b56cf8aaa14ec52656c5992e46d466756ab845a3b52516c55514595a8e2aa853b14315a4684490432716096493d90b2aa8f551c2ca859f170d5a2e2768b950a622e32b00c8752c0159d645296752d155706b488af906aa31aa969ca05152e5104545526b89961a7286ec3090b5a1b0435d86bf05ea35f486e80b908b6229273cc2d52b81233e169926a874b0e9446748a38d8e))) (q (ReplayFast.packedGroup 6 0x3c4636a86d717251c662cb8b5e89e31b1c278430785e23c4438c830710ea3e9ebb2920728ba0cd47cac0ed02cd3c46178937323de05240a192ff2ec93c1e1b08b4a9e0b177c33747199c9e0cce199976327665d92199c33506661c642b94ea1942a0eac50b4ddf805e007401894930abd3766ab48567074a3c126dec14b0796610a68ac5991a29365e0a596889afb1af4360939a997f5decba68ae6874300940a58145117e0e820fbc6c70b3a07da3f7c3a70fde41f25d5d33907b6144a5abc59719892c268cb92f0960f1b5c2dd91c095cf168c573456f89c215ba002d3f52abe0804b4d949d03ca0012573c4e31c4d2b6e4f9859514352b262cd8b068a7f165c29f4645b082467c3224ab1a6a2124a54fd86909f12676087849692ff02dcbab497d85e200a40708187298d0e761ce93ac90c70e74c2044c7a02e131a1a0c34110c50ef62d48e53077a116414e84948d1f3c4475041c5824a07142d686e70d1e45ac9a88691132e3c24463468f824a0714373948f08b2029446345579e5623820e2c6e7024a071426791570ca60cfc4ce8f2b0aad071634781250b5a2d5c2f9964d0d0a1a74aaf92c705824abc8e29021038924e622c83b71b791a3e373812524fe21a441d85ad0bfa0dcc19f8eab0d1e086c3c990af2c9a43144b68ddf13b9231e19f8e1a8f2716b405c95868e5b16b405c95848d1f5b7c18581491af9155e2fe8373218a155c49946078d7a22fc0c7969a8a7f163c65f43798b4e5be4463406b80d6373218cc5ad13ce0534a9c42f38cee5b6a170c17f244109b69018db90e59049613686e7024a0b8479585f30d0a133c34e97870c0e5932170c6550c8e1b9c09285fd28ea23845738b451562133ca55852f24322f74a04874e84db1b9c09282e106f214fc9a786850be66104b268f092862112c13e860722ae049493f8869107609b438087030aa252fc4f285a905e6515418c4607899e1a74a8c84c884db09b458486cd24fe219c8a992bd10e220d42a8913d15924e84569426da4fe219c8a988691046181c1368adb18ca1a3cbd0460798422b2c603817f0ae114fe30386cd0dd6219c8a982e10a7e4c8c3b083632f41181e36686eb10e61f4c4339153024a0b84303853f2b960ff436684610dd6219c8a992bd272a21cc3e98871106a21a43bc92c506ce0d849e1893918220e149b491908a7f14fc3c98a9e8c0f1b3437588730fa6219c8a9812505c2455c4bf92bd0cfa3c2430395cb0d9a1bac4339153257a25f49c083730d9a1bac43987d317560df431382d529dd2eae38591f492ff14fc4bf8a9f98d22bdc1a48cd092ff219c8a98793a4a61e4c7b18b63295231923c9c36b18ca1a3e2db9173006d14fe565972d22e628da264d4452dbd0de655b86cd0dd621cc3e982e106f2572c17084c906f21b343758871106a049454f8793175a4c2c225946117550de636686eb10d2587cb02837889933cac17086cd0dd621a4433883b22a6132429f92ed06ae2b141ac83631ec62b0229fc2e10a7e1b34375886910762c242644627a1e2189483a460784a651ac109866e8a7f1b343758869107621c441a84c9153e1a3a264c6cd06f24dc49534379979e16dcb9142e18dce04942d2845b1da6610417084cf09a646e41d183c709920de47d344c9824a46e42d2845b0746134c36686eb10ce454c78380db0a7e3e6409284d3265613246b78ac50c0d1326092845b0b4a17f4264453f824a116c2d285fd25da53a4264860685c3049422d98410d9a1bac438883510ce454c434880f1076455c313870326462b8c7cc897f0a7e56241aa8dd905c23182313c6cd0dd6219c8a981250c4e3e6431391570d9a1bac438883510d220ec89d812512fe166c6ec826f04da13642718d9718c125fe57892c5124d189e09285ef07ee455c36686eb10e220d4433915310d220ec89c8f9512fe189c9c0c96d2729189e2f08373024a116c31383e50cfa43c433692c50b3637627cacacb183e166c9788dd91f294dc69db925b15894a9e33b92a724b632b4a4f8af6a54f45445514a9f8d9a1bac43987d30cee4a7c8a88a9e834f59dcaaf87c30cfa069a929d2c515e65e84565513da72a1c2c8fc4fa7a27a55fc35e98729f3356946dc950292ff2cc49ca468f956a2e945d685511f3113266ef969f12fd02d62f985a51e02116c2f79381275a080413f80351f4e1a3c26480b4a2c705f4b4d51518b36407a89ec20104de406e13f871e9e0302ec1e394bc9d135584bac94b292fb166c4be44d388b6138c1e192692d3607942694dd988b61af42ef86bf214650441848ba98746564259dc59b2c412b3e2c7859b158125f62c78ad28f272ea45d683118a8e4f1a170c4e304df557c9fa867d2e3909b693f88690f7a0dd4b9c9846824b04941368655299509b6037821b024a1b34abe927f10d2219c3de915304da458c3588f7b04e655dc1a393551d1109b693f88690f7a17f4092957d25d219f4380826d30b609cc9ca966284db1c0493f886f0f2601bc09283112afa4ba4abf84ad050a086c2e0939516ba25f44c08c1b197208f4340826d05c209ba53ccd8927390c460928a790caa0c4459d8aa729a654bc5ae4a7980de086c0928abd14f23a2456794e12c2129e66ec81258cea049432a945b26465cec4938ae2824b29e4780806f04521b9c10d867524ea1b3493f8d6510d2) (q (ReplayFast.packedGroup 6 0x46ba1ebc40908063f848bb8fdc848f17f415e8fe7010e0c3430f80150712091c7ee878f10a20f5c6d3865b081245dc7f043d784c6104432f42fd87fe3e22148c75b0fbe149c2548d6b1dd508e627e8ff0811f3cac04741998832517c6dd413985b20a4206ccff7082236aa047c0d9011e5c0418080e991d6234cbc5408f81b203840718371005205a400d808f0056094c00880d703da03a419f80d90056094c00d808f0272066428493e283330cfc06c802b04a6006c0478139109e51fc07280d709ae29ac4a288b1134e26ac4ab86dd11ad04e606b80e103da038c1b8802902d2004400d815101d34d0444c40d9867e1c5407493870abe036419f80e92d6e04e41eb885f1ff6036442f91f323f60dcc53f894d1c1241c413190fc832f3fe480084051b6103a606c830105f604e419f80e90de2065c02f92672692213c1ed41979a96217c2af884f004a07c40cb8503047103a606c830110be0cfc09c80e92dce0bf44278999302a05a40cc819703e2171435a837324ba2bf42a096b11e724b4c01b865721fd0bf6aff83d7276617bc0b481f114fe22e488140e981b20c0442f833f01d2213c4cc851329e2139c1fb81f10332065c20c8109265a0dcc9629106832f47ec1b98ff281d30364180885f14fe03a420c98371e1503a60f891fb06e63fc206cc33f0e2a03a49c380e901b20bf4a62808901223bccbbe80dd01b6043c085802506e2065c20a42fd81d20cfc38a8589138e0bf4401833f03e203a406c8139109e140ec1b969902d60dcc701803712da595c6f142fd867e162437880e90e2a0bf40a781470a05200e19f858901d2036438a95a1138e08e22c4c1f101d20cfc38a81391ae257c44cc858910062bf6c0a95b48b1303a46b895f115fa266406c833f0e2a04e42c48803ac924ce22c4d25d306e6054998858902d2066412981f106e6150401b96b110063ce26b8c0e9067e35c428693e29ae32bf4c1b8dbb01b12bf606c8a6b88325b9c35a454186e635c42a08b3081d3036419f813901d25adc9c083d70abe3fea2c4d6552e7d03a6074833f0abe2782074c0d9027253148b08e5107ee03a2162d4c51b7503a62af8dba81b30cfc38a80e90e120b1406c830923f60dcc92690370b12169c4a685c519d6200a2c4c37323f607c453f855f1fe106fe6b88efc81b30b1419f871501d21c2409c9489298a1624b5b95fd0b4e06fc53f855f0b8a33ac15080d915f91626a6282c5027245847db42c5867e1c5438485ab058a143428391fb06e63eb2162c33f0e2a1c242d582c523f60dcc99142c582720cfc38a87090b4633ac2e285ab03e253146d940e982720cfc38a80e9058a57f438442c5858a03a409c8589276605a42af837323f65b9cbbe81f114fe22e48778f5d14d6149c9cd894c8b1304e4162837323f603a4bbe833f0e2a59244a68fad0de25fbc4cd92c72ee617344018ceb2f9e16226b8cd7102ea05c46c24fad93323fca162c0e902720cfc16296b72be90b160748139067e458442793311312094c1628b73154a2ce45ad8b6b0d8e0d8c3b942c5aefa266caf287fa81d30b1407482c51f5a47ec1b9855f264700947f9c1f10b8a3fca7d6c33f058a1bc409c8fad01d303a42af4fada98a07c42af884f0a02262489a97ef0ff64c8a162c2c501d24e0409c8fb695fb2db45098b3916de2dfc0ac85371ecd0b16162833f13c31c5418486bb0de90b1609c833f298a0b14a058fad04a629fc57e89e116e619dc99149e183e227849c5540ba7de171467581f11b654c8e5b98aa516722d6c363815e8393072499181c6a79b16ac4c74d8f9c2605c40ba8d8e9f6f29fc2af8fb68543603c76182a0a7035314044809127020c2406d810b0b4e5c0a9d9c01d2c2941cea6d845e9c1727cc2cf8a169007200c87f490fa0e6382c13190fe882b105448792c4a1d3144c28b86b90e0e1bd281bc0892e9602427fdd69d08313ede1b991fb21fa43a481b94691c1136ce7fd8fb71b6651a4809539da5be222209cc33f26be4e74378855f2b3604e48d7539d867e1c549af86f5117a1adc116823106024f8c4e8939d2ede120ca0553b18b7628629cec231079e2664a219296a737289c51c967f14ad4d6e06e935a9e170dcc88392c5006e25b44998b3107ca04ec2a68f0aa7030224b568090929b253450948b991725c5279cca131432287ca2089f29dbf3b7c6d7816f1e71253659c8b5b169625345b752fb8e0e002c0e381d925f535f635c8d7ca6e3416c2549062a46b021c9745229a46a48a41524fa796063a0c5f14f11b06e0fe4a2397469d070b6414b40b383e202cc7884e7d84624dca183c2f10dc20c1c8f781471f4e4dca487ce7d121e0ffc7418f84a65b39f42e58401121d39e62db8e78a57b4af49e3532383b24a3295ed1d529094a9e2d2845b1c95494e33386692a2144ce1d19132a2531b54b5e490b921644a2923c5ed2abd460e8c196e70c251c6e103871a87ab1b841ea84ff0782491a90ccb6906b22aca8facbd517f62fccac68bc49e232da489d8f112d462e549968b58a38328845599029172925464a888e0a32f1eac34c42d78d8e0b5a766c3610b6e0b840bf8ecca27b09fc01a513b8b362aca89cc597171941f6371964d22ca35b24bed51f291e0e8c225882486671b844be430785e20c1c8f7833304524dca810c58f2d99405e4eb91d52051) (ReplayFast.packedGroup 6 0x1c5434d43e99e56482467882e9010e0fa21cec33d0be61b8c8f79431073a3ebc02d968487d31b8c6538b6f0bd65cc48d7863d17b6086c11b963487ab1b7c18fc715011e1bda174cb6f19e233b432a8191994e0644163c36118dd0646653927f10ce454c43491f118de16c41a88ceb130a0b5c66e41638816000a08ac31f203d02ce08a839f0166117c9af91af01e2037c25d92972a2e1a72059c11502c61a7433286150d0a1c6c059811502c61a7433286150c26017c1cf86850d421c5438380a5300e06441ec85611a725bbc06d8e26832304540b186a10d3a19f425d86650e2a184c34280b303221854c0390ad07925274a9e856525fa0b1a0c8c11502c61a7433286a10e2a0642059c11502c61a7433286a10e2a02cc0c8c8b527da1cda059c11502c61a7433286150c260644a9886a10e2a02cc1e48d40858f1ad41638ff081671854309805f0d3a1a143508715045a0de40f8856101663f5c80782611f890b1e1638ca7262632ba163c36113822d2a0c8c11502c61a741cf86a10e2a1994a9880a5058e5be40c8833f0f490b1e4d486148007000c03f4257884236d20b1d1af288a058c2bd8e912fb9058e2f686150bda08c408a83e90d260e7ca4b94672a6a44847488579058e184c02f80a505d24714963810d02c6339c9ef82572f320c041988fdb166a25b401b8fe71b9a50e4abc894e84af048c182832b02d5058e05289a8822b4d7c8d784af29ca21b4052811504ae0f54371893d1dc6058c09198450e0e0c0457d833082c74d7c8d7805f06f21b8437186b90bda0bdc26a93ed086e10e40b193f30f564c14bc3946d24de16140f98737215202cc80782611ad5058e0b1959e87ab4d7c8d7805f014a0e442f683d484af029425785ed235e4d7ca72839100be095c1eacd3919cd095e08a84d50bda4fb49af91af095e539443685fd0d72095c116842b1b061ae426a843708720ff402f84af29ca0294771837924ba0f542c2870713a2258c98086e50dce198c34a97828cc727043318933006e2cc496285371de9198e7fa8da90cc639ea4b1d7990dca0c0490a43d583224fcc4e887150dc9095e941820704ae3b8ca3d964d0e0e56549374115a6be46bc25794e510da17b4052896326b6138c2d190ad022a081c67293a907aa159208ac4af26be53942f689630b460454ab797dc9a8342b42d184e30aca35c208ac1150bda4d7c8d784af29ca258c271886d215a350437085a3042e15946724115a6be0e4425785ed235e53944b184e310da42b46a083f31b06135c08a810f0b462224a0c86e51b4e35c428586f11a95369e85694191b4e142c37888f71aa64ec26d3d0ad0b46138c6b8c22d19c935ae1358dd69a973d546a988f714193506361820b02623b8a436d79126be2504ab7886c97b342ac5ec826b04c641425eccde704c23742436c0ed235e17b43378231288518d65b4836116b10c76168982f0c6a0c744364b8180d20274251925695fb0abc12c8e22954b099c85349c790be4e024d5c3572c1505162718dbd0d1e00d41bc842d028a1e5a4abc5ab13325b6497a84e72ce91fde43a8bd922b1191604f80a5092513262648863134e1b8c2f987f70c8a4f5c8f246458c8a17cc3718eac8c8b1b8c2f987f70d0a138c32285f312ad269ec2084590be61a14aaf87f720fa255e2e3897f292513262f9964d0d0a16ac3738f2b301e4d94a3184c90d391f163e286e3118509de13b800b099e1e4c19690ae91e32e042214899899a465a005c8f1215e015c02d82090506226406e80ed001525360b98db491e323c413b80a304124d7c4f6975d2e1e45d2478c209288a494c34e400b83ea002a46bc41926f636ea13bc8d704ee16b41e990af10ea477c02f805b297a229246bc8d728861a24160869c91af2264383827707a642bc9ce8e5e91330824141944511e1036606c8403083a36b213bc8d711321c54104827705061a2434f48d791321c54104828301e245ac26b489981ba510a42bc53b2b6521462cb8c4a90071ac4401484b8d8e166416b88a30e0a212644586b10f86200ea8d8f7a8f1f0f141e946dd8d923aa232fcd411c8634f232ec21b2e35196e29885bb0b2e16268f492f08a831b24af7450387924aea27ed19f306e5b9c24744158be65e0a1ebc86910ce208c8a98e8881f303e49dd412987ae2ddc7f38129010e3caa094c3d716ee04a45ba43d79426105429783d7154a166c5b785bb0dae5af47838b5a87af0f5c5b68a1316de16ec7f2949d0b8a024465f814d11ed10567f1853d16dd0f5e27782478e2a5a32094c08711c246bc8f9812926be3ef499086231fbd04a68d7935f0bfa3f9c7f497dd27ee0f5c7ef84ab0c3e04a404382471b4e10542088fcf05661a0c27e865a87af4d7c9fb8391235e5f74104805f0bda3f9c00885031ad20f5a281d3f7096e4d7c1c897dd1fd217b42fe8fe70a061504c0796608a834d7c21584150d39140e8a1961d0b923ef41fe842f1fc20af43108da709421a0c131865d09fb212442b4415a35e0fa6a2297dc87af12dc8cf98072ace1b8c63694e482533f9c094980f1f7a098c1308da725ee3f3a094c4ab1fce0f5c6d381291f7a4bdc7e7934510ae3c9c1fe84091fc2043c77f43d78c3e104432e884b0fe2187c255980f1f7a0af434142479fce187c25585fd010e0f5c32d884b0fbe0fa41238fbd0252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a4c08882ad20ba17c407c869c8be30ab482e80db01ba037c0d3905f1f7a26e474980970216373c0318111209e0f442f88289208e19a483385c126d117c606d80dd01be069c82f8fbd13723a4c0858dcf093e0f4407a8d8910b90ab60d3905f1f7a036c06e80df13723a4c24f838d055911362d9844c855b069c82f846707a203d440340f98222413c0858dcf012e01a40d3905f093e0f4407a80db08de19a482c9047055a03e4920879d0e9253740e88f451f2204ac0b340f985120ab40348279284207e480c8ee30a7e03e40e881d51f2204ac7a2453f8e66132a274c56929c9132e9659288883f107c83243d1834e417c83284231b9e042c7de43bf8e16415a145c28b1b9d0d7e20e906485cb54c47c8428ba0b60a062089064834f044c7de41559fb259e20a4c3510cea0eac42540d3ad6e249205bc8e7029205540698149016e1c0c29f8ce52d5e0d7c36c902105b24294457952481a7069c0a4830d11ce07147dd80d2834f0524473815582aa116c381836b160a19f44c286710b6209cc8ee818da532611a0aac14911ce02dcb33887d06de548c7cc4149834e06340a4815511ce16349f1828b10a207141e841a7829202dc27481a706c21634adf82d927c621449d2928f30a1069e0a48cee831b05242cb8c48829326b4904815511ce02dc1428149010e33ec2c6818d22722a6c325907d173d052647381550b1a05240c6ced307a60efc3c784cf12461cb42f88e3908aa063cb8396f882931c642c68ed3016e1c0c0a48cc105ca2a6c16c8361287e1c9a0a4c15511ce33c422d80b7050a55142c682210e122d5c0a490dd04ee069c33886910f2505260c68cf108b6052422a81b51dae0a042658d7696af239c05b828502aa3da413b85610e6e410a38cc703227221f49798718935b48244d64ae1a89e20f641e925a935b40844d680d324fe21cc3e9853f016e513c67249ad810e482406948e7af1a54ec7dd9091016e0b644739501010e49fc43987d3253633b2473cfbb21225e34a9d80b705b20a140aa87032d861f34435927f274a195499393d5132655ca44ad4a524b521f62cb8b4e89d3165c606437d817a52f4678845b2abe50c433886bd0d7e1adc13e969b135a3bdc15442e58b2e32220d3c87d041221ea05bcfbb034e0b94676978d09d20d8467f909102aa1c0c93f957f25d221cc2d8867d0fa650c41be837905aa02dc11782a885cb2b842cb8fbb112a312c06989cb16ae05540d380bd0e065e248e7970d19f60b9417688e70452349244acfbb15c222540694ae19f76069c57081c509d2349c44ac155034e0b9405e97890b1a3eec75592250e123494019822926c22254bdb927b15624d44229951f0b8e158483b83dc85cb052411782e49a4f1c0c29f92f319c934960aa81a7006a56743488f0891cf239c44a827305aa478c1a34ae182aa48942cb8a9b198213a43818a831bee53b2274c15515c248942748a9b8b2e3492274c15515c2424405e80d300221634274870905e25e2489c864b19421b8c54d822f04524efa54dc6e305e202f417297b71c9113a6570885102aa424491280d316ae004467d835f2272192c32b8a9b136613a44634cfb8b2e32325f2c71f2e5600d2570c1550b1a021c570853f2f1a489405e845b1982124c32984cf13652b860aa8ae117ca48949ea4be595c21954a9d4ae1810e055491281c529c20f420d3cfbb19f658245f28ae12f261c0c1b08d270b62069c9e78d33810e4e520d3d3f50d7a069a693cfbb19f61b34b048be515c25e4c1b0871111161ef468a9677279d3456043957e99f7165c5f94cf1831e13acb4d4cef8b2e3072676c5972bbd33ae0ef928c83d307a4bc84ce58b2e5532570c597177505566728ae130f604947dd8154960b1b64381836b0e1e222c3de98472cba49ca570cce529d22c14b03932b0bda069c5704ce5ac0e2c142c693e302aa021c93f886722a62b849a5932b2a8236e491a4cdd8dc257a266cc6df0de926b62d6948f135a160a1a1c3590fa61dfc1a14ca78b5605344c74ca1973e3282637c925252e4d7a616c21b1e652a6e68a85971536349a228c4510e1d2f6e27192a6973f33641638d32953716b45cf814d06324f9c67d88e1153656c4913807b1c192dbe70c83d295ff1b641b592b695f74b8469d49c18b6e216cbac955c91f723ecbd049bf8b66163ca19499384ee59322b7c53d0add258eb8681c51bc5253e1b18b38927b16ecad692f090db15fcc0047a589fe0f7237bc59b0bb9198e04d935c84af095c3318411081236ba331cfff084636b21f4c2770c290c4e36c83132e164772174c54925790b1e8158eda83230b1c37b867d05d20fa43318373058e064418346f796de0fa4677866306ba0dcc1638ced0c960644974830719e1198e6378b6f07d233bc1638ced0c960644653836121890b1e0c88ca716de0fa467782c71cfa5b54616823d06c60dcc82b42c7994e2dbc1f48cef17b60d5c16c82c7185a360463742c78cc6329c5b783e919de59ac3e6920910d61bda0c8cca707d226fc5b7808f067a33c404386eb10e61f4c0c891af04622f6c16c899307a62bfa0c8c3e9137e329c047833d19e2021c375886722a633bc0c882c728a10646047833d19e2021c676867d03211c6e19e808e8def4e9467846e586d61b6a1f4c68507d1198e1638ca68af31b7c904831e8843) (ReplayFast.packedGroup 6 0x1e9c831415d8fbe1d6c1f3801302b90626830811f8ba6417a01cd05f0012174c83040099f7a417c12383fd001e002c06e811f20b2017421d842d1b9e416c01c917d02a2461483181191e8a149c0048eea80734194008905f1b9e03fc005819d03723a4c01c928b0e621cf405892a308c241741c88d8d29ad047e08f92951b9d047e00580dd00c603fcbd7872f0eb61db41e8917d03de418c0e581db03b2077424f8f451f22415c8ec811f2462493c1b485b303110f46005819d03721072123c00f048e0f4220ed36b1d250f461e8800f0acd0f46830800f14fd0ec6230933285030a0414440158ba6418a007c00f20c2005482f80dd0ba63ef496c906280cf220c022846f153d003e00a905f09de0374285850120b2019c230800f00eb46a46e7400f801e002c07f803f2f5e1cc439c87d9101613e41d783b520b60e1c1c5905d20ca0294c03924b0c06419c80c938f0c663d62007c0dd07fe105c82d800f1b9d019e2859059002a417c277800b00ce0ff41e8905b071210741d88dcf007e01d4bd7441d8a16107482c43d18ab60ff4285905909de002c21a8dcf20ca03fc01f97af0e621ce43ec880b07a21076237841c87a3002c53e83b52496191c833868514f507a6bd78463071601d2033c50900cd01d6a99873080cf4f8c2b2401583d200549f78066802b0054280850900ce132c934401583d2005400580dd095e135c1e890610862156c9af906520b61a1c7208d8300ea002c65f8f450a4e418c9c99057066200da343c45d00cf002c2e2806687a3005406e84af09ae07a429793ef22fe14bc22283b1a52a3ef20f4c01501ba142c8fb906120b60f441fe9065076245d425781e90a7e03b434390ad0e333dc47de468783be3ef229fc01120b6037407987ab0556419c6e984ab2c0507a6290851d03d23d121d8c3d10872373c00a80dd23ee416c28590610a1a141482e83b120c61714265d4812f210ec6005851d076210767de8d4f1d25104640e855887a3005406e805d2d324d6c26b8f2f096a1a1a0f4c1e920c50ec62078288868b47647c8428d881e1484144d2cd251504b6a2c8f44802b00547de4075951a499454740158b521184277800b002a0ff41e190592f3e5ec47a28075087a10c46e7906520b600fc27c87d70fba1f7c14887391b32418c96e90671c22413a03ac00b281245ec033d6b120c500562d4800b002a142c23e906120ba0214282858320c6366c7c8856b14da14e4544401595ba373c005905926a241946a9806680173ef41a28dcf001603743a68ddc80173ef40f8801520be0d146e790650016107420890592076416a005c00b033a3ef400a905f025a3a4c1a28dcf007203dc03a8289241a11842d680b10e7e1ccc2659351209d0a268339065068a005482f8fbd0c7e374c5ba8d532456415c38580af810a418a03ac12d1d260d146e7803901ee005482f8fbd0d2a12d48278889099611849b3400b825a3a4c1a28dcf0072005482f8fbd01ba0ff4218843720ca004426784cd015e1a5403a904f1aa6415c15887a9050a0a24146904700164062057d05920b641941fe819d025a3a4c1a28dcf007203dc7de90671ba612ac6cc87e10fce1fa439e882d0e7202bc2659289050a413c6ac937704ee415c15b8682868b005482f93971f7a0d1494a8ee8868b41847de817130223d12096cfbd025a06e477483451b9e05bc7a2801524c2417a1a2cfbd025a06c40dc8ee9037a005482f94d1087a41840b898091e8904b67de80dd03de02246e78fbd03b63d140b7930f1dd100567de81f1002a3ef406e81b91dd204b46e7816f0e9a3d12096c0890029010e4e6869c802b005482c812d068a03bc29f8dcf1bba3d7c7498fbd068a07647c881df20c6416c29f84c3219204b47a2852707a241740ee90570086038425080fb0e320ec2393c1bb1d211c6682b8f910cd248f4823453f802a416406e81fa87a3119c6ae43b18e16419a1a2c043251a3ef2096cfbd2732010e06e801520b207ec6e7804300a3108c83240438086067474980dd002a41640fd8dcf0072413c02890191bca4c24954904c80a3010c0ce8e9301ba005482c81fb1b9e413c02f812d20ba02941c884cb0e621cf40678051208d04b6021819d1d26037400a905903f6373c01c84670936006a028c20929ed010e0f88fbc803703ec6c480b0802b037400a83fd082e02446e740159d2611bc1d184c31f7a0054021922b0035010e7de84a108de03ec021828514f1010e7de84a108de03ec021819d1b124cea021d5e51f79006e82b80a1014602947c8904709220d144ae4015802a373c8278e930a7e11bc39f87f51012217496a828920ce411c334882720b90056749846f008a0f4400d801d00a2013c80c8ee920ca180c085812d209e409c6a880430e7e005479e412d88de011409683b120b61f6c21a83b509e641821d8cfbd0e7e4cec0ce819f0e963e42096c46f008a3ef41f18389025a0ec46e987d71c221f7c83188830a4e17c6a868f448943128424f90671c22418a1e8c0dd23110ab62378744834f0224749410b81ba024207cd53d1f790376a4e81a720be037c06d80dd20c6127c7de810b137204446e78e93209e03e41e881a720be03d496184ca81f303e482d80db01ba037c0d3905f20c63ef44dc8e930ba641842378f5f20b103e606d80dd01be069c8318fbd1372)) (q (ReplayFast.packedGroup 6 0x3fc028405381ba014c0ce81f31f79014e029857b0012266406e80151d2612048308ee901624974ae7905900de13cc9f18b128163005401c8e9280a7005474997df007306c47de40159f7a418405280091dd2002c00a8dcf01ee014c82d840f251602c47c8819f1c7e00e400981af20b102c6225801501620236120906280a7112c00a80b120c6373c172839700123ba40cf81830279005600a805300cf10cc0854053802a12dc83080091dd2417c009819d033e3e440ec918f1e8a014caad906280a703ec24f851f048d010606e8f86802b0024020905900a60052020d05b20c203440468f450a42002477484f30802019c020408d81ba076c046801d02cd034682d906100123ba400583fd002a130c029905920ca13cc0208f45010a418c28e92810fc21f9490f881f1aea15647c880872831010682d838900123ba427980410016351408d852102c60684a7c80d111c5068627980410fc21f6490f83af2652166423881a10bb1058e94291a72501005683080091dd2417c009819f1f22090400a40b19b9e03dc028405ba0c2002477480dd090245fc4cc805b085610cc82c906526be373c27980fd209e500c80c8d590c062e2202dc481096e135a028d06120ba047c2d8906100123ba46e7803b00160374257805109ae0ff403f872f0fbe1d6c3f892851e8a016c8fb905b26e2419428e853f07da072c0f38dd30fc6415c33482b680b712bc83090592502416c7de80a501ba4c04155868920ce12b4341861d300d01460048ee90076002c06e8461090211f47499059083606e40ce819f1f7a07cc7c8401b872237ac8bf4013a0be03ec0048ee90082002c02890610036416420984f326760ab439f801307dd006e028906120be0024774804100b64174233849b083e006a02dc05120c2417c00a8fbd0162060c1c780dd00b604f605280091dd20104005928b037211848bf886d0ad200e47c840b180a2418482f80fb00123ba402080a70016416c203849d00361184233905d014a0e447de80b1128221b42be98251f2214442b4813d1b9e00e40b1413d87224cf405993e48163417c00a9060812712741b8405180a2417c07d80091dd20104053813d20b610d48cf905d08ce02c439d87d5012610d48cf905d20be002c82c84911ee615a42e290630b6629da09ed05f00123ba4020849d027a41641b8c46f07fe006a09ec0510127037421d809280a3417c0048ee90082002c6e7936b20b2014494581b90e5e1184233905d014a0da482d813d20c654c4c128f910ad200e47de413d80160a447de8f452a1a04ac09e4369885a467a028d05f00a2373a1a2c0dd090a3ca405283911c36519213ac47d11123ef2123c09700123ba400580dd0236075492182ab0e31060e1fe919e80730024774819f023a1cbc398876d0e7a00e40c2408b80123ba47c8819f1b9e03dc01d8063023a026400580dd20b24dac71f905f20c2465482d94a70712219494590650e5e1cc43ef876d0e2e1cf404581f90072419c0c186650d2209d44e88283208d00e60048ee9033e03740e881cf20c6415c25c89e9139a00e209ec46f20b203ec0048ee91f22067c08e80410016037426281fb027a373a0f7c0dd26665cfcbe140538722014c21c8e7e835f15a48ba4141a5025a5499440cf8d42460430a40cb886a024203acdcf2f5e1cc490f814080b73e1c6e74039a08e033c827400f839a002c3ad876d106e48c4a1b82ab06d20c341b890568013002c06e824707fa002401c905900b601d40ce800f08c2120474980450372373c736843310aa418482d8f450a42032c058873f0e76491414891d905ca418a065c2470012002c1fe8075033a003c230805b09023a4c01c9059008a06e46e7843320b639b483080dd10aa3d1429080cb29f23ef43f281af234a0d120dcd28b01ee4d9a007c00900ea00e482c800f00163ef40dd81b9252a485483093511aa65a2a0dcd3511cda4d7c6a981ee80eb016c00480dd00ea12046a6407581ba06e403a42899996192c66441b99d2606e4123800b00724164004800f099e4d7c0f7cea1143906e612383fd00164a2c39790650fbe01cc004805b007241646a98d630d2a419c20a8d99300e416a02dc03920b2091c1fe800f01ba41740f7812310aa373c83281b902a2015402d82891d2506e601c905901ba07bc42a8dcf007e417412383fd001606740dc8e93251603dc235936683df3d1482e803920b2091c1fe906503de41841e88055009e016c7498dcf051340646b186032aa107be01c90590012091c1fe800b1cda10c46e7905b0946107414497e525ce3a4c3f28d531ac646940f79250883b0024123843120b6149c83180f9896603e21e8cf450012091c00783d10a3e1484831905b096610cc20e852f1ca21cdc8c983fa883b373c297905d00724164004800f001606748248e93091606d439b85c52d021bea1e8cf4520ba002412383fd00160f44219905b2fca1f948d291d91f2210740d78fbc883b002c12383fd001210cc82d97e50fca46948ec8f91001e33d21e8cf4520ba00e482c824707fa003c0058dcf007e0f441f3872f0eb6476467a8f9087cf373c00580832516354c6b192511d250f4601c9059001606748248e93037306e47de40398012091c0078437007107be0da83448073418490a87368013002401c82472e423ef201ccfbd0072) (q (ReplayFast.packedGroup 6 0x6740448e93272e004a000c0010006417482d838d0946011c7a8875c808f000c82e905b1e8a000402697e507fa0e34251801b00123ba408d8069013a002c06e987123b261941868f9120ae4bf480c8047089e1fd438e81fd24ee411a026c00320ba0e3425188c480373d1482d800320ba0024774800b1b9e00ec00d828b00ae5f9200dcdcf00023d1482d8fbd0a4e418c0ef801b2f22432200dc0091dd200ec001905d20b6128c00580f920be03fc961807e801f5ebc07f801a800300247748f450236000c82e905b09463ef400584610002417c007905908d63a4c02694a700a202ba02bc7e50fd2469439c87292ed101360048ee90236000c82e84a31f7a002c02690c71286466c0ce8f9120c207342008521265205743a9400f9e8a000482f846120b603740078e9300ae373c21c973f20c607547de80571b9e461c830852100123ba4001905d00165da43b287e92fca10348324057800641740058057051a418202bc00320ba002c21b81ef0501003e7a2800120be1184001905d20b6128c7de80091dd2002c92e81b1037a3e440e6800f209e45dc6e7803b01fa015c8308437111212d49f1863f20ca0f4c4704057881e148403f815d0e5d003e9be925c800311840048ee90236000c82e905b071a01a47de809d0016037423384631d26416402c810528ca250c0ce8f91039a003c07f81011b9e413c8c3829b053e418482390190a4200040fe9334801f07340048ee90236416c7de800320ba003c3ae92450ede2e040c282ab0ad6418c0ef89b90982419c15982b9209e0a6c823400f839a130c0048ee90236000c82e905b094601a47de809d00165da4775852120c641840ef91871b9e432401d807f001e1cba029ce250e11010e08e8f9080731fcc9c88f7280371ce44058d90802b521c2e240039f7a0024774800320b2012400a800b01ba014c7498039095e1204906888920b60ff421e80691b9e419400d80ed0556015c833956b1ba636642558475275603240214057814a1eaa021cdcf001649543f492570e7203f4041904f2806356200dc015007212bc0298e93090222241fe920d20b6000c82c80a500123ba400580dd050e38c4980906326e23e447a28527023a006c775403980064164052800b01ba417c02b8dcf00c603fcbd7872f0072416c25b804301e60a1c7b881dd20c63e4482b849f249e0afc15b866920cd010e06e800b014a417c02b803920b612dcc0380651e8a000c82c8dcf2f5e1ccc076905f1b9e03fc03180dd0086415c0e9979b094227648e3904680870b4c0214065aa1a076c0b5922720f500e6005800320b2015c6e797af0e72202c39980ff00c6014c74980651e8a543401c81db003a3e4404c807503a2418c25c953c80eb12740019059014a037492b82ab01e612ec83386630566411c17e904f08c2514a032c49d00b6002c001905900ae373cbd7872f0eb61ccc07f806301ba3bac8319531050e3e441558099039a495a02dc0091dd2046408d85f080af069c029c003002a002477480531f22067c009939700ae0ff48cf94a680af002400a80031dd2014c7c8819f00264e5c6e790590092029400581b910ca1184142808a80a7000c82c80091dd2002c01c8f4502360904831805300ae416c9b88eeb0a4e1d943f4934d0806419202bd4270029014e00a80391e8a090483181d500123ba408d8065012e000c82c80490016037482f801301f60674029849f20b612dc8cf8f7107fa10d4155921107cd014e1ff849d00a33bac293801b8eca1fa49a64003802a0024774800b068a3a4c1b4905b0036417c00980fb033e3ef47c891871b9e4324001872f00723d14148808c807304aca86401b802a12bc21b8274802b002400a8e9300a2013402d803920b21214217801a807301d40ce805100723e44029906300123ba408e80151d26418400593290ea61d6c94280571e8901d600a8e9300a20134029906320c203740608481023d016e00a8e9300a20134029906320c2002477480dd20b6147402d80c108c21204242905f20b2220cc3497e080b7014c831906120b6002477480391f22047400a8e93001606740a0834520b101460299063002a3a4c830844b1b9e014405880fd20be413c7de848100b6500c82d840f26fa14740048ee900164974037905909e610449404057a4023ef2029c0151d26014c02b80bd01ba3ef4726828680af00247749061002a3a4c029848520b213cc024848120be104c23080391f22047400580dd00ae02fc0ce93290eb21f741da85fd273e002400a8e9300a6121482c80dd1dd200e47c8811d08c2120482f8057017e067400590612652012420984f30eb21f741d78387014a53ea02bc0091dd24184005804d00e9014e25c80091dd200e47c8811d002a3a4c830800b01ba014c82c8057018a030c081819d0042373c9948e3f08be1d4c0648569267d015e0048ee900a6416402480391f22047404c80151d26418400580dd050a034402680571b9e4064031841b1f7a0a1c155827d208e07f413c879b0e661c74bd7807f0712417c02d905a81a3014c82c80091dd200e47c8811d002a3a4c830800b01ba03040ce93290ea63ef40de819d0afa12e47c880a5001203740e1828703be09f4823935720ae26c4713968680a700541a28e9280730054749805320c615fc01c87ba80a7014c0c440b19b9e) (ReplayFast.packedGroup 6 0x4a40ab8b4b03b22d6c1a88041037a07545b5867503a2086c0e68b6d16fe1674382884d1092228a0ecc715270d07560ab96b70251074609481572d6e01040de8b6b0cea055c0948faf16721b645ad894f039a4b6c5b892b706a22d2a020c12911fe56045ad8231164e0d5c0ab812903962db450980b700821c54a8a881516e2501410241cd8252055c36386c9037a2db40e5c71b2b6d04a60ab871b03e204a20e1c3611005055e5098b7716b6457c5a5403d807a055c57e41c1810e49fa0decc7319560d841a881bd19f234cc4d941bda4123cac6558361241230c438a835116e633dc8da8d810e560b54448963728a106e606191ae834f05bc7ba4067901e208c03341198232395a0d0c52f2a91053e2f98715292e053c34d419fa80a06220c6c93507a5062629489550c5906161dd94ba8307138c01294bd1cb206d4b4d40c7879e16a44d280c682c73d346f6816f1de105765378221144d053ebc395d282835344048977d133904fe37093c481970d6c0654083adaa020a09ec33d0dc20bc48669348823f1c543428d7b1aae1a6a08cc715078a559c267807e8217400c7fe84051b6904162ad80f7151e23042978105021638640a68a99004a4f343638a95146619dc4df835314a9042e07b855b021604645198677023d0466085855b01ee041454785bb0a5e443454c867514fa4c2c26791b908962a54270887e821703dc2ad8a09151e16ec460852f023204b454c86c7021504b60a3814f2d56548208cc55b01ee28240828a8f004a2a5408c86c7023f24d454c4119a05a2952082c55b01ee2a3c2dd852f07860f2453e8a990cea1b1c0828a0902172ca4532410581ee156c1e48a990d8e0f0c53e86750a0e2a3c297810502165bdcb7c90eb137e2a52085c55b01ee2a3c2dd955707922a6436383c314fa19d42cc850b0a0e38f40be8a5522622992082c0f70ab60f2454c86c7078629f433a85991182543c2858507151e16ec29785c5197e503452a96f714660d4ca19410388c2233207bc0f7010e24d40828125140a2a2c5208a5106aa5284528964d04e60634081410581ee021c07f40f7926a03dc545852f0dde219c8a98a611db62942081d31d14a103fe2ad80fb867e512a07cc3c30b52156caab814d25fe21d412789e32082251cbb6903281ef14bc37780f72616134c22580f9149a29749d08a8881f3219c8a98869104645045278edb14bd03de29786ef10ce454c07c84c901ee16ac434883b0cea555c16f814d0436554cb5a89dd0d7a138c1eb8a9281f3219c8a9886913f20b5c07bca7714b23b6c52440f3a1e63d847068eb921e20a3487e40ddaeea1852068d5d30d31033e36a95248197168433c87208193338c5f18b03195e02b416c8d3d1f4d0316bb995c281870704bee40c1978a0d845ea40b197be539a057cd5b07b902962d285972372116c1d1849309ea029c26c9163259d02361b0826c81171c7c1374083847a000203fc6a125ee184cb52839b11e101d68bb80ce80cf137448040658d9e1f1c31440639e061894bed87e680b7575caff4057adaa0002028c85f206d01362169096809350b46d1404786ae0b64021c3632a4901062a48b6c80733b44a71401b803600e471b8265208900e613582671b91006e85b8def04d240ba009d2050675003e841912b0c4a444a005d0850c464452004d0bb2189000e4998549006d000606e800b00123ba4001905d1f7a00040098dcf0076006c1fe803920b210ac1c7905f20ca03fc008807f0e62487c020846108ce3a4ca328105033a06f402c89431f22047409f84ef07be003c115906317ca010a007c03920b2000400d842b001e0622021cfbd0082118401c90590002006c215905f000641742338e93020a016400580131b9e0ff40048ee9007603fc03f8731243e06744a18f91023a04fc83280110936003c83080dd03be12f407991ad055614c409640418016004c6e7801b07fa0024774803b000200e482c842b20be03fc03f87391016000c5f3905c8073003c830801b07fa002477480131b9e00ec7de800320ba002c27981e920be00e4398928b01060f9c749937d1aa500e60048ee9001e4184279800b0026373c001905d0716006c01d83fd20ca0ecc80c8fbd01ba1f6490f83af08c211ac74995cf033a06c40219328801f006c1fe80131b9e0004001905d001610c4216905f001e416200dcfbd0072417c00d8041015d006e00d905900260d7c6e740418072417c0048ee90026373c01d8fbd00160104ba9928b01fa3a4c827937d07cd01060c8800320ba1294020801b20b20e2c39787d50899010601c905f000203741d840398006417400d90590026373c00597af0e5e1cc43ea80391ee616dc831401b80020e3c1f984bd20c640ec82f96432dce004c6e78fbd00064174005805b00365dec85a8d7d1f22162c2b59065084629b200dc001097a418c0098dcf2076417c07f906709321874001905d013a002c7a281d50082006c82782b30e1648fc82b830d21a101060098dcf01fe419c001905d013a411c15c866129b9006e8338001097a418c7de83bf01de4ddc14d922880270004020801b20c2004c82f800320ba0024774905900920e2c209846309e60ebc3eb87d52565006e00080dd0195004e03380019f7a000400492d12a19000682d8fbd01ba3d1400d80010a4e1484831906122fa)))) (q (q (ReplayFast.packedGroup 6 0x16ec052823d2daa422c1bd981730ad01fe03f825704e901fe529807f1492020436a82750372293c136c5a527c506e614f852f150d020603f8a49115219f40dc80b70b1e0a1c5278cf12abe116c04088be837319f403f8a4914a63c2413a921d04da0a2c9bd81b9029e030c2bb911b07ca2932145c8390fa609d433e807f14921c5434f82d522d627e41c28a4484db292433e81b9053e14bc2ea84c304ea19f4aea41b98b6216dc4c28a4e80ff294c13a859900fe19f4145814f037229441368a4c83731c540dc428b84ea1c5414f852f278a1a640dc8a4d1496130c52885bb051501fe2cc82750e2a0a7c29782a1098613140a793c5149a292c58483a30756294403f861a8543166414f852f127a293214fc0c304ea0a7c0f891ed006e0dcc7fa429f818609d414f87070b4e1be452785b7006e0dcc2e290fe853f4f8c13a4291820a1a3a061c0c304ea02941489137020a2944325931914a50a460528275029e19442bc8a52851709d42ea893d106219f4407921d1dba2922061c2750186294405286570c96053c52987150dbe4c64b269841292e10c4a8240c3a6be0e8c8d78a4b04ea1c5406180b70cfa29342988b0884eb293452a829f0522219c8a9828b13de49e433e835d27ee112c13a8a4f248e02ca145ca51053e0a444388835149a295436688a9148a5b3c2dd931323f219f44fb82a105160df45248599236d0a2e1488871106a0a2a150ca4d0b760a7c1488871106a2954b6791f913ee0a84434883b1446564c33b95f905560b5c05b8a53134e2922155d25b01490a8614f829110ce454c5268a352c62291214fca4d14aa021c01b892685374fdc1b980b2852349fc52a428d8cea20ec2ce83ab09f645e2145d3c7149d0a1e2cd89f68503192c16c82211129057641e966a829f029452b815d14e6053c0de83d3280227d451388b50d9a5baa0aec0a514ae053c0de91af0e2a48241188a39144e011c33e81b8829f295c458828114e6053c0ae8a71023e1a141ce415da45e029432585e1050229cc38a87090b1a0574a58867514ce5adc42791cf13f629a45368ecd148d053e052815d050229cc38a8a27029e0d5c33b8a710bc2192ca9494b082bb086c1408a730e2a17f436380a502ba1c247d780510b1a28e44f8811f148e0dcc53883511e66360433a860505aa099453382a9091a3802140c2810caa0292140ca47041b0d4497941cb88b600549fa413f8d9a46da063c567225902960e58a11027e28840528a1d038a021c06392f3141d072e09f8a21018e029450e86c7142a19d42cc82d710d2070450688ab1421068601996fe827f068409f80c7014a287436386e12d6e28645068a150cea16648698a0e8343072c50a85990341072e38a916b027d06860d08257143d06860528a1d142a19d406386c7041a21e40948813278a479c50c8a171d42068209fc1cb027e095e904811e827f072c09f8e0b142e27cc06380a5143a288409280870382407c434867510462854c208a0f08b60b8450d41cb827e382c50b80c7014a287450f81cb14421b3c32381f709da029450e8125038221cc3e98871106a031c80f867713e6284412b85dd23f25e941c285bf0f59072e09f8a17014a28640858a0d1126284209fc1cb025204fc12bc0a5143a194c93f88730fa62844bb08a0e827f0294510813f144228340e58a11025227cc2bc8a19143e0d8c2cd85bb0a7244a20e5c1cb04ae288419e8a11141a27cc0528a1d0d8e447450a867506c64dba12bc257014a28743738125010e49fc438883514325a8cac741cb814a28741408a21024a021c0e54281820a48520e5c257020a029450e812505e2072a12bc10513e6168456d94091429072e93f88690d9a031c0528a1d113a4a1cb0286751416285444d90d682af1c0c2dd85310bad031e5088351141d029605280c703962862063c0c7016e285c052871514321bd426d85310d6e5774309880f2825031e50c80c7014a44dc09485bb04ae1b7c0e58f532306055a12bc0a50396479a063c0a5226e04a429c8a18814b5a8c51093dd10d2029451086c5113a46bca00822d04662dbc4f98a0b113a27ac50a9545018d029651080a509da02dc50a82572802282a12bca210cf2522c1a98a0e814b288427693dd10e220d4434880f0ef202dc50b825707a627cc50885dd278e130c0528a1a84af286451089350da25a8c9af83a327c2285c05b84db2769082e2f6862e827f04fc2bc810b867a0c1a026d4bb009a0f5206cc1f101b2042a0e5c7150b76072ca5d95730dbe17ac02f82812f725e0480384ff02520f547a98dc50416095c6ca86988503072c38a828119ba0f52140d4bb0e2a10dca4b41cba412072a12bc5771215082e361820b05f235a48d180d709ad072e29787150502156c11f8f5302523c440e5831f03e21adc12b862f0986534c14342818dae16ec2978715016e57744078281280a5522143cb351d490a062978b3d16be0d8cb5e414f8d0a053a023c6d9008d09f609d82e884f30e4c3d242758da2215a137d1f3054109b632487ee848f16acb7b41db8b42076a120c5532e5d07f62c8937483e717dca0f41ef80564d82003c68d000d07a62fa864083cf1b8c7e541dd86a21ab20edc67908f5075611996aa81270ff4b0d4045808a024a0e8d1c30d66206a0e6c5490f120eacb6341578aee445a094cb5b1e0e) (q (ReplayFast.packedGroup 6 0x6860d08099013616ec36a89612a96262a0d0c61d300e03140d0870b0136426430f909a834303140d9861d300e06840da969306e5068604b809b1d3e189474781a124663a720d0c09701360ed4293977b1cb50316062819b0cd21c5434d84af03425dfa062c66b03361c549e4828300660314b7f41b3836619a40d9819b03c2108416095d283c306cc335819b0e2a026404b869f27924abc8e28e6883671c540f0809901365c447be419b8766066c04e80971cc24f8c0d98e8083370f5496d83b3012e0b9407880ef097612dc1bb82a507a2066ca158f6b0cd61b0c37086df07ae11d48a183e7070d0b961ea92db07660b9415281e1012e026c9368e9d2d6e026c04b81e10336396c751917f1d3e149c1da42a58766078418d92a505490c6e1d983d5077d0b961ea92db0766025c33482e50dc21b7c1b98475300e450c1e8838703360c6a1e8c3d50766026404b8e7507a239da172c6692d6e0b9218dc3e707ad0b961ea92db0766025c8bf845f20e600c418d819b2eda0f5c1da83e705ca53641d7882f0baa130caea43e7876a025c3858ec10a4e399a1ebc0971d6e3acc72e85270b6e273a18dc3d50766026404b8e751cee1c2c738831b1cdd0f5696d85c48777025c04e80f1098212f42f983bb08e90f463858e70877f025c04d8ea71d461c2c74e43bb9d76094474b43b593160d844b043b3a5b61c549c380b7017a0ebc406882f076626d44c8896513860d4436488530cea50044ed43b38e2a026404e85710b6e20a444783b312a6261c98184dd11fa24fa1d9c099013a15c441587c30b6e026c762895f2096229a0dbc715036d0ebe04c809b24c60ebc4c883b19d8a25921d7c821013202742b8439d9d8a256a0dbc1b70e110e1e74c8ec90c4a3afa1bdc9190db20d2a1afc953127659fc4794339a4123284c0181f1010e3f9a165c0290062435c43a4157a412328207cc157017203ec0e280f917ae2e9c2a88bc92e4a2ee207cc0fb0bfa1b9c4d98125038a03e44f381830b561b9c07d82cb0aca51c2165c1250dce03ec07c81c50bfa279c0c182cb0aa24cc4c0a8da5117e19b4339867d04e64c4c6598c7b11ba30e20c1c4e709c613941af897f006903e607d833901f2236c32a8653025103e607d915706720ea4329854701f202dcae28701038a56a40c1433981f203ec0e2815719b630dc19c8c791f162de219cc551038a30dc681964d2da231e20abc3390ca6055a19cc0fb22ad055e2a886ef10e220d4b9740f9816e03ec0e286e72cd203e46588c1d194a19d445b86d3098a35bc8e88cc310d21ff4481847281f307140ab8ca301f232ca0abd2e511b503ee0ab837b2dea03ecb28886722a6071419c8c1b263a317a19cc339183a4c7463040fb82ae071409286e7196603ec65e96cb11b50dee1bd812482af04940ab837b8dce03ea0abc1c502ae19541bd854316f63584434880f038a195405b86c5070e0d4442685ff2a922de21c3c1c50caa2d321bdc655016e1b1433a837b06723b9c434884d06a22d3a1bdcb850cea02dc1d58b5106a2151c4b943398da20ce429a93e082af1b3437580b702ae219c8a9941d038a0dec2a18f4686f70714abe927918f5055e0e283510d9a1bac433887122a620d40ab88db126649e4642415786a231e40ab8c7a83074f7443987d3181503e632993fc81730dec33b82850dce060c1c38087038221a441d839d0b5617f40a682f1065e5c6c6bc821b10ea229430780b90746252407c9086873b0e1c0e088691076021c1bd81830b5619dc14285fd0dce0534178832f2e3635e4a64438783060dec14286e706e30cfca2640ff829a03fc4ab4183824a0704434883b0cee1b340438285156e4a1c1bd83710bfa040c1c38aa315da587c0c18f64870f04940e0886722a60dc41c38aa107273d1c2e89540870f04940e088730fa621a441d808706f6513c7b2987926aa060e1d1818286f70a141bd835706a653d45e5437b8dce0a141c3812506f61a14b2689930717603c9b296de870f021c05b8677203d0dee0e2837b0d9a02dc33b85fd2e690dee33b85fd06ae0dec32392750442408a1bdc5fd198632e4a3a88da86e30674092867706b6021c8a841038206049404386750d9a166455b92868207040c5e883712ec22f021b8c7cd10d63b9c5fb41038cf21184b098ac30206086c36288790e0a21343be87d310d20dec056829706e20b541c3838b05b252345c4438b9c42522a1c3cac300de57641c3813703590e1eb0792ff004a2664b69843b0a5e35546b08b9086f72bd4557836f03822b521b8c6c5052e0dc46678c671caa07046f1437185b25d845aa435f806617ec13f8344863f0c7c32243458cde4d8c339431fa6a2265a183cb6926de2aca17ed00f129a3cfa17cc011013e028c05087711d62247a179c5e10c960bca174c9a52db10b9673285211d7d0b7ec078ec305450b4e25e919c80b30f7402c82a8857f022498f82a8857b189484042b98a7a3a9215bcc9106c23322159c99b0149018e15e8062855b08c418142ab8ab61c6a024c0491e590a867fc8dab02e63cd214fcdb7285e3d02145c53923910a1e29e91be8373279c65340c387560e8c1a983550186277c68f8bff194e2c72061c3510756330c1d1950706a20d5457b40818142028c04f81872f161d0203fc0c3053e09d403f86df0dc21bc45298a35149a) (ReplayFast.packedGroup 6 0x2214049428fa66e37cc04880df07e509b68f982de842f056c4d2420b8452092c13f94fc83d70aaca9541e583ca097c135908883cb414c85941b7822646320dac2631e8506ce5a28b9302b2470c2dd86b30a5906ae6ed8e1f0c4a38da0d2c9232ad1068e5478a65058e01fa0cdc6c9268d04c61ad82f2819b192c0fb40c580ce25f441893d28187555ca2582fb02b64f2c1148290813b0bf48079003029e103c6da409b8b7e19fcabd40998b3617042eb40978d9a17049f4408b818a025c43481c10115025619f80008117025404580972fad025604c87c10efa025c445808b1276569433e80c501f24f0c4b488cb0bda4fdcbee80dd073e085c04a4099812e022c49d888b2b4a19f43e58099019a17b49fb97dd01ba0e7c10b80952ffe232a04ac09710d203148a5852f0dce02546bf895f0a9e09d204cc09710d2031493f865511e5025e06187bd0ef2022c06280950132025c04d9401019a04c44798655033608a411789a5013a04dc0a688cb06b2068a04ec21b0f7a033441d80c5012a02741de81c513c64fac1d18d1308e902763de80cd104620ec04c809d12b619d44b0860f281e0e8c01289648337031437394b52e36022c0628099012e04dc0a6806f11962f6c1ac81b50355026e0d287a10116025c04d91af043604c448e975111e504c63de813081871ef406181b28263066c04540c3818606dc41187bd013202749de81eb0262082c0f2808b0132026c1d841e5812a116c114822f0e3e5a6c9fa81e5293a00142e687ab0776477c338420b8f7a022c04c809b073904c604c87bd0116026c1ce809d0132208c9de87bd0116026c1d8820b02621b043c583088263116c2d2969b1c96428c0988308841716943848095017a5edc1be41eba80206de4118099013a06942f691af043606dc9de81eb125224bc9238201059a510a0f5c21b0f7a1e84045809701360d5c14782d903d506de3d0808b012e026c4968357051e0b6448241a5834a1ef43d0808b012e06dca5781eb8116026404d8ec511e506de04c81b6819b022c04c809b0199030e062808b0d8a030c105859d04da07ac8d7893106ae1fe20f5c0990f42086c0f581b78f7a022c04d81b684db02643de808b01365004066420b8f4227148d7821b03d6500449641eb8116025c04d83570529030e3fe80c30f7a06ce045809901363b144af41b1874606e20d2c08b0132026c3de80cd9d8a25a2061c09d012e19d4a0a408b818a022c46880c3043603344ca80f9010e0bc418493cb026e261c05b946f1315033610d91ae81870314066899501f202e4490808b11a2031404380950132027445686cd0382155443488230ae226444a995150186260405e869681871ff4062808b11a2027404b85991aca409433a82d70bc2261c23c84c90185033604588d1018a1b9c04a85ed01a646bca0083d3045a08cc1f48ed52e1e31ba045c8f9019a031404a8099013a06944ca91af045a08cc2f6892312f6453432c8869104615c40458990834b06740628099012e049417881c110d21de40d981b104360c2409b859b034906ce062819d024a070443487790132025c38086ff035106c6062819d024a070443487bd107623e432a809901361824358895306aa0d32066c981115a03142d08555019a21c441a958f13150336062855522da1bbc043893e818b026404e8097018a06c40d980cd12420d6c0f58987041607c42cd81a90eee1dfc41087050ae2350c69f8d3b132215ec22d858111a9082e06681eb130e06c449086770cf22654105898083d7033445681b3036224841ad8099012e167c09d81ab0ef62044a4c898a819b06c406681b30132026c9e1877724c606de762891c819b06cc9e1877d0fa206dc06688ef2ffe06ca0dbc1b306b2026404b809b05b206dc14986ff03521df43e8929e836f1e8c3e7929e836703140d988d0819b482406641b5919616544b241b1836a031404c809d036e237c2b8882b0f8606c20dbc1b706aa0d644a941b78b3606d404c809d012e06dc4c8857110561dfc0d441b7836a4f0c1d78776836b03140da88d1019a1c54a9a91cf130e26044a98355036e50044ca41b7813a025c33a83ab0a822004ba441b58132026c0da83590b364f0c3bb877f24c63b140db895b03c250044b441e18d8e59920dbc26d019906d606281b391965f640d8c0c50132026c4658ec511a1068629895dc8337026404d8ec4818b0314066c99f0132026c0f08974818b033419e80cd018a026404e80971d5e06d47d040cd818a066c04c809d012e0dcc06681a112760d8c7d281b71d6906860cd80c5019a0dcc04c809d012e0d847d28eb503623fb2066c0991242254c49f835324e61f0c448931d131503160cd8099018a16c406681a11242254c49f835324e64a6498141a1819a03142d8819b0132027404d81a106be3b141a587c10d561b64414857525b6252a0d0c09901360dec48e40cd819a0314a9886e1012a026404b969302860cf41788faf1cde536c4d491de819b0314a988099013603340d0833d1f3906864a9809901360dcc49f836b1f3d033606295310336033448e8099013623cc16c8f7d19d63e6a066c5b10132026c1a583610daa1b6436b8f9f06e607ac1bb82cf1f3a3e3c19180cd1e49031604d80c5034206cc04b8ea303623f320f0d7d91d89068606281a12c9a11d20dac1b52d25))) (q (ReplayFast.packedGroup 6 0x1741788309298a3ebc006812900be0b0c1158e4f11c200b202fc1f10ff5017602988d3001a5cc40de82f1061253147d79373029e04a402f81f10ff6274c193824b28aa57ec2b3956900b9017e1788309298a0034094805f0496171c4cd8e9103761fea02fc05305e20c24469886308a9014e83e805280bb216417e405385e20c247d7800d029e04a402e8237235e04a40de88e100a632bc5f1828119410176a62899b258e4a343fd405b837a014e46c80b9178e2edc1b094ec805f00340a781290aca22d471990e106025c04709900f064e4e2496f8dc703c900a617883031f5e0c24014802d801a053c17883091f5e0c0c094814d0aca22d40f89691064e0bf2014c00d029e04a42b395691c665a447028327064242cc17e9555022207d40ef870b018d00360068029005e00b442f8dba805b00bc0068029005a271c6dd402d805a0cf40299569005e07c40068029032e3fe4800807d07fe4022029c02f001a00a416295f0805f0a4c016c00d005200b46b991ef21be07c40a681bb00a500b642f9372801b0034014802f0dc600b402d83272a15016e2f586e305e259bc8f782f124ce39f42828e851b1a061cbc582f8805b00bc371977d00520bc40f9802d24ce0174008830300564394165943c805b00bc02d8565005e00a400683270c7e19f4b36839500b607cc371977d05e21ad434a8691005a01e44cd866725820a540498e8b1659017686a8dff081e4384054830480b71b8c178833d027a464c19984ff2bc61b0a017c05b00ba5df4006802905e2482402f88e1005e05349a4832b2ae100be014800d2efa482402f81f12c4a00ba02fc12300ba0f4c96481510d6a0f3cb4c816680b70034178805b235e0c14195822d0c220bc43c693431ded016e00682f123de0cac933805b2bfe0c2202dc00d241200a4bbd805b0b56602202dc8e12efa159435a81b7005f22d4807402d80be016a015d26728aa391a006c02d01220cf401482f100561b8c0f9802f24ce01e4184977d00ba39cc9e5850b28aa028c04f80d701c25e2c0f6800d05fa227a03cd2672e625c6c72388d328a900be01586e3005a0bc401793cb0eea499c739402f8022021402e802b005a0bc4ab99161028e1414798402b805a0bc4015802f0a160c22017c02b05220242015c02d01220cf4bbe802905e21ad40158325064200bcab491af2efa23849c580a51c8e384a017c02f2796061c35e8395061201740a39455042a3b2c92e977d11c20a9c0f882fd2eee0aca017d4950d864b8c184402b805200b4048833d05e20c3404280af06761adc015808b2efa1ad46c3802f2ad203a404e8455072218544709089271643f488c8e331eee410c89182bb014a01e40e98e230946486a04ec61522c100be9e5850d005e4d44475402faefa5a0c67488e100de068c0f882fc805700ac019802f27961854bbe88e103e20272057c08501220bc419480af04a200ac0198213005e141436140af81220214194802d05e2038c124926728aa46bcafd408593aa00b6048833d00520c0401686b90dc602bc2b288e12efa027435a8085022622d40f881f51c26445c6df96b0815f024419e83012efa0f4c2b2802903e222e404e8087034500b617880af0c221b0c057861100be0bc411681a5030e31b4bbe8091005a0cf40cc8301074600a49fc82c90ac655a409986b5090e12240e381f10b9601ac50081a315025fcc4ff41a5aefa0244016833d015e0664116861100be0c0401482f106765174b9b80e301da03c463686c305924dfc09985632ad2173c35a9743090e122404381c70346393445c4199845a184402f82f10782066419d945d01c626946734199845a0bc40c389a50d8502be178802d01220cf4a1e805f24ce0f6c47083012efa00a405792ff215e4cbc13c86b5091216a49a888b52166384c84e8e3321124afc76340af85e250f402f926707b616a405782290aca4522016c05f05e200b49a4802d0052066402f81f304690666048802d015e0c04178822921820bc410b833d0aca4ce2057c05f00564ebc11a85a9063d00b61788f370c2208c402f809106020cf4057802d00220f640d28565010102be30880290c7608b41788ef7236600a4048833d2efa158c3a186b481230bc404886e32bda0cd4125818706060b8c0cc80af276618446ef91928333092c371977d00520bc417180af2ad2158ca0d90e0815f0bc41e682ca812300a41788091066a0cc4370946b3102017ca2e82d1015e5f7497f409185e202443708337240e3eba048c2f106060bc4903805f2efa00a46fa8187240a47fc05797771aa602940cc822d012200c4a7b92eb1b9a4b2447b419991c237e47f3980325d502bebbe82ad11c243546ff840f2ac902466ad84d680530244057828f00520e3c88082f10e46017c0cc4029871e44041788029003a5b84b73964301e2037c07791ff067618c4a4983dd07b25cc494e926a851f02441c7910105e20a94b76828e854b1af4048838f22020bc4b7096e7051e47fc31c85eb003a048cb8493b305262eaa14ad51d2f165ca2057c091071e02bc2fb83f6851f5b840778166815f0e3c1f9802b01be03bc25b8f4e805f00bc00f80af2ce1066602e89d48123066401882f1005a0e640108f3107f2037c048983727061b842b28418833344041788ef303320a3c149c33d0ac90a4619e85668127) (q (ReplayFast.packedGroup 6 0x20d404092ed17622ad404c809b0476038a040c363047a2b149ca4075974a5ffc55d4065a35e08cc1168029268614bc03280b12e4e2e2c9c6966a80cb5e04a2a91488083013402095c7009a0f4c9db805d00521b3406e867d053617b4336935f08fa1a7416a92b080bb4d7c1d191af043617b4362804d07a601740208aa3164a2d9c2cd81890c9a2d7431780930a662d8202ec02900ba306465694a918b90176026865924fe21a441183d3235e00a49af85ed0746086c362806500ba2f4c57b8115031219f465c955f0cda18bc668844b10b6024a02ec029009a0f4c8d7821b00ba01969af83a30bda1b145d18acb0312166c60d862f01265fcc60f405d809a00a480a833f294500ee07480cf0bda2744040867d26be01d40149859007601040708b66807700a401d9313183d00ee366935f235e086c2f6961d022a193c9d294a3047a55ec974886706020194950907f1bb63bb40eb836d0f621ac42f385e900d212a401d80fd062e046c02e4115995a19641ba8c6881d3033c2f689d1010219f401480dd01d2011c1b192e90227193c32c8be081d300a4366804d07a64bb40748c3317621544b7540e98052193cabd92e9009a4e9443987d310e220d41b281d70c9e0f4c04d974525da17f496280e38aa2166ca4f972f0bba4a7c958867b0202245c02940dd808203745a280e18c9a154459a920281bb1544a0340cf8bda2744040867d26be0e8cb0e802930b2013465080dd009a0f4c5ce8029019e44ec5a38ab316660d8cad2888b1122223c3fe87d3106a0e0416a86a1098617740ed852f0a8a3af45c140cf809a2e740678ac717661facbff40cf809a0b64b8680ce81bb4d7c1d191af043617b403a804d07a600a457c8bd5195e2da461386511f2e08f46a38ddb0312102c3848cbb090e420a026d209009903664b581aa809b4d7c0269401258e50d48d7975d0e2a02cc241870881af4b7c98040d1966223ea026c715009a22f437a86fd0dc2023c96b940101930dcc059975c809b1c5438487150d3648240aa86a1272e01346a980c9011d013638a86a1009a032621b935e809b482402693970abe0764c1b80410a0e0362026c04d2631002e00586210c3e41e2063d65f201902be23f869e81530b9cc3640a184f637c204fc0a11a5e500404f40a1999602a433a8d0901423144057889118e2324a057cccb06c63e64bd08d2a8143332c0508f23192502a666586c7015248240508ca11926219c435835122a60e4c39040a998a2332c0549503199631441b186c701f21d3c9b78ca125b62c62054cc5119961b1c44887d301f25ffc6508b1925b6324c695835115fd02860e08156813f027c5fc80a11a5e19dc3638ccb06ae48245c98c5104420b641b78363008e58343e581390cfa09cc0548657032248742cc8d08815320ec5fc80a11a5e088433b8f050c11027e65080a11a5e2fe404f8d8b271902865fc8a8d014232848ae809e81432a346658bf906ae2e4c16c8715070a1f343e887d30ece20d405081911ea6154c03d85b9048205e409b8d0902a6190c2af8cdd06e64ae40df40a199960d5c89b81191a32342433c819a813f2e4c665944f192502763ff86268127027c04e8cc52dea024c661809d198a2d7c32780b70daa46da04fc5bb197902769048c1d013a296a049c2570125027665e906d18c1024e66280b728ae32f2040c0d10d3500d65de8bba805b17ac01693ed005100b62f586e3010e1b9c8d7802905e250041168787005a0c042b087371e36020463681e90b8a00d4896878d2d62363c97c900e81230bc4105821681172d645aa80b91645021611e861d0d761b04bf7864b23f641d2015c221043618742fe86c7174a3064042802b0d820bac35f97ef13e230241a893e30b1a022c13983470f861ef4448870503c21f2ca28860518524a6c33e85a91e120b5412c805920d1022e36a82a305aa58eca92402b983208845d2821b0c3a27c460483510e2a4f8c16f821b04422e9418494c51142163410d83090bfa30644a286c722e219d43028c29043245ac01581f11fd5021635d871b060501f604591ba80f3022c789405d811648b202dc08b0e8d014e04587508073022c38e402f8116484a016c02f005a17ac371863d21b6171c12683f10bd618f4ab3934327ee037401c871f22fd00be2f581f30dc64d0c9af82f713da049c182402d8bd646bc37183f10c6e48e49a189a880530034014802f046200b4904885f029e07c42b289511fce36d4807830102ea3b92017c02d241200a4006814f00a60174043802f00b50176006802d241204a46578b0317c64a7c3e88835001a053c814819080a700b490480290436003409495d900ba0324af2805280bb003401692090052021caec896710be053c0f891352b4636d4743811506024d047728175044a403ca3c80a10256159c70b898880a732bc5818ce317c6596c741402f83e2568c18086430ace55a4807402da41200a442f802f24120f4c47086e31ada48241e9802910be00bc470907d0052217c01780110aca081c117802d029a0ba2016c02910be00bc470824d0dc6021c0088565001a053c178943d2ad200b418289791bb20c9c1d28e1502de3d9a016c6e305e250f41809705219500a6006812905e2014c7d78309298a017401693cb07a6159cab488e12d2200a4a35912f05461a4c9d1402d80a6) (ReplayFast.packedGroup 6 0x3a348f98e9a834f058c02181390322065c0d38bad27e204c20d3c6c70086054c3ca8363159e4aaa0d2cb97199e34d462a8d0d06c608f43b986a71bf9067e0ab93c500a1065e0ab8af3032e48245694197955a010c5608e792cfd010e0ab82570085056e0498a5f01d2331a021c15b02ae01440218af314be447466380e90125010e0c8815b02ae01440a997b3243a0b5433e80432c82315a021c6d50322054ca92804325690646904815682b7055c0b1815b163648240c3cc55199e40746944021804208bc6c997330611056e564815700a2482438a86c702a61c242d7855b278a1aec35b86cb02b6061c33e81910cea32d48498c7c83232134445888725e22cc20c3d46d0d3219b48d8917f13f9055e0ab8cd302ae031669682c7193501460ab802900a22e6419f80c482f31b1c33a81e122e247348d0872b0d625b92040c3630109014604080290056058c0c88051163631546678a911a3a01ec2a6813b02f65aa4bff405180a202040c88a8114be00a451f8363010a28bc12b837304da2a4c0f8823d1f7d01460408191005601ec0288af3136e05e40494051805602040c8807b00520144569954f188a05e61d4854d221d01461b1802b0102064403d815306fe1f343b38051161e15340bc8159162901460158553010202dc0158081032201ec0a9836306fe1f343b3817b0276061c0428bf100a207c46da4191805200ac0b18aad172e2d8c5c39547168202941d4854d02765334bff4187805200ac0b181530cae2c6c62a8ccf152234741b1854d027601ecaf3837e810300ac0b181870102195c32885791a690206040802902c62cbc5cb8b63168219dc3638b3b2d75061e38d95a2810300ac0b180811522029432b85c52d621c6c871408180a200a40b1871501621c6c0c3870903e202020c4c029011d061e155816905ea0b2ca5a4163a802055c0268c011732058c0148c5919a6597cb3f416382ae013458f89351a421b24600832d1a2227ac3e58b991936513c66941578312055c014832d02c505465cb8c9702a22ff20abc125030e055c01d418995920644037821b03121b140a9834f203e04944618197172e2ab45978b7d033317b40cf4197824a193c32c8d3502ae00aa0c8c189027200ec0c481570271062e1b582ed0f7e1f0c43587b511224f7418a8d28831350040b1c163024a061e0998c5482c7070443987d310e220d43738163030e5d8413a9029191d061e572915f1405058e0e08871106a2bcc52f9029198d055e8d7821b0bda50043628613126a248c1d192970f8a09cc0ab8aad165e06245be41578d8a055c3278bff163a33447418d0e82af2b243628153203e4414bf98b1517ea14a468341538ec21d8a0a8d44f199d053e0818abc827b021c68a8e792d621554a67964a827358fc440867717d104ce18681250266332463383eb14c104ce186836302665ffc3e6886b22960c3409296d682670494924412bac8a3402094c9350051049e014804116d1048ec07985a823705bc0524119a87e56ea077c3ab09e1037e07780df1131014e3f48052822b50fc05c8a2a8227152404d402386a2008a07ec5a7017a115c1db849481d304ec80b40e39342038cae08af92c3203f465d85a907863334b1680a701d22f544c78137034626ec81440e9999a038c57c893519ae1b1c33b9875106203a207ec93519ae038cae082d710622be466680e9a052068a071cccd2896555c17d814d0b5626840718229048e030c10b818b20824c44a06817d0ade334a071c0e319761664aab814d0b5624d466b8b6920d62f5407f887505e645648858ca081c733340a6893519ae1b1c18c84a7049e41ac5ea852f19a619dc4df40c5834600ac01495f300f65c341b98df0805700a4015409b8b6e0312015c02b04ae026a015c02b186632b41b180e9037a1b1c36c80fd01c60d4463a40fd805630cc04d867519c24f8cb5b8c750b4a2c041a48cf281c700ac04d92b726de33cc96d8b00810b1b1c33b89aa805704a4015808501361c548b58029239e2bac60c8ca918b9021604d804d037a192c01580e3005203f460c837318ba1b6c04287b31946026c02681bd0d8e1c5433a884d051a25dc9c38ca480b716fc02d402b8252038c30e809b005203a40de85e10c9603f438a83730056086c089823d18120d44a588675185245ac8e79359159a30bc7668c2a822700a48f99074805700a404d80fd02521874015823d0e36015a015c02906e604a4325809b005640e207ec02923f503a6026809a81c716349f1809a81c317841b582ed0daa08f432586e506261ecc3db8f93108a148c31540b18e361bf204dc0b101350376158810100b5033e26e85b722660812058c0b1007750040148f2b007502c60588be30052090c4d940b1805204a46578c3505b2011c33e8c771366429413997dc813700a44d94099a37a45944a34095810e4f42038c8c902de01c40b1400f834e38b2005c00b001d020628488f680eb448c896856b1f550166aff805880cb23d47b14041922a090c5998041126a2e3436485ed235e4d7c491821b03aa0e8c5c1818915665c3c02ec3e918dd010612183d316662acc5a397ff17ba3e043e485b70cfa454c5cc8f99053500ee01d8707009a0f4c01485fd0d9a405402e804100ca474443987d3253e00a436691d110e61f4c0898075012a474443987d310e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b42035c6e70e6e07c42b080ea80ab1b1c2fe80132b82068c03e85b1016e07c48e9949d0e6e3fc402a8fe32866258c4b7867705aa47d431a82bf1b62097c1328fc51f6a0c9c035407d8346570436380130eaa02dc0f880c700aa01f404586352555022e2d28587002619dc8fa93f508b63c04275901b1dad01f600981a300aa17bc05b807923ea4fd43c58f0109d607bc80540798d8e466202ac093199a03a457c4013a23a0cb400984d30b8a01541b9807880ab0154b2f4079867e258c861405581f656aa025c33f03e23f92009c4cf002500f6886855b2d82042a009d5c901120f0c2d48013007a5742009c0132b9202ec2d483c32f3e263c02580910a1d012e0a382f10a023cc2021c4e3300e49a425e80148027004c025930b08a60f0c012962d00aa51fc2d4812d029a0c0465f92ff00860cc2025c0132c5a0f0c0129557241e53545734013878616a424784592b920224bcf801323fa278c02a93eb0079004e1e195c90112004c28084488027004cae480890b520f0c28b964d007b055c2214013878616a4bcf803d0a2a139c009872d022e0824aab40138b520f0c28a84e7091e5e7cae4845902b6004c1418f950131004e35c801f041e02fc06d8012807b0f0c2d4848f0cd25e7cae484590112003418684ef08c20ff402a923b02c647f4a6193eb02ae51ac0a680bf241e58ac07a8155032a361ca2a814703f2082406a92051e4221dc0458079009636b47e18fd3007a3eca03ccfb11b563f4401e8fc080970e2401f807d09f206043ed8f8d1f0a01e47bf403f807e012c6d04163ab9201541e185a9091e5e7c22c815b0d722694104820f2aae015405f920f00270554009415b8d8235a402a89e282af0f0c2d484312b15010e27191d3008642b4c22819282ab15cc0b384e70a29054e2d2800c807700ec0a04149a35e34e49fd414181f2025604a86e70aae164c0a48123029a34dc366852f0dd6219c8a981532e4a05020a9c6e70aae02540a485930246053469b852f1e8e304a0a8c6c1042d0526373855702461b9c1b88094828358c4648412382661b3456a8c2306b2378cbd2409582821b9c04a8a6106a209d204ac1410dce00ac2a8833f02460d4419f802b2be6025403d8b54828300ac2a8814114824ab4ac18a6082831b9c0a08c230aae56e20a0c02b0aa256a401585510dce0cfc091cb652be601ec04ac5671bf502060aa812280874e4c0f18584801b003452f800d198e0204904800d184241b4632400d801a095c040400d8102013400680432ec2325a021c00d1a6a010c62a8b970f9a1ed4b62400d801a02540218c10801b02049048095001a02041b08b41175a057412b8c56801b0204904800c80874824040400d80860204b5b8043010200340158139012a31141a886c718764f0433a884d0e2a0684626400d812a0ff40068a3f012a0ff4006808106e62d041a88361008601ec2a997610f960b5c61d85ad028245ac6f886f31c1104e60a6855b048e139cb6c409581021b1c0218715012a4f8c8b5858d16fa19d45a9835121a62e3a04ac095061a04e430e826d0c9608f41b1837320e904e6021808106c602547dd87150d8e095c9c3916b1a3e343c33a8c99185a052204ac0810e2a54a404a41318d8e22ea04ac3630db21b1c04a83570cee0214b899258812b28bc5fa930d0a7a5af2040c081008602540988139050a017462a8c9702a234d4a548b9682a30204098809502720a14021805d18aa325c1768ccf06c61344b26827303160d1a09cc151027204c4a008c9682a3020409c813102a20d84a0089271a5105460988043244a333a09cc131008601745fe4131810203e404ac081010e02540988bcf041a2efa098c08103820254021805d017221cc3e98150812b02040e0886722a6500404a8ccf1a523b6c64b40958086025409880bd2c5a00a2098c1310086025404089e7030607044339153027231f476d8d068273010c2d581c110e220d443787ed10d21ff441d80870cea109c015944b2aa6555a098c0950102010c2648cd1196a06c4ade40958262500409c8c97008602040e08869101e20ec0438029099e321ca8f809507461abcacb860b026e197209cc1312802325c040808702620bc40e0886918fa0a346434131810204c40499095198d04c60408087041904be2f683e90689038676e88e5263903162988ea480bb17b402e4081818a334a028c3a90055010e0ab805101021b7c9e28163032e06440c386c70086054c05b80e1026204bc5b1413182a6010c0cb819102c6061c05b80e102b602dc1b1808517e2224c5fa40e196822eb461082d92c0a58f2040c1910086055c028816302a602040708b9717fa333c5888c551a3a0b6402386c92c1a19f490e813881c302040cb8043033e038466889b702622f3a070c19f010206440cb804301c22eb462b954f026103860cf8081032e010c070859f157e1e5468f40e186c6067c3638043010a2ffc5fa80e1177d067e3638191032e010c5b18b41025f2cbc1b1867726dd02060c881970086055c028816302a6067c35c86cb298604e40d286c701022d8c5a0952d02bd02060a98163032e06440ab819f0d96014435c94c3008604e40d281a718ae33445ff812f0101069e0a98163032e06440ab819f0d96014435c94c3008604e40d2855b219e192c0d38c21196a2f3cb53823d015a) (q (ReplayFast.packedGroup 6 0x942898797001a14bc36186e30652027c3a78fc72c8e018c8d540af8b56555caa998028147028c10b4097804a0032021c0af00ee001401a80b90b56132404b8983196632e493f886910764c4c33e943101b6010c1d083a31e3e1bfc57740dbac462bba05cc125000a02bc0e08871106a2bb4659902914b102be04b800500ee17f401a927f10e61f4c057836125364ba416a867d286203e48af808b020a265c04580992dc604f2057c00500ee00d463d809724fe21c441a8869107616ec29d91f915be132464085e1011606e45d49556812f021c07c407781f2070443586c5015e01dc04b8675016e2794390409780ee024c00281c110e61f4cbb08c7880ef02bc04583fd0172021c0e088691076086c00280db00ee170c43987d301ba5d844ac40778a8e165c00280b9010e0704434883b043602bc06d808b07fa21c441a8769101e0c342fe902315da025c52c813b29321bdc8b984f702f605dc24f84df00ee131c0b040dd86b221cc3e98871106a151c8fc978f06fe0e1424f81d701b902be05c821b006a08bc11480af010e0704434883b01b600142a180f181e221c441a886722a64f1c00683790b625504825807e81e3425403340b9838221a404382f1061204dc057828d016e0704434880f000a23a402b8c7b22be29da057c005038221a404980af06a20b5c8af8a74815f02dc0e08871106a4ffc64240a9a4f60224154408387ee467cc204005800a022c267803500261b9c2b080a9010602ba054c08b002600d437385610e6e133c8dc800d2a3e02dc0e282f1038221a44078873010e0c24054813723525214b8f809306860f8c3748b0c815f02bcb26829d0f0902be05c84cf01e20a743c184910cd202ba078d18b2e32110205cd2f705325c7cb26918a816b386c18084552f6e50c2002c08b076e0f1c01a8013038a1cd407885a508b602e47698be5016a0012078c1c5001a07044388835278d03567808c6c800b1694a12871f2d364fd400281cb274e474c35b80f104060cea05cc27f10f5016e2c1800c806b03542fe8035024a07044388873017220d43e9808b02060ff407a891b176a2c8c5dc86cd00260e141bf8bbb05620b741b385472f1e016c9f440f5806a049405c808701aa03d49798ab881eb00d40458125038221cc3e988691046203c05c86e72ec203d400984cf01263704170800d23720e8c2148a24806b00d405c80fd01aa042c16b8bb8821700d407a80fd01aa02e416b915f1451033e2d58d7927960534a64403581f203f4411880f0216133c00981c110e220d42fe8035016e021c08a808d811a00349d080cf012502368dc808d00ae0e8cbde8092806b02dc05c8bbb0a8e033c00691b9074600d2085c02901f103f643481c101f103d606a80f9017207045e482d710d103ae8a981c281cf004c04540d581aa070443482f1010e022c07387030e021b9c5e586cd051a444407a854f01d6505c5e183a324ea086c18484cf026e1bb407dd1b9001903ae0738bcb0dce03d42a78ab701aa070443482f1010e0a3488885ad0d9a203c38180eb06121dd409b81430dda13dc00684d92f3a38ea07ac2752b2653fa075c993156d035606a8ba081cf1c042fe808b002603e404381c110d220ec0a79557029a0cbc2d587f681b719d473540d5861a03e2064c0c9235d0346802911e818f031c66b40cb806607ba063cc9f1a6216ec93c8891111e1f4c41a8a990a7a476a05fc7cb0f92208c8a991ea8177163c2db92b710a61aac410915a813305344a480e72db2255c8b7950f087d023e26e859708d100f601e802881071164af08e5280af015c571807d24120134664808f0e2a020c659951501762cc41b985c52c9643fa047c0d500ad020e02b807d2d6e2b8a02bc07d017e01f402b8257013d015e5b0823d0c3a0c34041807d0e2a473c006805714ba023c009809322d609f4578408381063324659809903c21cac03e9209183e2d8412b809f0dca318a05fd209183d02662c693e300f9020e026807d999a019e52e898d0dce01f406381c1010e21a40418cc90196024cb7990251966318c05f82f116c2019c0068099179a1e0405e80fd0c0e5e2489e8200813320ec110925b0132027a033c591260e019c5e640cb8106032c66440c7818e020c66440c78076593c37381c5018e32cc06580932de6244a041c07d0dce26345b0808b01a2307c19f8d8d030a020c04f40d18dce01f406896f328022f3404380b701b651e433c80d31965036ea0080d5979a0d4c63140d18a06022a065c07d0bfa02fcaab8b610026031c10d927f196621a433a809924ea027a05dc0bb018e333496d81392412003405d80c7199a17f404983ab01960a245b040cb983e1c5466c852f01a1031e04380fa81773c3c01540999046026405d40bf8052050205dc257199a49fc43391530be6263405c80f9179a0bc437186c309b20244b7985611d1255c482196fb0019026632a8257199901f6578898d0d8a1b9c03e80932de61b349ee959910ce21ac0069153013250045e680cb029232ca04ccaf10dce01f4b7993dd10d2024c09d9429101e13dc26c842907461b34acc800d27b233241d59411196501f603e808b805200ea03ecaf1002601bc659807d024a24d4664407d838221ac043821b0d8a263417886cd01962f34a008229042e08bc664867524ea359404f85df10c6) (ReplayFast.packedGroup 6 0x140714041800a01020c0c0052ea905ee0028ed882ef00140d14167800a0c1a060c0050181058e0028ca082c3001431a415b800a47020abc005243105560029716829f00149a9414b800a57020a4c0052c31051e002906a828b00148764143800a2e720a0c005180904fe002970c827b0014ba74133800a58a2097c0052c2d04b60028936825700144e54125800a2682091c0051a3504660028c52822f001464a4115800a31aa085c0051a0904160028c40820700145f740fd800a342a07cc005197503de00289bc81eb001455940f1800a2c2a077c005158d039e0028c2681bb001462540db800a245206ac0051221034e0028bf281a300145ea40c9800a320a05cc005178902ce0028c16815f001464640a3800a25c204ac005176502460028af8811b0014574408b800a2d62043c005170501de0028bfa80df00145ca406b800a2cca033c00516d1018e0028ad880bb00145c6403b800a2c4a01ac5990a9203ba018c649005500b67d490ff0ad643ca012d6f900190076271800c800b0074a0080050dce0094a1f803127ba21a4407802d2e3604dc4eb91cb00cd00b60028025287e4f740188063003a08bc11480f0804b009401687070116018c00e80050dce555c0a6944b048e5b5c820833f05f650340439633007500c60028c890126457c541402580c600b43838eab011600740028013004a02dca1f800d013616dc0499325191100b601a8063270e00b401880050dce4e9469193dc806b018ca8a800d0b6e4e1c002886710e2454c41a91f1062237da012c0bd0d2e45aa00ec035004a0074018800500ba304c03588730fa6513c611405d804a00b4002805d193a0dac493809e80bb00d40128031000a4e94a5488730fa60dbc6334035804a00740168031000a2ebc6014025806a007603186e7003a4d0c2f6861500ba24941f486730cde02cc2d38d39119d00760e088730fa600c4002801d17824a7c633401d803a0014031943f016e009404584cf038221c441a88691046203c043808c804b0014977801d038221a436280b7109a152c012867917a2457c5e04025800a31fc8af8cb6803b0094031814b003a16ac04595570026365c8ac402581ce018c373818d0b56021c0168031000a022c178955713ce51340a68099019e410443a94ad04ee4bfc8ac96012ce6009407b83251dae462c748843b17b215fc038943b056d01ae0168031000a4e9462d406380d6018c03b9401000a584c0378005038221c441a96d72b56175a037c00500d6018ca00961300de08a403b82f101460704438883510d61b14aa1872101220c040f88095287e177426180052c26175c2d886e70ac23b84057812b08da11947fc80d107220f7a057c00527fe2a2a04ac087011632fcb7180251e7e03dc90b89088123018c03b82f101224424a3f90d68123018ca0080050dce5b5c0f8838280c701ac03b81c110e61f4c018800500c6040c5f5929f196d018e035806f00ee07044339153045a1b34031406b8116004c0354077811600c43668091235e500404a93a510ce454c03b4095812246bc1169401005a1b34045832d126a1d5c9ee915500c5024601880050122193c0914091800a00b40998c5a805b02bc0168095012202e400289930266040c61e40b981221b9cb26868507150256016800501220254373801302324f744348823308202dc225845b001a56acb3d40af815e1f14057809106e600b40028de3012a1b9c00980b9017a593434298410f0a603c31f95ab06d204642e290fa81730034002813315aa311c366956c815f1a1401680050122378c9a780950be650c4337866d04e6603c22e863f015e04cc0a2943f27ba21a43de892700ae451c64840af800a2432048c2f120fa17cc37186c309b2070401680b9012202dc05785f30dc61b0c275934f0416028c9dc40af90ce454c4348823000a02ba048d34f0be61b8c04886c2817300b49a785f30dc61b0c26c81c110ce454c4348823000a022c105809101aa02dc057c00d2b5615b422595632759028e3c0822f00dd00b6342808b2ace00b414d404391ae00aa01dc0052b5604fa018c03b006224d4045403b800a00ea018c005006200ee5aa8005015e2d92018c043016e50040518031169e2c8c2a380b9007619e40698b4c817300c4a008b2306ae2d22018c04301465004018835106a62c92018d1af2802022c05b80d3017224ac0ea80312e1e04ba05cc6cd235e08b4a0086c5109a222c03140afa2be0292051d401011602dc55493b7153a151c01d86790bda248c5534043800a067402193b706aa50045aa4043816e00140218b55169e022ca00854729162c8c33c832d1699010e00280430a8e028c9ee88730fa65d845b240a38086151c9ee886722a61b3404591af280201de116832d00c75d74059835d237a1142021c0050d8a2e2404591af2802086c595832d03322de201dd40512e500d62f6803b12460322002c035000a01dc03186bd0d821394271804300de08a405183448087010c10d80ae8087010c07c81c100ee00d4434883b010e19d40d8860e815f018c44b807680c703e4021867500ee001404381c110d220ec04582f1015e01bc10d860913ba177c03194230671018e03b80430cea021c0e088691076022c057800500de086c30783a303e218242f185e50bbe27741fe82f110ce205c8a9830d0602))) (q (ReplayFast.packedGroup 6 0x523c0aa897d001903a626785ad1d5624e4463409b899e010400280e90246015437f948f001a1cdc04d40e981d20b1c04940e98082001405ac4cf0e6e01542d6916b017a3aac49c948f2a3e02d4225800d07465a840e340558ac2015204ac32d0052090c04a80d300ee224c068408381d205da040c00d27ee17b433982cd28861862020c32d0aba55a4a009545010600a4795813f010201041b9816320e243bc11e81b10231033608580b70b7a552407e40c782a6124a05fc6a50125029e26e815722cd023e053819e807701942d681a50e0e00ec33a808f000900ee2d680c901f20d842d5810b018e0694383808f000a00ecc20964d089609cc0fe882b10521f0c44795a72289023e91283d3235e4d7c06f84e92eb901960d285ad0b5602fc06380f5011e03341b080650d921a8c02e80d30e22548ca27408f8126023c07c40f5818e02fc0d285ab0b5a0324057808f8d9206f404740cd86c20332032c58d24b20194b7440cd8b1a02fc2d592251c8a4aaa032c58d10a6454c92c86ab00c9031e2db81a4817f06942db81470b5616b40d280bf019202bc91280bb800a0eac05d40bf828e02fc9128004817f16b41a880f90b56024c0d2803b075605dc2a48903104902ee0bb8549031d01962c691690e2619f4c2a403b82c600ec0d285ad0b560564032805d02c2022c03385b70cea1b541a886dc8077058c0e6803b0176073401d8707018e4d6407c80f10b6e5d841b0817f017d031e0b1803b039a031c048836120563d8a063c03b039a05fc0638093027a16dc05f97608177052c3638675019a058407a817f01750336325867508c2052c2c681a72c5e065407186750d8e1b541b092b6807707340a586c701ca054c066810b027a19d401d40cd82a6058c07b80f9019a019a07bc15301ca058c2c681d901ee021c07882f30daa0d8484997610d021f2c3e487d10ef2203c8a988350e22170409981ad02ee16f421490a10ded07660b186c70b1a19d40f088530fa6454c1b0945129820e020e6c14b02c6022c32581cd01ca054c05781f70191073604681cd0b52031c05741cd8b1a02340a586c7019219d443c8835030a045a0acc64b0bc206942d685ab00ca07340ac80ae839b01942f081cd02b204f20e6c6d50cea1b1c95b8f6306a2222c049883b1f45019608580c901f216dc1b080651ec506f62a4817682af21e44148156831f5ae48254065911e20d40324159839a05da0abc5df0d52270206ad14100ad02ae2c790b101350196825817680b73c5478e856b1d9d00c671a84251b3d004600880310dbe07ac8f3402f81ca016a008c031002202ac009843707960ee421584cd246e035401790d700ca08a418089a5229e0394476984080cb49743c882a90a1a4d42017c031015610ac0088065086e0f2c91b815903e60e8c0179177067e055a0acc3cb2c4e49c20abc13f06e6526c103806c805f001403384ef031e130c01780d580221a3caab81d903e6268a055c03100523caa03cc16102cd019601897b903ce3caa018c03100ca0f2403c803102c60014325806680f300c40b184c300220e8c2778065002610dc1e480050c96063c04c802f8cea166406a86c701ea059c0ab94b906ce0d94a5b82d70bb202ac3e585bf005e0e12032c16311c206f409340318b920e8c03c87152c9200c421b806503b6056480e81d103b202943258a0682b316ec26781d903e2056432580a516ba2a8c29e867503ba40a20acc1f1061a298c29e81591e76605c80641dd9ace40020edc06500621c54b248079013e015c32584cf06c61b1c5bd867526de0764555406580f21c54b248031009a01945458a61203a28140ecc14d0569019603c8715009a130c0e98057013e0d8c03280e50e11074e8368c6703a314f42dd836303a100c603c84c303a6076c018809f035616ec0ec8b6683b701345c881ab16ca2e442dd81d9ac62223c41a85da83a71c5402681bd036e027c66a901d270e2c8203cd2090e2a592402680790b92074c09c8437242a076c0ec938703e1076e520864b0149076629e90010c3e188c808831d1f8904e659f864b189d01e626181d9009a316c04f81d3099e30fc33a8599184a2d143638a430a7a01e48e48bb102722b5a0ecd1ed0ab600a20ebc01d01ca14420e9c1d3006206f45a141d3968a06dc62d4041809a01020e5c8531042270442d86d5038b112cc2081628057102401541c1882e00aa0dfc40d005501ee03d802a837b194401541b78cae00aa0d8c3e5005506ae29c802a834f15a42d7400d88b600320d2c5a7001903962d1800c8133383c04c40d7a712035a06fc0e501bd030e4f380c2833f166c0cf419d8a620672040c0812029068e258937883434364455419f86b206b20cec59716110666298893c829f00a409f41498206021c3e5929f01f104ce09d8176825f4a7c0434063825e02dc0098133029e00a40a481dd0b36018a0cbc5bb00ad043e046811517ba02ca027c10f23124e5c98f804f13c100869cb87150042133c0584021821e1c5437e91a922ee479c35c85130d764c64026871b004246220cac3a70055064e535802a80874c6c02140418082019a0c8c4c5005500ee049936f0075063e02e8013010d0636145802a831714bca194187831e00320c2d02902ed060e0898176818f09f40bb4005800a031a02ac00500a9049e002812681c7) (q (ReplayFast.packedGroup 6 0x1ae00b802b050a01a6a26803b0311014e0c4944c8077005c009955701fe21d4371803a8073005c015814d000a19dc0a282850bc206c40099557043621d401d86b930860e8c30688a31086003402887d3289e038a015c063000a1b1c01580390296014c06480ab109a20c4033c117030a0232029c02b00a603e416380fc80a7014c00286c7007202ac030c01701c6018c0114053807200143638063029602ac42991530f5e20fc0f087c3050a06540a780292dba059c03081b724b21c3c8e6860f09521ac40ff879f068d00e603580c100d600e40488361011900e601581410286018c00286c7007203e438287d3025d00e6035802b0282050c0318069000a1b1c00b80ad00720e8c3d7870510a620043e9877f1042019c23b849d035206b40e78137012e44fc06a888306ca0e1416d805280cf0014363814300c600ac0a080170072213441887050efe0e8c0568463035a04dc8c88096807301ac01581410286018c00280ad00d21b1c3828083297218b43e9877f093a0e340d481ad039e047403c8223043e00e403e838500cd01f61588101170101e636394b90a520a5c45181010bca1e62035c02b00d605040a18063000a1b1c429915300f249e402b407980c604c4002406b8282001436380d102061dcc077402b802e004c002806b036e06fc0158161002e004c00281b700de018c752406b802e004c014813f06e60624862405d84da0dccb7e811880ab1594a39400d8b320322003c007001901462cc8086802b03f408290d3019100362d4801d001a0054020c00d005f0074017403b802e24d40099557048e512c17d80ce806b03b48eb40278b7601da00bc041002e50040028e45006a02bc08a80a3004e018c0a5808d109a214c43c883110421df401d83a300a20eac1d680c90266133c142805526de067c42d836506ce1c948c8405582a6023c24b403b808221e440987af107e21343e5808b015e01840b197ff00ba02ca013c017006a02bca008005016e00ec02a80c90756009a02cc1870269009e013817680ab015409f8029099e0034a474027822e060401391d5209501567c18116807700ec0c180c8807716dca0080ba806b00ec0bb8035002e50047228005016e010401180930a92044c9e380f92d7e20c201dc017280239140208063029621343e5803b2ec2024201dc0172802391401a814b0082018c42687cb00765d84049403b90a620841704035802e50047228005008202dc01a8023012500d601a86c9016e01042fe803b027e0154426888b2556039c0cb930280ab005c0a5835101f203a402c403b806a005c014803b06a202d407c403b805200d43648017016e010442697d701f2133c006948f00a900d600b809b0b3a1b2402083ab006a0d442a0819b109a21e441f87c31116204c01d81632c9a09cc02e91471db6046202ec5f305e21b8c3618737116500ee0308edb00dd00d61d5859d0082019c01a803b02c6018442088131dba01f201dd8412c9a1b8c02b96f3160e541201ac0e701c201f200bc0b7007600d40a3801701a6017403586a30d4e391419680291e5603740b18363120d01ae02e80412d2d005e05b8035028e01043648085016e010401a81470076058c03c812d00d6005c04a8004802f1b5436487af107e214c41085fd0bc2192c03080bd29620e8c267821d01f6029c42d92b72442048400b836306c20bba03cc1630daa02dc0208035028e1b2442687cb0076020400282f3017a133c03c83a301f6058495b4079816e00d40a382f30bc20104451821b037a036c36483e1026e437403c40bd800a014401485572c5d0206196929f024d00ee01a81470082024c36480bd000a02dc43c8829007652ec0b186d50bda2704040403b8d92051c4299263109a1ecc03383c5005200ec07340bd81261b2403380d1006a051c02080b705e6058c042d8410be6072c006408385e607143164035806a050c0418041010a034c049817b05b2019432f8107258e2bea042c0350106010404280f901a20244056809100c6050c36488790efa04cc0d6408580c6050c364884d0f960194bb080b880cb018caf54035808201940a38035061a04fc042934307a64f7ca8981d5042203340be927d017d02160418005010a39140028041006a0c3409f86d9028e020c05b884d0e0a1ecc3e587c3007659ac8b8810301720eacbdf826102f100ee186813f028e045436d9847270a058a01ac0350d923914095803a806b051c04180bd000a021405b8034810b034c049813d016e021205ed343007500d60208083109a1f2c01a80b9253e045201ac041109a20c43e580350046034201ac04100ca020ca2780f9024a039c01482f102ee00d4002968f0a924f1c07a8dca806b088401a40838082019c02e80870d921674011808a8083010405e81411256031c33c80d30076020c03b403b8bda0f4c30a80f703aa00ec06640f78bda0fa430a975d0c265f7425d84e881eb0754066c1870421031e02080bd028217b430983a30292203c06640bd808202f402080c7015603e2063c0410156042cac680fc817b0324055c6750137500400240418082026c055855706e604fc19f90c48157026c01440598b5a02ac8b580bd001a031c55884950d223c2402c409b813601040028677017201dc16380d08107020c077409b813603d40468117010602ba07ac0af099e) (ReplayFast.packedGroup 6 0x14ac12a82bc804b005c59895f70cb5003e0178017007e009459a8037001e38b46f4826704c2370c6ea93a905a24e247178edf0e16605c715400f802e003c777816f1e9642d47ea400f84d6099412f8017207e420c78c920b02d6003a012cefb214e381c87c826b014a05bc7ad8fef302e07c40b290f70b6e009201fc02f0082012477d8e0702ea00b400b8031250600fa024c017000501060178017008205b40258fef00924022025c11101ad01260028001002e1bcc0254041800a005c017800100820124379804d00763bec7ad811b1c0d013600b804b966224ccaed865a809340f487a8e29224e09a459a4041800a005c941800105f61c6c017803f1dbe4e24948804d008207c438a93e30d3245ac0d2867d2d921b2c5434041800a3b7c96f80010892110c378938303e254f40e481a50b5a5bfc2db82ff2afa43da01fc017014a00dc01f403b807640d4837825d21f100ee00b8373206a00e4a84803a807f41bc703826321f100f681a927b0077429c13390f88073381c018d03504d243e2017c01706e500b6052801706e62cd4015cfef00563d6c00b875f262a381c0ba8efa805705c40b98efb1c0e4a547f7401d800a039400e850f077233641699807005d00a6002855b004f06240004023a7c60012003c00500020aac0034019800a156c00393e28023024c0088017203a00142dd80b701260d6451d853d205225bc41782d522a64bc438a9636802302dc00880151a2d005e904800480230014904871501261b1c1ac8c4323c2057c2db867519fa054c38440098daa1b5c04f4001800a48241b98017003209540008011004e00640048011014a027c29e81b28013005c008861d04aa00a400683731be20024b739837004642e2004c011001100a60029215002e187412a801106e6000430e8009004e601c21681a3086a42f485c80a1217d005e1b99389002d009e862823704ba0984036903125ee427a011c1c1217d0066a958004802f00447ed40138b76027a008c0052412001402680050026004477c803706160c1417a81691eae05bc6ff92f91fcd004e5988013029a24cc09b955880270014ad18011804254ac4b6400d831257ca003c0050e0e02c40028707000e1a8437a86b9292246c40114007800a003402685ab03e21c1c37a86e10dbe1bf4c2c804f0312133426a80072076467487494ad291200449b6805f014a2cd411c4011800a1c1c37a86e121d2522436f9859009a16ac0f8899b014a0bf400c82a11abe01241578603007e089c0e98b90800f001438386fd0dea062402785a90b56003473181f101ca4e4437084450a1a00440d78006801b00142d581f101ca4e4438386f50dc21b7c35d86b90dfa16a4006850d03120c241228017004600440d7903b000f0dcc003977b00b600c400980748047001438386f50dbe1a6422384bf20ed00866f1864b1669005ea248109218e488a009c02d02ea00da006c50f0f72144ca79800d0026001498c8021002a367401e8301291209b40f882a90d2a017c0528d5f05fa0a7c15080490c0618845cd4015809a0012006c50f001a004e00287070df9003600683010a250036002850f0e0e144c37a86df001a02a4224400da98a064a003c2fd006e03ca002c017000a08fc0028007002e24d4094833f116a0152003c017000a24d40294005802600540a38023001a001c00286c7002e05342c785b70316255a00ac013004600e2009c023001a005400286c7004e018c0a580132b5e018408b4013804e001436380130296008c031884d10620d840334027802e279c00685b7272216ac00a8007005605340dc8099018610b421d8f0d208238740b78f6c8047004c0038023000900360098007000a0034011c67501fa0b1c064400d800a1b1c009800d0296018c42688310046019a006c00d002a005c00e80e52aae512c0a6824705f6410402c400d800e00143638147001a28b401480272865003601c8041000e0034028801306c20054002815d0076058a020c147000a1b1c38287d3002600143638023253e022a01cc0050d8e050c031884d106200e403b818501dd00e600980050d8e050c031884d106201940ad4015829e001c0258063002a03f436b81ab262d00560258063002a004c00286c70cea06540a5870510a600e445187c322a6070c08b4015802a00140db8007010e012c00280150c0206dc3638063029600e403740298b32040a00ac04b005200540c0810e802b00a40a580630026001c00280150cea03f4078901d020900560098007000a1b1c00a81950081012e00b800713ce159404c404186a21b1c3828853239a1f0c0754013800e03e402b8599002621840c8814f1d49004e0718016800f005c00385b72722017400980290095001e00b8013029e16a40158041000e474c47084fd21e1017600b801313ce05349498189060900e60c8818c805700e4015801700ba01a401c805d002e00ac0a689e7019606e40a8806b0056005c0a689e7019605442b296d880d7512c1e583b927d60cfa02ec017005600140b1805d022e02e40d881b90186004c1d181810a7a003406486751ace175a02ec163002e00ac02e81b1058e038a02ec00502c6178400b805700ee01bc1b083510c960174009955701fa086c33a8599296101760b1800500de192c014805c8073001403581630072015c08b8ae100dd)))) (q (q (ReplayFast.packedGroup 5 0x5c052801d001e196c59f86d92b4a2a1c44880230fa65ffc55540538096015c003c017001e196a001c00700050036003800c80a3001c92f404f800e02da026c0071885012e00380928093001c5424043800e2a0a01cc007147500de0038c46806b001c6064033800e2d3a018c007191500a6008823d06c6569466f888d0d62211a00fc0071336094c00f803307be010a012c007012614dc02b4021800e024c62381d11a2d00760038093167a07445c24019919200044cd400f8cfa004401d8007016e003c4b68699013e130c06282b91509001e00780070e11004e008867d007230544b68c25001e1a6c34c82d509864a6c3e487d122a620d4009852f00525e3c6244013801e006436580130e21004600b867d006a00c40128011002a003c00e87091bc20d8401092b9006e55f400385e10a7a09c4606403586e619f4025800f0c3a00d4c2c804880971874025861d300e003c06f866d0bf20fea008c0250022005c59b404b801e55d2024c09d0e164232008c0250daa187433e8017146e003c00a869930b2308c26180050d8e17843258c07009200c402b80110b6a306c29e85991d4a47241a095dc8093187403d804901b10096013802500ae0054007830d0cfa1a642618709003a16343858021006e0044143402586c60c3400ec67d001e1a6430e985906e602740248431096200941cd83970cd9004602b84e109b6024c00881d7003a522402591190a363dba025c5250a323dda024c4b1135e0fd41cd866c80832324038816f04d606d201ec0a50b6e243a011c1a50045002e0058026800b013c002403b84ae001201cc11f000900d62bb800480634874002402daf660012015d319000900968ce800480331bd400240118ab60012007c7150009002e00c800a80030c04000400d80222b42005c001002e00bc0058301001e00340528025006e00c2012c017006e381a006c005001a000401780b70bba20c4407802521ea3fbc37981f103761c22012c137002e24cca418b30801f003409b802f016e01cc007876b0bb9003e0008301002e029401b803a801b01240008301005e00b401c8001060200f2005c02f001e002c01680491a923bec0069035005600d430d802521cd00d60fd90f9021a2a92012c4f30126005c03f8a3b15060d4430281a0801b4be498f949d2ca5002e007802f016e002c87a8ea5242e003497c8fee801b439c87c803b206a185c9ed400b801e003400b80b7126600d421a8b310cb619f401295090c7e002c4b64035802e00d401fc5bb166100d60028017011200dc78b813b258a4bec66c896d0daa1754419882f1032454c3869125002e25b4598803509b6) (q (ReplayFast.packedGroup 4 0x1c9c0f8401b802e006a00ec01700060b54135825f003204dc020801ba16a3f22007c0110006013c006800f0096009402e8056801f0044ad2836300522244135868a801b005c006801d0a920152006c0110096196c02b4009802e004476191f317da006c029800f00a9000e0138015001214bc0158017001a00bc016800f003e47cc0018bd88073005c0258049005200e2007c017014a152400e400d802e0dcc004852f0056005c761800f000700540018017001214bc015803d014a4ab4006864b061e28f42988038807b14f42a4802506c60132007c0090a5e00ac00b8ec3000636146e8800f0a7a152404f8051047a0132007c0090a5e00ac00b8ec31b5233ac0f8803d0045000e01780170012000c85a8da8801b005c531836314850026029805b00b2005c00780090dae074454380230019002600a805b00b2005c004802080b300540038059002e003cb598061989e2a1cad2889100461f4cbff8b1680b3001c00b8009801e00ec02c809f0012192c5438db5004607c202dc059009e016c025806100ad016e00a804f00b6004400b806500ba010c031803880cb005400b8a8b147a018e325802880b7013c02d803b013e018602e805f802e003a02ec0270dae16ec0ce819925e20e8c261888d08862064a9f405b8076012202cc05300ab) (ReplayFast.packedGroup 3 0xec00480a50092192c01c40098012027c00b804b00221b54849804b006a018c01940098096005c16381d10069000601d80008007005400b8021002e017c00a96b3005614bc003806100ad0006000809f000e012c16380308003004400080a5001200e4001806500ad002600a8001014a004432580431516000e027853100b9000600a8017001e0034000864b0272001c01b40018012005c000802f216a605c7fa803f20250006001800d0022007400d825b00324d040008fb88033000c006801103e24b7ca9e8019004616dc78e816f1ef100660f88137000206ec00c8e911009006e847905500363d240b78fc91dda))) (q (ReplayFast.packedGroup 2 0x140e88003013e00448498c90800b005400480570006196c0088cd4800300545308015009e0d8c000802b0a5e27245454001802a00041b186d90012003400880a52b4a011c002800b01122a2c11e888d146209bc29885bb203a067440c97cd008a00bc74a400d802a2a5a004c015002e002401080428013) (q (ReplayFast.packedGroup 1 0x154849864b0052303a002c009000e00ec04f4003801214bc2a485310056027c02b80650149000600b801500020024009865b189d000600a86d90002) (ReplayFast.packedGroup 0 0x278003000a004400085bb0b11000600286d50022000c00b800100ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36865 : (runProg 6 (evenMask 217) (s36865,get4 s36865 0) p36865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h107 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7470 u16 16),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R Z4742 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z5290,Z1820,Z1820⟩,⟨Z2573,Z6848,Z2573,Z2573⟩⟩,⟨⟨Z164,Z3877,Z7623,Z164⟩,⟨(R u117 Z1062 117),(R Z4860 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R Z5537 u93 93),Z1954,Z1954⟩,⟨(R u63 Z2843 63),(R Z6940 u16 16),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4146 u84 84),Z7798,(R u7 Z344 7)⟩,⟨(R u90 Z1328 90),Z4997,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2166,Z5711,Z2166,Z2166⟩,⟨(R u62 Z3192 62),Z7146,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z618,(R Z4427 u96 96),Z618,Z618⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5143 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2339,Z6752,Z2339,Z2339⟩,⟨Z3489,(R Z7299 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,Z7503,(R u65 Z23 65)⟩,⟨Z877,(R (R Z4766 u76 76) u84 84),Z877,Z877⟩,⟨Z1836,(R Z5435 u96 96),Z1836,Z1836⟩,⟨Z2620,Z6868,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3990 u76 76),(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4907 u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5579 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6978,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4203 u96 96),Z7837,(R u1 Z404 1)⟩,⟨Z1372,Z5042,Z1372,Z1372⟩,⟨Z2198,Z5766,Z2198,Z2198⟩,⟨Z3323,(R Z7173 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z669,(R Z4464 u96 96),Z669,Z669⟩,⟨Z1706,(R Z5208 u93 93),Z1706,Z1706⟩,⟨(R u62 Z2368 62),(R Z6779 u16 16),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3528,(R Z7356 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,Z7561,(R u1 Z40 1)⟩,⟨Z940,(R Z4807 u76 76),Z940,Z940⟩,⟨Z1866,Z5462,Z1866,Z1866⟩,⟨(R Z2663 u116 116),Z6888,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z295,(R Z4044 u76 76),(R Z7737 u28 28),Z295⟩,⟨(R u71 Z1158 71),Z4929,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z5611 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7021,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4320 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1448,(R Z5094 u84 84),Z1448,Z1448⟩,⟨Z2251,(R Z6305 u16 16),Z2251,Z2251⟩,⟨Z3376,(R Z7201 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R Z699 u94 94),(R Z4554 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,(R Z5229 u93 93),Z1746,Z1746⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6800,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3595,(R Z7415 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3833,(R Z7593 u28 28),Z88⟩,⟨Z977,(R (R Z4832 u76 76) u96 96),Z977,Z977⟩,⟨Z1924,(R (R Z5511 u93 93) u96 96),Z1924,Z1924⟩,⟨(R Z2691 u56 56),Z6911,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4098,(R (R Z7764 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R Z4969 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2095 57),Z5658,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z7078 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,(R (R Z4387 u93 93) u107 107),Z519,Z519⟩,⟨(R u63 Z1557 63),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6727,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3427,(R Z7263 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z5253,Z1764,Z1764⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7448 u16 16) u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z7479 u16 16),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4749 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R Z5419 u93 93),Z1824,Z1824⟩,⟨Z2582,Z6852,Z2582,Z2582⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3881,(R Z7628 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R (R Z4868 u76 76) u107 107),Z1079,Z1079⟩,⟨Z1963,(R Z5545 u93 93),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6950,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4166 u84 84),(R Z7810 u116 116),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5006,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2175,(R Z5720 u107 107),Z2175,Z2175⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),Z7153,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z625,(R (R Z4434 u96 96) u107 107),Z625,Z625⟩,⟨(R u1 Z1663 1),(R Z5151 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2346 u125 125),Z6758,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3501,(R Z7304 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7513,(R u65 Z28 65)⟩,⟨(R u90 Z895 90),(R Z4773 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1840,Z5443,Z1840,Z1840⟩,⟨Z2635,Z6874,Z2635,Z2635⟩⟩,⟨⟨Z261,(R (R Z3996 u76 76) u93 93),Z7701,Z261⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4911 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5590 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6983,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4211,(R Z7846 u116 116),(R u65 Z422 65)⟩,⟨Z1376,(R Z5062 u84 84),Z1376,Z1376⟩,⟨Z2209,(R Z5790 u107 107),Z2209,Z2209⟩,⟨Z3337,Z7185,Z3337,Z3337⟩⟩,⟨⟨(R Z676 u16 16),Z4482,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1726,Z5212,Z1726,Z1726⟩,⟨(R u126 Z2391 126),(R Z6784 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,(R Z7368 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z7569,(R u1 Z44 1)⟩,⟨Z954,(R (R Z4815 u76 76) u93 93),Z954,Z954⟩,⟨(R Z1870 u116 116),Z5468,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2669,Z6892,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),Z4064,(R Z7743 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z4952 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R (R Z5619 u96 96) u107 107),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7035,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4334 u107 107),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1470 u61 61),(R (R (R Z5102 u84 84) u93 93) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u48 Z2255 48),Z6581,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3384,(R Z7225 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z704 u94 94),Z4571,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1752,(R Z5236 u96 96),Z1752,Z1752⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6805,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3614,(R (R Z7421 u16 16) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,Z7597,(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z4839 u76 76),Z986,Z986⟩,⟨Z1930,(R (R Z5516 u93 93) u96 96),Z1930,Z1930⟩,⟨(R u117 Z2761 117),(R Z6917 u16 16),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4116,Z7772,(R u71 Z328 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z4977 u93 93),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2126 121),Z5670,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),(R Z7097 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4399 u93 93),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1564,(R (R Z5125 u84 84) u96 96),Z1564,Z1564⟩,⟨Z2295,(R Z6733 u16 16),Z2295,Z2295⟩,⟨Z3437,Z7273,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z749 71),Z4686,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z5260,Z1788,Z1788⟩,⟨(R u57 Z2522 57),Z6834,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,(R (R Z7452 u16 16) u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R Z7485 u16 16),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R Z5423 u93 93),Z1828,Z1828⟩,⟨Z2596,Z6857,Z2596,Z2596⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3886,Z7634,(R (R Z192 u76 76) u84 84)⟩,⟨Z1098,(R Z4877 u76 76),Z1098,Z1098⟩,⟨(R Z1973 u118 118),(R (R Z5553 u93 93) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2912 120),Z6960,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4181 u84 84),Z7824,(R u71 Z368 71)⟩,⟨(R Z1362 u28 28),Z5015,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2185 u122 122),Z5730,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7157,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z638,(R Z4439 u96 96),Z638,Z638⟩,⟨(R u65 Z1692 65),(R (R Z5159 u84 84) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2354 62),Z6766,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3508,(R Z7322 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7522 u28 28),(R u65 Z32 65)⟩,⟨(R u90 Z908 90),(R Z4778 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1849,Z5448,Z1849,Z1849⟩,⟨Z2655,Z6878,Z2655,Z2655⟩⟩,⟨⟨Z269,(R Z4004 u76 76),Z7727,Z269⟩,⟨(R u7 Z1137 7),(R Z4916 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z5598 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4231,(R Z7852 u116 116),(R u65 Z430 65)⟩,⟨Z1388,(R Z5067 u84 84),Z1388,Z1388⟩,⟨(R u48 Z2243 48),(R Z5805 u107 107),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3352,(R (R Z7192 u16 16) u28 28),Z3352,Z3352⟩⟩,⟨⟨Z680,Z4506,Z680,Z680⟩,⟨Z1735,Z5217,Z1735,Z1735⟩,⟨Z2401,(R Z6789 u16 16),Z2401,Z2401⟩,⟨Z3572,(R Z7403 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,Z7579,(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R Z4820 u76 76) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),(R Z5476 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2676,Z6896,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z315 7),(R Z4071 u96 96),(R Z7750 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z4956,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,(R Z5627 u96 96),Z2069,Z2069⟩,⟨(R u57 Z3021 57),(R Z7069 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4362,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1504 62),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u48 Z2259 48),(R Z6716 u16 16),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4592 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5241 u96 96),Z1756,Z1756⟩,⟨(R u48 Z2455 48),Z6809,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3618,(R Z7436 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,Z7601,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u28 28),(R Z4844 u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1943,(R Z5524 u93 93),Z1943,Z1943⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6923,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4132 u84 84),(R Z7780 u116 116),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4982 u96 96) u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2145,(R Z5678 u107 107),Z2145,Z2145⟩,⟨Z3107,(R Z7126 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z550,(R Z4413 u93 93),Z550,Z550⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5130 u84 84),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2319 u61 61),Z6739,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3445,Z7278,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z4704,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1794,Z5269,Z1794,Z1794⟩,⟨(R u121 Z2542 121),(R Z6839 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R Z7457 u16 16),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7491 u28 28),(R u65 Z19 65)⟩,⟨Z859,(R (R (R Z4759 u76 76) u84 84) u107 107),Z859,Z859⟩,⟨Z1832,(R Z5431 u96 96),Z1832,Z1832⟩,⟨(R (R Z2611 u118 118) u122 122),Z6864,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u76 76),Z7653,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z4892 u76 76),Z1103,Z1103⟩,⟨Z1977,(R Z5561 u93 93),Z1977,Z1977⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6968,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z387,Z4195,(R Z7828 u116 116),Z387⟩,⟨(R Z1366 u28 28),(R Z5024 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2191,(R Z5756 u107 107),Z2191,Z2191⟩,⟨Z3318,(R Z7165 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z650 u93 93),(R Z4451 u96 96),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5170 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6770,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3519,Z7329,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7537 u116 116),(R u1 Z36 1)⟩,⟨Z922,(R Z4801 u76 76),Z922,Z922⟩,⟨Z1857,(R Z5455 u107 107),Z1857,Z1857⟩,⟨Z2659,Z6884,Z2659,Z2659⟩⟩,⟨⟨Z291,(R Z4026 u76 76),(R Z7733 u28 28),Z291⟩,⟨(R u7 Z1145 7),(R Z4924 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5603 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7007 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z441,(R Z4313 u93 93),Z441,Z441⟩,⟨Z1392,(R Z5090 u84 84),Z1392,Z1392⟩,⟨(R u48 Z2247 48),Z6029,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3359,(R Z7197 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z689,Z4534,Z689,Z689⟩,⟨Z1740,(R Z5224 u93 93),Z1740,Z1740⟩,⟨(R u48 Z2405 48),Z6793,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3579,(R (R Z7409 u16 16) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7589 u28 28),(R u65 Z68 65)⟩,⟨Z971,(R (R Z4827 u76 76) u96 96),Z971,Z971⟩,⟨(R u117 Z1903 117),Z5486,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2686,Z6900,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z319 71),Z4082,(R Z7755 u28 28),(R u71 Z319 71)⟩,⟨Z1193,Z4964,Z1193,Z1193⟩,⟨Z2083,(R Z5645 u96 96),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7074 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z503,(R Z4377 u93 93),Z503,Z503⟩,⟨(R u62 Z1516 62),(R (R Z5113 u84 84) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2266,Z6720,Z2266,Z2266⟩,⟨Z3420,Z7258,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z733 71),(R Z4614 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,Z5248,Z1760,Z1760⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),Z6815,(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3633,(R (R Z7442 u16 16) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z159,Z3873,Z7613,Z159⟩,⟨(R Z1046 u53 53),(R Z4853 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1949,(R Z5532 u93 93),Z1949,Z1949⟩,⟨(R u62 Z2792 62),(R Z6934 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4139 u84 84) u96 96),(R Z7789 u116 116),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z4989 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2160,Z5696,Z2160,Z2160⟩,⟨(R Z3120 u122 122),(R (R Z7135 u28 28) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4422 u96 96),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5138 u84 84),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2326,Z6744,Z2326,Z2326⟩,⟨Z3452,(R Z7290 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z811,(R (R Z4738 u76 76) u96 96),Z811,Z811⟩,⟨(R Z1816 u107 107),(R Z5280 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6843 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3668,(R Z7464 u16 16),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R (R Z7472 u16 16) u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z4743 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,Z5298,Z1821,Z1821⟩,⟨Z2576,Z6849,Z2576,Z2576⟩⟩,⟨⟨Z165,Z3878,(R Z7625 u116 116),Z165⟩,⟨(R Z1070 u93 93),(R Z4862 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1955,(R Z5540 u93 93),Z1955,Z1955⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6941 u16 16),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4150 u84 84),Z7799,(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5000,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2169,Z5712,Z2169,Z2169⟩,⟨(R u62 Z3193 62),Z7147,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z620,(R Z4428 u96 96),Z620,Z620⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5146 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2342 u125 125),(R Z6754 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3491,(R Z7300 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,Z7508,(R u65 Z24 65)⟩,⟨Z883,(R (R Z4770 u76 76) u93 93),Z883,Z883⟩,⟨Z1837,(R Z5437 u96 96),Z1837,Z1837⟩,⟨Z2623,Z6869,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3992 u76 76),(R Z7693 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z4908 u84 84) u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5587 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2933 57),Z6979,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4206,(R Z7838 u116 116),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z5059 u84 84) u93 93),Z1373,Z1373⟩,⟨Z2200,Z5774,Z2200,Z2200⟩,⟨Z3326,Z7175,Z3326,Z3326⟩⟩,⟨⟨(R Z673 u16 16),Z4474,(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1712,(R Z5209 u96 96),Z1712,Z1712⟩,⟨(R u126 Z2380 126),(R Z6780 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,(R (R Z7360 u28 28) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R Z7562 u116 116),(R u1 Z41 1)⟩,⟨Z941,(R Z4808 u76 76),Z941,Z941⟩,⟨(R Z1867 u116 116),(R Z5464 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2664 u116 116),Z6889,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z296,(R Z4050 u84 84),(R Z7738 u28 28),Z296⟩,⟨(R u71 Z1161 71),Z4931,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z5612 u96 96),Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7026,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z472 90),Z4322,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1450,(R Z5096 u84 84),Z1450,Z1450⟩,⟨Z2252,(R Z6325 u16 16),Z2252,Z2252⟩,⟨Z3378,Z7216,Z3378,Z3378⟩⟩,⟨⟨(R Z701 u94 94),Z4559,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1749,(R Z5230 u93 93),Z1749,Z1749⟩,⟨(R u63 Z2413 63),Z6801,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3596,(R Z7416 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R Z7594 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R Z4833 u76 76) u96 96),Z980,Z980⟩,⟨Z1925,(R (R (R Z5512 u93 93) u96 96) u107 107),Z1925,Z1925⟩,⟨(R Z2692 u56 56),Z6912,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4102,(R (R Z7766 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),(R (R Z4970 u93 93) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2115 121),Z5661,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z7079 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z531,(R (R Z4388 u93 93) u107 107),Z531,Z531⟩,⟨(R u63 Z1560 63),(R (R Z5119 u84 84) u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6729 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3428,Z7266,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4674,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5256,Z1765,Z1765⟩,⟨(R u57 Z2515 57),Z6826,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R (R Z7449 u16 16) u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R (R Z7481 u16 16) u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4751 u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5420 u93 93),Z1825,Z1825⟩,⟨Z2584,Z6853,Z2584,Z2584⟩⟩,⟨⟨(R Z189 u76 76),Z3882,(R Z7630 u116 116),(R Z189 u76 76)⟩,⟨Z1082,(R (R Z4870 u76 76) u107 107),Z1082,Z1082⟩,⟨Z1965,(R Z5546 u93 93),Z1965,Z1965⟩,⟨(R u120 Z2858 120),Z6955,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4168 u84 84),(R Z7813 u116 116),(R u71 Z365 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5010,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2177,(R Z5723 u107 107),Z2177,Z2177⟩,⟨(R u63 Z3231 63),Z7154,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z626,(R (R Z4435 u96 96) u107 107),Z626,Z626⟩,⟨(R u1 Z1666 1),(R Z5152 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2347 u125 125),Z6760,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R (R Z7305 u16 16) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7518,(R u65 Z29 65)⟩,⟨Z897,(R Z4774 u76 76),Z897,Z897⟩,⟨Z1845,Z5444,Z1845,Z1845⟩,⟨Z2637,Z6875,Z2637,Z2637⟩⟩,⟨⟨Z262,(R (R Z3998 u76 76) u96 96),(R Z7703 u116 116),Z262⟩,⟨Z1129,(R (R Z4912 u84 84) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5592 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6988,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4212,(R Z7848 u116 116),(R u65 Z424 65)⟩,⟨Z1377,(R Z5063 u84 84),Z1377,Z1377⟩,⟨Z2210,(R Z5791 u107 107),Z2210,Z2210⟩,⟨Z3339,(R Z7188 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z677,Z4484,Z677,Z677⟩,⟨Z1729,(R Z5213 u107 107),Z1729,Z1729⟩,⟨(R u126 Z2393 126),(R Z6785 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R Z7393 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7572,(R u1 Z45 1)⟩,⟨Z958,(R (R Z4816 u76 76) u93 93),Z958,Z958⟩,⟨Z1871,Z5471,Z1871,Z1871⟩,⟨Z2670,Z6893,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z306 7),(R Z4067 u93 93),(R Z7744 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z4953 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),(R (R Z5620 u96 96) u107 107),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3018,(R Z7038 u16 16),Z3018,Z3018⟩⟩,⟨⟨Z484,Z4339,Z484,Z484⟩,⟨(R Z1471 u61 61),(R (R Z5103 u84 84) u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2256,Z6713,Z2256,Z2256⟩,⟨Z3385,Z7243,Z3385,Z3385⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨Z1753,(R Z5237 u96 96),Z1753,Z1753⟩,⟨(R (R Z2451 u112 112) u127 127),Z6806,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3615,(R Z7430 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,Z7598,(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R (R Z4840 u76 76) u107 107),Z989,Z989⟩,⟨Z1931,(R (R Z5519 u93 93) u96 96),Z1931,Z1931⟩,⟨(R u117 Z2764 117),Z6919,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4124 u84 84),(R Z7774 u116 116),(R u71 Z329 71)⟩,⟨Z1235,(R Z4979 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5672 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7100,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4400 u93 93),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),(R Z5127 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2310,Z6735,Z2310,Z2310⟩,⟨Z3439,Z7274,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z751 71),Z4688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,Z5262,Z1789,Z1789⟩,⟨(R u121 Z2535 121),Z6835,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3654,(R Z7453 u16 16),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R (R Z7486 u16 16) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4756 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,(R Z5425 u93 93),Z1829,Z1829⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6858,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3895 u76 76),Z7639,(R (R Z193 u76 76) u84 84)⟩,⟨Z1100,(R Z4878 u76 76),Z1100,Z1100⟩,⟨(R Z1974 u118 118),(R (R Z5554 u93 93) u107 107),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2913 120),(R Z6961 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4182 u84 84),(R Z7825 u116 116),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),Z5019,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2186 u122 122),Z5741,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7158,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4440 u96 96),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5160 u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2356 62),Z6767,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3512,Z7323,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R (R Z7529 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u90 Z910 90),(R Z4782 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1851,Z5449,Z1851,Z1851⟩,⟨Z2656,(R Z6879 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z270,(R Z4006 u76 76),(R Z7728 u116 116),Z270⟩,⟨(R u7 Z1139 7),(R Z4919 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R Z5599 u96 96) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z7002,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4232,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5071 u84 84),Z1389,Z1389⟩,⟨Z2244,(R Z5809 u107 107),Z2244,Z2244⟩,⟨Z3353,(R Z7193 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z682,Z4508,Z682,Z682⟩,⟨Z1736,Z5220,Z1736,Z1736⟩,⟨(R u48 Z2402 48),(R Z6790 u16 16),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3574,(R Z7404 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,Z7584,(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z4821 u76 76) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z5479 u107 107),Z1899,Z1899⟩,⟨Z2680,Z6897,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),(R Z4072 u96 96),(R Z7751 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z4958,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),(R Z5630 u96 96),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3022 57),(R Z7070 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R (R Z4371 u93 93) u96 96),Z493,Z493⟩,⟨(R u62 Z1509 62),(R (R Z5107 u84 84) u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u48 Z2260 48),Z6717,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3412,(R Z7253 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z4598 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5242 u96 96),Z1757,Z1757⟩,⟨(R u48 Z2459 48),Z6811,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3619,(R Z7437 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z7602,Z141⟩,⟨Z1023,(R Z4847 u76 76),Z1023,Z1023⟩,⟨Z1945,(R Z5526 u93 93),Z1945,Z1945⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6926,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4135 u84 84) u93 93),(R Z7785 u116 116),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4983 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2151,Z5682,Z2151,Z2151⟩,⟨Z3116,(R Z7130 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z555,(R Z4414 u93 93),Z555,Z555⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5132 u84 84),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2320 u61 61),Z6741,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3446,Z7283,Z3446,Z3446⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z4733 u76 76) u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1813 u107 107),Z5275,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6840 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3663,(R Z7458 u16 16),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7498,(R u65 Z20 65)⟩,⟨Z864,(R (R Z4760 u76 76) u84 84),Z864,Z864⟩,⟨Z1833,(R Z5432 u96 96),Z1833,Z1833⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6865,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3978 u76 76) u84 84),(R Z7658 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z4896 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5564 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6969 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4197 u93 93),(R Z7830 u116 116),(R u1 Z389 1)⟩,⟨Z1368,Z5030,Z1368,Z1368⟩,⟨Z2193,(R Z5759 u107 107),Z2193,Z2193⟩,⟨Z3319,(R Z7168 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),(R Z4452 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1701 65),(R Z5178 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6773,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3521,Z7332,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,Z7548,(R u1 Z37 1)⟩,⟨Z924,(R Z4803 u76 76),Z924,Z924⟩,⟨Z1859,Z5456,Z1859,Z1859⟩,⟨(R Z2660 u116 116),Z6885,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z292,(R Z4030 u76 76),(R Z7734 u28 28),Z292⟩,⟨(R u7 Z1146 7),Z4925,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5606 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7016,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z453,(R Z4315 u93 93),Z453,Z453⟩,⟨Z1393,(R Z5091 u84 84),Z1393,Z1393⟩,⟨(R u48 Z2248 48),(R Z6041 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3372,(R Z7198 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z691,Z4535,Z691,Z691⟩,⟨Z1741,(R Z5225 u93 93),Z1741,Z1741⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6794,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3589,(R Z7412 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R Z7590 u28 28),(R u65 Z69 65)⟩,⟨Z973,(R (R Z4828 u76 76) u96 96),Z973,Z973⟩,⟨(R u117 Z1905 117),Z5494,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2687 u56 56),Z6905,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4086 u107 107),(R (R Z7757 u28 28) u116 116),(R u71 Z320 71)⟩,⟨Z1196,(R (R Z4966 u93 93) u96 96),Z1196,Z1196⟩,⟨(R u57 Z2086 57),Z5653,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7075 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R Z4379 u93 93),Z514,Z514⟩,⟨(R u62 Z1520 62),(R (R Z5115 u84 84) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2282,Z6723,Z2282,Z2282⟩,⟨Z3422,Z7260,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),Z4627,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,(R Z5249 u107 107),Z1761,Z1761⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z6816 u116 116),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3635,(R (R Z7444 u16 16) u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,Z3874,Z7614,Z161⟩,⟨(R Z1049 u53 53),(R Z4854 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1950,(R (R Z5533 u93 93) u107 107),Z1950,Z1950⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6937 u16 16),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4140 u84 84) u96 96),Z7791,(R u7 Z338 7)⟩,⟨(R u90 Z1316 90),Z4991,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2161,Z5700,Z2161,Z2161⟩,⟨(R (R Z3121 u116 116) u122 122),Z7140,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4423 u96 96),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5139 u84 84) u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2330,(R Z6746 u116 116),Z2330,Z2330⟩,⟨Z3454,(R Z7294 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R Z4739 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R Z5283 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6844 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3670,(R Z7465 u16 16),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7475 u16 16),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4745 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z5301,Z1822,Z1822⟩,⟨Z2579,Z6850,Z2579,Z2579⟩⟩,⟨⟨Z166,Z3879,Z7626,Z166⟩,⟨Z1076,(R Z4863 u76 76),Z1076,Z1076⟩,⟨Z1957,(R (R Z5542 u93 93) u107 107),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6942 u16 16),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4151 u84 84),(R Z7801 u116 116),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5002,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2171,Z5715,Z2171,Z2171⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7148,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z621,(R Z4430 u96 96),Z621,Z621⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5148 u84 84) u107 107),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2344 u125 125),Z6755,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3498,(R Z7302 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7510 u116 116),(R u65 Z25 65)⟩,⟨Z887,(R (R Z4771 u76 76) u96 96),Z887,Z887⟩,⟨Z1838,(R Z5438 u96 96),Z1838,Z1838⟩,⟨Z2632,Z6870,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3994 u76 76) u93 93),(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4909 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z5588 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),(R Z6980 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4208,Z7843,(R u65 Z418 65)⟩,⟨Z1374,(R (R Z5060 u84 84) u96 96),Z1374,Z1374⟩,⟨Z2204,Z5777,Z2204,Z2204⟩,⟨Z3328,Z7176,Z3328,Z3328⟩⟩,⟨⟨(R Z674 u16 16),(R Z4478 u107 107),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1723,Z5210,Z1723,Z1723⟩,⟨(R u126 Z2382 126),(R Z6782 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3533,Z7364,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R Z7566 u116 116),(R u1 Z42 1)⟩,⟨Z942,(R (R (R Z4813 u76 76) u93 93) u96 96),Z942,Z942⟩,⟨(R Z1868 u116 116),Z5465,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2665,Z6890,Z2665,Z2665⟩⟩,⟨⟨Z297,(R Z4052 u84 84),(R (R Z7739 u28 28) u116 116),Z297⟩,⟨(R u71 Z1163 71),Z4932,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2041 48),(R Z5615 u96 96),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7031,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z473,Z4324,Z473,Z473⟩,⟨Z1461,(R Z5097 u84 84),Z1461,Z1461⟩,⟨(R u48 Z2253 48),(R Z6409 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z702 u94 94),Z4567,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1750,(R Z5233 u93 93),Z1750,Z1750⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6803,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3611,(R Z7419 u16 16),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z4836 u76 76) u96 96),Z982,Z982⟩,⟨Z1927,(R (R Z5513 u93 93) u96 96),Z1927,Z1927⟩,⟨(R u117 Z2757 117),Z6914,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4103,Z7769,(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z4971 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),(R Z5663 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7080 u16 16) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4391 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1562 63),(R (R Z5121 u84 84) u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6731,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3430,Z7267,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),Z4675,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z5258,Z1773,Z1773⟩,⟨(R u57 Z2516 57),(R Z6829 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3647,(R (R Z7450 u16 16) u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R Z7483 u16 16),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z4753 u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5421 u93 93),Z1826,Z1826⟩,⟨Z2585,(R Z6854 u116 116),Z2585,Z2585⟩⟩,⟨⟨(R Z190 u84 84),Z3883,Z7631,(R Z190 u84 84)⟩,⟨Z1088,(R (R Z4871 u76 76) u107 107),Z1088,Z1088⟩,⟨Z1968,(R Z5549 u93 93),Z1968,Z1968⟩,⟨(R u117 Z2863 117),(R Z6957 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4170 u84 84),Z7819,(R u71 Z366 71)⟩,⟨Z1341,(R Z5012 u107 107),Z1341,Z1341⟩,⟨Z2180,Z5726,Z2180,Z2180⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7155,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4436 u96 96) u107 107),Z629,Z629⟩,⟨(R u1 Z1672 1),(R Z5155 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2348,Z6761,Z2348,Z2348⟩,⟨Z3505,(R Z7306 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7520 u116 116),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R (R Z4775 u76 76) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1846,(R Z5445 u107 107),Z1846,Z1846⟩,⟨Z2651,(R Z6876 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z267,(R (R Z3999 u76 76) u96 96),Z7713,Z267⟩,⟨(R u7 Z1132 7),(R Z4913 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5593 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6990 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4215,(R Z7849 u116 116),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5064 u84 84) u107 107),Z1381,Z1381⟩,⟨Z2212,(R Z5794 u107 107),Z2212,Z2212⟩,⟨Z3341,(R Z7189 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R Z678 u16 16),Z4494,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1732,Z5214,Z1732,Z1732⟩,⟨(R u126 Z2394 126),(R Z6786 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3551,(R Z7398 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,Z7575,(R u65 Z62 65)⟩,⟨Z961,(R (R (R Z4817 u76 76) u93 93) u107 107),Z961,Z961⟩,⟨Z1893,(R Z5473 u107 107),Z1893,Z1893⟩,⟨Z2674,Z6894,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z308 7),(R Z4068 u93 93),(R (R Z7746 u28 28) u116 116),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z4954,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2062 120),(R (R Z5623 u96 96) u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7044,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4340,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1472 u61 61),(R (R Z5104 u84 84) u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2257,Z6714,Z2257,Z2257⟩,⟨Z3386,(R Z7246 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4590 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R (R Z5238 u96 96) u107 107),Z1754,Z1754⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6807,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3616,(R Z7431 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,Z7599,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R Z4841 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1936,(R Z5522 u93 93),Z1936,Z1936⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6920,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4130 u84 84),Z7777,(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z4980 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u107 107),(R Z5674 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7105 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4403 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1571 63),(R Z5128 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2316 u61 61),Z6737,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4702,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1790,Z5263,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6837 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3656,(R Z7455 u16 16),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R (R Z7488 u16 16) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z4757 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z5426 u93 93),Z1830,Z1830⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6859,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z194,(R Z3939 u107 107),(R Z7641 u116 116),Z194⟩,⟨Z1101,(R Z4881 u76 76),Z1101,Z1101⟩,⟨(R Z1975 u118 118),(R (R Z5557 u93 93) u107 107),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2914 120),Z6962,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4184 u84 84),Z7826,(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z5021 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2187 u122 122),Z5745,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7161 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z647,(R Z4447 u96 96),Z647,Z647⟩,⟨(R u65 Z1695 65),(R (R Z5163 u84 84) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2358 62),Z6768,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3515,Z7325,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7534,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z4799 u76 76) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1853,Z5452,Z1853,Z1853⟩,⟨Z2657,(R Z6881 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z289,(R Z4010 u76 76),Z7729,Z289⟩,⟨(R u7 Z1141 7),Z4922,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R Z5600 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7003,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z436,Z4235,Z436,Z436⟩,⟨Z1390,(R (R Z5088 u84 84) u93 93),Z1390,Z1390⟩,⟨Z2245,Z5823,Z2245,Z2245⟩,⟨Z3355,(R Z7194 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z683,Z4523,Z683,Z683⟩,⟨Z1738,(R (R Z5222 u93 93) u96 96),Z1738,Z1738⟩,⟨(R u48 Z2403 48),(R (R Z6791 u16 16) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3575,(R Z7407 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R Z7586 u116 116),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R (R Z4824 u76 76) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1900 117),Z5482,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2681,Z6898,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),Z4074,(R (R Z7752 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z1182,Z4960,Z1182,Z1182⟩,⟨(R u120 Z2075 120),(R Z5638 u96 96),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7072 u16 16) u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z499,(R (R Z4372 u93 93) u96 96),Z499,Z499⟩,⟨(R u62 Z1510 62),(R (R Z5109 u84 84) u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u48 Z2261 48),Z6718,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3413,(R Z7254 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4602 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R Z5245 u96 96),Z1758,Z1758⟩,⟨(R (R u48 Z2475 48) u64 64),Z6813,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3620,(R Z7439 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z156,Z3866,(R Z7603 u116 116),Z156⟩,⟨Z1028,(R Z4849 u76 76),Z1028,Z1028⟩,⟨Z1946,(R Z5527 u93 93),Z1946,Z1946⟩,⟨(R u62 Z2789 62),Z6929,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z334,(R (R Z4136 u84 84) u93 93),Z7787,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4985 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2157,Z5685,Z2157,Z2157⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7133 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z561,(R Z4415 u93 93),Z561,Z561⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5133 u84 84),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2321 u61 61),Z6742,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,(R Z7285 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4734 u76 76),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1814,(R Z5277 u107 107),Z1814,Z1814⟩,⟨(R u121 Z2547 121),(R Z6841 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R (R Z7459 u16 16) u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R Z7499 u116 116),(R u65 Z21 65)⟩,⟨Z868,(R (R Z4762 u76 76) u84 84),Z868,Z868⟩,⟨Z1834,(R Z5433 u96 96),Z1834,Z1834⟩,⟨Z2613,Z6866,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3980 u76 76) u84 84),(R Z7683 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z4904 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R Z5572 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6973,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4199 u93 93),Z7831,(R u1 Z392 1)⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨Z2194,Z5762,Z2194,Z2194⟩,⟨Z3321,(R Z7170 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z652,(R Z4462 u96 96),Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z5181 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),Z6774,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3524,(R Z7333 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,Z7557,(R u1 Z38 1)⟩,⟨Z926,(R (R Z4804 u76 76) u107 107),Z926,Z926⟩,⟨Z1862,Z5458,Z1862,Z1862⟩,⟨(R Z2661 u116 116),(R Z6886 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z293,(R Z4031 u76 76),(R Z7735 u28 28),Z293⟩,⟨(R u7 Z1148 7),Z4926,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z5608 u96 96) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7018,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4316 u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5092 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2249 48),Z6057,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3373,(R Z7199 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z693,Z4545,Z693,Z693⟩,⟨Z1743,(R (R Z5226 u93 93) u107 107),Z1743,Z1743⟩,⟨(R u48 Z2408 48),Z6795,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3591,(R (R Z7413 u16 16) u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R Z7591 u28 28),(R u65 Z70 65)⟩,⟨Z974,(R (R (R Z4829 u76 76) u96 96) u107 107),Z974,Z974⟩,⟨(R u117 Z1914 117),(R (R Z5509 u93 93) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2689 u56 56),Z6908,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4088 u107 107),(R Z7759 u28 28),(R u71 Z321 71)⟩,⟨Z1199,(R Z4967 u93 93),Z1199,Z1199⟩,⟨(R u57 Z2089 57),(R Z5654 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7076 u16 16),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,(R Z4380 u93 93),Z515,Z515⟩,⟨Z1553,(R (R Z5116 u84 84) u96 96),Z1553,Z1553⟩,⟨(R (R Z2289 u107 107) u112 112),Z6725,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3424,Z7261,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),Z4631,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1762,Z5250,Z1762,Z1762⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),Z6817,(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3641,(R (R Z7445 u16 16) u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z162,Z3875,Z7615,Z162⟩,⟨(R u117 Z1053 117),(R Z4857 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,(R Z5534 u93 93),Z1951,Z1951⟩,⟨Z2825,(R Z6938 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4142 u84 84),(R Z7792 u116 116),(R u7 Z340 7)⟩,⟨(R u90 Z1317 90),Z4992,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2162,(R Z5708 u107 107),Z2162,Z2162⟩,⟨(R (R Z3123 u116 116) u122 122),Z7141,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z599,(R Z4425 u96 96),Z599,Z599⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5140 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2332,Z6748,Z2332,Z2332⟩,⟨Z3456,(R Z7295 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R Z4740 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5286,Z1818,Z1818⟩,⟨Z2560,(R Z6845 u28 28),Z2560,Z2560⟩,⟨Z3672,(R (R Z7466 u16 16) u116 116),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R Z7476 u16 16),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4746 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,(R (R Z5418 u93 93) u96 96),Z1823,Z1823⟩,⟨Z2581,Z6851,Z2581,Z2581⟩⟩,⟨⟨Z180,Z3880,Z7627,Z180⟩,⟨Z1077,(R Z4866 u76 76),Z1077,Z1077⟩,⟨Z1961,(R Z5543 u93 93),Z1961,Z1961⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z6944 u16 16) u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4154 u84 84) u107 107),Z7808,(R u71 Z363 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5004,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2173,(R Z5717 u107 107),Z2173,Z2173⟩,⟨(R u126 Z3202 126),(R Z7150 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z623,(R Z4431 u96 96),Z623,Z623⟩,⟨Z1659,(R Z5149 u84 84),Z1659,Z1659⟩,⟨(R Z2345 u125 125),Z6757,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3500,(R Z7303 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R Z7512 u28 28),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z4772 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1839,(R Z5441 u96 96),Z1839,Z1839⟩,⟨Z2634,(R Z6872 u116 116),Z2634,Z2634⟩⟩,⟨⟨Z247,(R (R Z3995 u76 76) u93 93),Z7700,Z247⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4910 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z5589 u96 96) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2937 57),Z6981,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4210,(R Z7844 u116 116),(R u65 Z421 65)⟩,⟨Z1375,(R Z5061 u84 84),Z1375,Z1375⟩,⟨Z2207,Z5781,Z2207,Z2207⟩,⟨Z3333,Z7179,Z3333,Z3333⟩⟩,⟨⟨(R Z675 u16 16),(R Z4480 u107 107),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1724,Z5211,Z1724,Z1724⟩,⟨(R u126 Z2384 126),(R (R Z6783 u16 16) u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3545,Z7367,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R Z7568 u28 28),(R u1 Z43 1)⟩,⟨Z943,(R (R Z4814 u76 76) u93 93),Z943,Z943⟩,⟨(R Z1869 u116 116),Z5467,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2668,(R Z6891 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z298,Z4062,(R Z7741 u28 28),Z298⟩,⟨(R u71 Z1165 71),Z4935,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u56 56),(R (R Z5617 u96 96) u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7032 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4330,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1469 u61 61),(R Z5100 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u48 Z2254 48),(R Z6441 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3382,Z7218,Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),Z4570,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1751,(R Z5235 u96 96),Z1751,Z1751⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6804 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3613,(R Z7420 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R Z7596 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R Z4838 u76 76),Z983,Z983⟩,⟨Z1928,(R (R Z5515 u93 93) u96 96),Z1928,Z1928⟩,⟨(R u117 Z2758 117),Z6916,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4114,Z7771,(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),(R Z4973 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2119 121),Z5667,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7096,Z3071,Z3071⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4392 u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1563 63),(R (R Z5122 u84 84) u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6732,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3434,Z7268,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z748 71),Z4676,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z5259 u107 107),Z1787,Z1787⟩,⟨(R u57 Z2521 57),Z6830,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3649,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R (R Z7484 u16 16) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R (R Z5422 u93 93) u107 107),Z1827,Z1827⟩,⟨Z2586,Z6856,Z2586,Z2586⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3885,(R Z7632 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1097,(R (R Z4874 u76 76) u107 107),Z1097,Z1097⟩,⟨(R Z1971 u118 118),(R (R Z5551 u93 93) u107 107),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2864 117),Z6959,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4172 u84 84),Z7823,(R u71 Z367 71)⟩,⟨Z1358,Z5013,Z1358,Z1358⟩,⟨(R Z2183 u122 122),Z5727,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7156 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,(R Z4438 u96 96),Z632,Z632⟩,⟨(R u65 Z1689 65),(R (R Z5157 u84 84) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6762 u116 116),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3506,Z7320,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7521,(R u65 Z31 65)⟩,⟨(R u90 Z907 90),(R Z4776 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1848,Z5446,Z1848,Z1848⟩,⟨Z2652,Z6877,Z2652,Z2652⟩⟩,⟨⟨Z268,(R Z4002 u76 76),Z7714,Z268⟩,⟨(R u7 Z1135 7),(R Z4915 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z5596 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4223,(R Z7851 u116 116),(R u65 Z428 65)⟩,⟨Z1385,(R Z5065 u84 84),Z1385,Z1385⟩,⟨Z2242,(R Z5802 u107 107),Z2242,Z2242⟩,⟨Z3351,(R Z7191 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4495,Z679,Z679⟩,⟨Z1734,Z5216,Z1734,Z1734⟩,⟨(R Z2396 u112 112),(R Z6788 u16 16),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3559,(R Z7400 u16 16),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R Z7578 u28 28),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R Z4818 u76 76) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u53 53),(R Z5475 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2675,Z6895,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z309 7),(R Z4070 u96 96),(R Z7749 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z4955,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),(R Z5626 u96 96),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3020 57),(R Z7066 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4352,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1473 u61 61),(R (R Z5105 u84 84) u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2258,Z6715,Z2258,Z2258⟩,⟨Z3388,(R Z7248 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R Z4591 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R Z5239 u96 96),Z1755,Z1755⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6808 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3617,(R (R Z7434 u16 16) u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,Z7600,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R Z4843 u76 76),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1937,(R (R Z5523 u93 93) u107 107),Z1937,Z1937⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6922 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4131 u84 84),Z7778,(R u71 Z331 71)⟩,⟨(R Z1256 u26 26),(R Z4981 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2136,(R Z5675 u107 107),Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),Z7123,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z548,(R Z4404 u93 93),Z548,Z548⟩,⟨Z1574,(R (R Z5129 u84 84) u107 107),Z1574,Z1574⟩,⟨(R Z2318 u61 61),(R Z6738 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3443,(R Z7276 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4703,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1791,Z5266,Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z6838,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,(R Z7456 u16 16),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7490,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z4758 u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5429 u93 93),Z1831,Z1831⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6861 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3974 u76 76),(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,(R Z4889 u76 76),Z1102,Z1102⟩,⟨(R Z1976 u118 118),(R Z5560 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2924 120),Z6965,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z386,Z4193,Z7827,Z386⟩,⟨(R Z1365 u28 28),(R Z5023 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2188 u122 122),(R Z5755 u107 107),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3317,Z7163,Z3317,Z3317⟩⟩,⟨⟨(R Z649 u93 93),(R Z4448 u96 96),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1698 65),(R Z5166 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6769 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3517,Z7326,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7535,Z35⟩,⟨Z917,(R (R Z4800 u76 76) u96 96),Z917,Z917⟩,⟨Z1855,Z5454,Z1855,Z1855⟩,⟨Z2658,(R Z6883 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z290,(R (R Z4014 u76 76) u107 107),(R Z7732 u116 116),Z290⟩,⟨(R u7 Z1143 7),(R Z4923 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5602 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7006,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4245,Z440,Z440⟩,⟨Z1391,(R (R Z5089 u84 84) u96 96),Z1391,Z1391⟩,⟨Z2246,Z5855,Z2246,Z2246⟩,⟨Z3357,(R Z7195 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z687,Z4532,Z687,Z687⟩,⟨Z1739,(R Z5223 u93 93),Z1739,Z1739⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6792 u16 16),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3577,(R Z7408 u16 16),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R Z7588 u28 28),(R u65 Z67 65)⟩,⟨Z969,(R (R Z4826 u76 76) u96 96),Z969,Z969⟩,⟨Z1902,Z5483,Z1902,Z1902⟩,⟨Z2682,(R Z6899 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z318 71),Z4076,(R Z7753 u28 28),(R u71 Z318 71)⟩,⟨Z1187,Z4961,Z1187,Z1187⟩,⟨(R Z2078 u112 112),(R Z5641 u96 96),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7073 u16 16),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z500,(R Z4376 u93 93),Z500,Z500⟩,⟨(R u62 Z1515 62),(R (R Z5110 u84 84) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2262,Z6719,Z2262,Z2262⟩,⟨Z3415,(R (R Z7255 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4603 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1759,Z5247,Z1759,Z1759⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),Z6814,(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3632,(R Z7440 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z3868,(R Z7610 u116 116),Z158⟩,⟨Z1044,(R (R Z4850 u76 76) u107 107),Z1044,Z1044⟩,⟨Z1948,(R Z5530 u93 93),Z1948,Z1948⟩,⟨(R u62 Z2790 62),Z6931,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4138 u84 84) u96 96),Z7788,(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z4986 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2159,Z5693,Z2159,Z2159⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7134 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4416 u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5136 u84 84),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2323,Z6743,Z2323,Z2323⟩,⟨Z3451,(R Z7288 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4737 u76 76) u93 93),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1815 u107 107),(R Z5279 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2548 121),(R Z6842 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,(R Z7461 u16 16),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z7500,(R u65 Z22 65)⟩,⟨Z871,(R (R Z4763 u76 76) u84 84),Z871,Z871⟩,⟨Z1835,(R (R Z5434 u96 96) u107 107),Z1835,Z1835⟩,⟨Z2619,(R Z6867 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3984 u76 76),(R Z7688 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z4906 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5575 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6975,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4200 u93 93),Z7833,(R u1 Z398 1)⟩,⟨Z1370,Z5034,Z1370,Z1370⟩,⟨Z2196,Z5763,Z2196,Z2196⟩,⟨Z3322,(R Z7172 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z657,(R Z4463 u96 96),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5185 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),(R Z6777 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3525,Z7334,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R Z7559 u116 116),(R u1 Z39 1)⟩,⟨Z938,(R Z4805 u76 76),Z938,Z938⟩,⟨(R Z1865 u116 116),Z5459,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2662 u116 116),Z6887,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z294,(R Z4042 u76 76),(R Z7736 u28 28),Z294⟩,⟨(R u7 Z1149 7),Z4927,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z5609 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7019,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z462,(R Z4319 u96 96),Z462,Z462⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5093 u84 84) u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2250,(R Z6233 u16 16),Z2250,Z2250⟩,⟨Z3375,(R (R Z7200 u16 16) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z696,Z4548,Z696,Z696⟩,⟨Z1744,(R Z5227 u93 93),Z1744,Z1744⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6796 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3593,(R Z7414 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7592 u28 28),(R u65 Z71 65)⟩,⟨Z976,(R (R Z4830 u76 76) u96 96),Z976,Z976⟩,⟨Z1919,(R (R Z5510 u93 93) u96 96),Z1919,Z1919⟩,⟨Z2690,Z6909,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z322 71),Z4091,(R (R Z7761 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),(R Z4968 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2093 57),Z5657,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),(R Z7077 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z517,(R Z4383 u93 93),Z517,Z517⟩,⟨Z1554,(R (R Z5117 u84 84) u96 96),Z1554,Z1554⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6726,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3425,Z7262,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),Z4632,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1763,Z5252,Z1763,Z1763⟩,⟨Z2507,Z6818,Z2507,Z2507⟩,⟨Z3642,(R (R Z7446 u16 16) u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z163,Z3876,(R Z7616 u116 116),Z163⟩,⟨(R u117 Z1056 117),(R (R Z4859 u76 76) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,(R Z5536 u93 93),Z1952,Z1952⟩,⟨(R u63 Z2842 63),(R Z6939 u16 16),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4144 u84 84),(R Z7794 u116 116),(R u7 Z341 7)⟩,⟨(R u90 Z1322 90),(R Z4993 u107 107),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2164,Z5709,Z2164,Z2164⟩,⟨(R u62 Z3191 62),Z7145,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z609,(R Z4426 u96 96),Z609,Z609⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5142 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2336,(R Z6749 u16 16),Z2336,Z2336⟩,⟨Z3458,(R Z7298 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z821 1),(R Z4741 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1819,Z5287,Z1819,Z1819⟩,⟨Z2572,(R (R Z6846 u28 28) u116 116),Z2572,Z2572⟩,⟨Z3674,(R Z7469 u16 16),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36865 ok36865)
