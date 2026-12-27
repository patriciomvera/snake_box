import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s38266 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704900767711243) (lf 891813892295540772) (lf 90117)) (node (lf 6375858207) (lf 8486421093999130017820) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231119024) (lf 9150566957436944203852) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181459523) (lf 7453223270889304653832) (lf 7181459523) (lf 7181459523))) (node (node (lf 7379382255801213173892) (lf 1117004865827602439) (lf 1071961177267748926) (lf 7379382255801213173892)) (node (lf 125906229436579) (lf 918828890439909420) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 1080983764853407834) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 6272586616372495335436) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 1117024657037197323) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577765) (lf 8486457135990288580660) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174932173) (lf 1103503963892465676) (lf 16174932173) (lf 16174932173)) (node (lf 2007277) (lf 7305703368091958116372) (lf 2007277) (lf 2007277))) (node (node (lf 10268893333) (lf 8043735262827291246616) (lf 10268893333) (lf 10268893333)) (node (lf 1098979476296204436) (lf 8412724209487914467392) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711950489) (lf 134703329247300) (lf 16711950489) (lf 16711950489)) (node (lf 3260711) (lf 7453367393773962166294) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 1008900880973791243) (lf 882806693175001126) (lf 1597573)) (node (lf 53328528777241) (lf 8412724189696705167388) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 792708308187611144) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552868493) (lf 116557293273172) (lf 7453376422963449479230) (lf 112711552868493)) (node (lf 1368227) (lf 8486511174787770613804) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 123153758896224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235982) (lf 747674510937079820) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46732801155093) (lf 6641602569237720039448) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 9150593965840568942644) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069697294480) (lf 1103489670912180246) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3162371) (lf 909808495569223700) (lf 3162371) (lf 3162371))) (node (node (lf 12416393353) (lf 8486511163792654336024) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 1116998269160849472) (lf 12953526425) (lf 12953526425)) (node (lf 999919527894007962) (lf 1103503967784779846) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309887) (lf 828752501724708890) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 900825487650652224) (lf 8781559997477323096102) (lf 2483200005)) (node (lf 123708011454617) (lf 9150666010240467468316) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311491) (lf 9150593983432754987092) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 1026943869403299936) (lf 1071965570348154950) (lf 647199)) (node (lf 828759099600830600) (lf 7379562419573154644020) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980293) (lf 1080990362862747750) (lf 13758980293) (lf 13758980293)) (node (lf 16175177905) (lf 891789699013197836) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516071190661) (lf 8264952076524132401176) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446959) (lf 7527172407557188288576) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734747664404) (lf 1103490771094913056) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178765) (lf 6493992586751244533782) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1116976278928293912) (lf 1286173) (lf 1286173)) (node (lf 1556634) (lf 8855419050058031251528) (lf 1556634) (lf 1556634)) (node (lf 69825364451407) (lf 8190984947447971807240) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342667) (lf 738678306798600224) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 1008916274136809479) (lf 8781541985277836836906) (lf 188423)) (node (lf 11476983971) (lf 8043645201829859950636) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 1117009264277127252) (lf 56629748359235) (lf 56629748359235)) (node (lf 13282196226605860044900) (lf 7305577262904345001996) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2214731789) (lf 1080989262411497483) (lf 2214731789) (lf 2214731789)) (node (lf 11745452195) (lf 8486403092794760036404) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 1103489669972656136) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 7453178241490100633620) (lf 2007253) (lf 2007253))) (node (node (lf 1252013892092182534) (lf 7527172385566955733016) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 132504104607917) (lf 918839885556187200) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843413) (lf 1103492970520854566) (lf 1843413) (lf 1843413)) (node (lf 3277079) (lf 765694407004733462) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 810733701947621404) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 675614717875765256) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1071957877122252832) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 1026906486007955484) (lf 8191246171619522560036) (lf 286727)) (node (lf 14966595743) (lf 8043735265026314502172) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1008918473831350348) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 7231871349203642138632) (lf 15369789635) (lf 15369789635))) (node (node (lf 614411) (lf 112158642372619) (lf 107764488405060) (lf 614411)) (node (lf 12148056197) (lf 8486457131592242069548) (lf 12148056197) (lf 12148056197)) (node (lf 13490512069) (lf 1080983765792981082) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574827) (lf 6051252709085342334988) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812127763) (lf 6346382606463792283672) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693907620) (lf 954862085505450036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174915785) (lf 1103473178103300116) (lf 16174915785) (lf 16174915785)) (node (lf 69826438225983) (lf 891813891221798932) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 954846691000483864) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416508055) (lf 9150593972437638709312) (lf 12416508055) (lf 12416508055)) (node (lf 52232909840411) (lf 16443179112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7453376400973216923670) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 94566456066055) (lf 101166210678822) (lf 1335443)) (node (lf 53330676293657) (lf 9150593952646429409308) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128323) (lf 1117004866230616140) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820014244) (lf 999900281473581064) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112711552966797) (lf 1008926169741606923) (lf 7453376426261984362564) (lf 112711552966797)) (node (lf 1892519) (lf 1008900882987483180) (lf 1892519) (lf 1892519)) (node (lf 120410416439491) (lf 8855473108646722584676) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 7453277316283856453644) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83417800140907063963435012) (lf 7822194189957278826520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 8855464075059188760628) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 134700241584150) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 828747003898052630) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 1008889887871205400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 9150503904843137646664) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 134705073422430) (lf 14832853149) (lf 14832853149)) (node (lf 3195205) (lf 7453250302382673575962) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 1008911878707740736) (lf 7453277332776530870314) (lf 10000343173)) (node (lf 8265006124671624773784) (lf 7527082324569524437036) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125908377215173) (lf 8855464092651374805076) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857387475110) (lf 999873891047030792) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1302673) (lf 123154362876000) (lf 1302673) (lf 1302673)) (node (lf 101166882275464) (lf 8265006135112823734324) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713566560397) (lf 136347898544234) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 8781559983183671934988) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 8855247886883911794712) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446929) (lf 8412616123096857378880) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832804037) (lf 1103475378200330276) (lf 14832804037) (lf 14832804037)) (node (lf 3293453) (lf 8781388851895389683734) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 7822194192156302082076) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 8486511190180933402696) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 828743704423596040) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162467) (lf 747685506053357600) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1237127) (lf 109960223342664) (lf 891813893100847152) (lf 1237127)) (node (lf 1351717) (lf 7527172396562072010796) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 8855446081551400173658) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196226605860028488) (lf 8781316788803793485836) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3288604689) (lf 125353386295396) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 900818889976905780) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 134699302060040) (lf 1695947) (lf 1695947)) (node (lf 8523800679) (lf 7305631310497920057364) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671562903) (lf 8412616101106624823320) (lf 10671562903) (lf 10671562903)) (node (lf 16174686353) (lf 8486457142587358347328) (lf 16174686353) (lf 16174686353)) (node (lf 1843401) (lf 134702523826218) (lf 1843401) (lf 1843401)) (node (lf 3195163) (lf 7305703369191469744150) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 7379562406379015110684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738289045536) (lf 109959619362888) (lf 35738289045536) (lf 35738289045536)) (node (lf 141302345490593) (lf 6125039683181291503624) (lf 141302345490593) (lf 141302345490593)) (node (lf 116557292929035) (lf 8191237162221244547104) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 548875) (lf 1080949679992307723) (lf 828755801064947750) (lf 548875)) (node (lf 12819095703) (lf 8855392004271011168284) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1026932872340865100) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 6494019600652427411464) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 42334217805837) (lf 1026937269984591883) (lf 108864000032838) (lf 42334217805837)) (node (lf 125906229502117) (lf 8265123224305089069100) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 8855464099248444571744) (lf 1646789) (lf 1646789)) (node (lf 69826438324327) (lf 7453205258689818394636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 7822122132363240767512) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 981883681927544884) (lf 1433647) (lf 1433647)) (node (lf 16174915729) (lf 1103490770289606676) (lf 16174915729) (lf 16174915729)) (node (lf 69826371108926) (lf 1071957876316946452) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 101715631349909) (lf 8265123213309972791320) (lf 101715631349909) (lf 101715631349909)) (node (lf 12349390998) (lf 8855464081656258527296) (lf 12349390998) (lf 12349390998)) (node (lf 50033282596890) (lf 1103503967247908926) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178801) (lf 8191264178321450680342) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 1008905281637974068) (lf 7453367402570055188518) (lf 1089541)) (node (lf 88521357631641) (lf 8855464061865049227292) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042054213) (lf 981901274113589332) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 7305766411889671651336) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828892453732493) (lf 119853881704459) (lf 909834883848290372) (lf 918828892453732493)) (node (lf 11208532105) (lf 1026915281496997932) (lf 11208532105) (lf 11208532105)) (node (lf 119860459299010) (lf 1117018059967381604) (lf 119860459299010) (lf 119860459299010)) (node (lf 7584202856) (lf 101164465848332) (lf 7584202856) (lf 7584202856))) (node (node (lf 99516071190675) (lf 8855211858086892765208) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 9150620987438333214772) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 1103489671180615706) (lf 1794259) (lf 1794259)) (node (lf 3318163) (lf 6493974572352735019030) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 1026904286380720152) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 8486457146985404858440) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 5682227753418909384712) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 891813891624452122) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 1080969471201902603) (lf 1071957877793341482) (lf 11074117765)) (node (lf 1335331) (lf 8412526040109193527340) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 8855473099850629562452) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498697) (lf 5903624713299868942348) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433735) (lf 1117015860944044039) (lf 1433735) (lf 1433735)) (node (lf 58826892337187) (lf 8855301945472603127860) (lf 58826892337187) (lf 58826892337187)) (node (lf 13758931085) (lf 1103464381204840456) (lf 13758931085) (lf 13758931085)) (node (lf 679987) (lf 6272568606372032331796) (lf 679987) (lf 679987))) (node (node (lf 7822122132367603810436) (lf 7822284261949826400280) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 9150485886046581620800) (lf 11879702701) (lf 11879702701)) (node (lf 1728711) (lf 1103490771363348516) (lf 1728711) (lf 1728711)) (node (lf 3260687) (lf 7453232285785140805654) (lf 3260687) (lf 3260687))) (node (node (lf 17594132365324) (lf 9150359765465805717532) (lf 17594132365324) (lf 17594132365324)) (node (lf 1432213954964602910) (lf 1008916276150272072) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 14967070879) (lf 8191020976244990836744) (lf 14967070879) (lf 14967070879)) (node (lf 3342697) (lf 7305703374689027883040) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 954875280248963148) (lf 7305793455477668479024) (lf 9739988966106397196292)) (node (lf 10773132750418740527108) (lf 8486403088396713525292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486189767) (lf 1026940568922259546) (lf 127007486189767) (lf 127007486189767)) (node (lf 60480320782378) (lf 6272568601973985820684) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1187981) (lf 1117019160485757030) (lf 1187981) (lf 1187981)) (node (lf 26391299309580) (lf 8412634130898297126964) (lf 26391299309580) (lf 26391299309580)) (node (lf 13893198023) (lf 1103466580496564236) (lf 13893198023) (lf 13893198023)) (node (lf 8121139304) (lf 7453223277486374420500) (lf 8121139304) (lf 8121139304))) (node (node (lf 1302679) (lf 9150485864056349065240) (lf 1302679) (lf 1302679)) (node (lf 1482805) (lf 954868682575216704) (lf 1482805) (lf 1482805)) (node (lf 1646745) (lf 134702523875376) (lf 1646745) (lf 1646745)) (node (lf 3211553) (lf 855785094336987158) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 8855301932278463594524) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 8265096220299510841420) (lf 141300197744825) (lf 141300197744825)) (node (lf 2105569) (lf 7010483398720960593928) (lf 2105569) (lf 2105569)) (node (lf 1008889888475185176) (lf 8781541979780278698016) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742494416699399) (lf 7305703377987562766374) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 8412697168098940895260) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 1035940071595622476) (lf 13624729795) (lf 13624729795)) (node (lf 57181383442468) (lf 765686710423339016) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 81000834017453136398098442) (lf 1080980466318344203) (lf 1071967774337515594) (lf 81000834017453136398098442)) (node (lf 1324083581831888902) (lf 8855419034664868462636) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1663051) (lf 9150621011627589025888) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 7453223273088327909388) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004465171) (lf 702645111867277336) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 8412724202890844700724) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069697327304) (lf 1103472078725873686) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 17248952545) (lf 8191246162823429537812) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416393365) (lf 8855419023669752184856) (lf 12416393365) (lf 12416393365)) (node (lf 1515701) (lf 1035933475868033088) (lf 1515701) (lf 1515701)) (node (lf 999920078253867210) (lf 1103503967650562116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309873) (lf 1071939182069088278) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 98963160465419) (lf 891803992664358950) (lf 4630585349)) (node (lf 106113677893785) (lf 1035913684658733084) (lf 106113677893785) (lf 106113677893785)) (node (lf 97926681079912863791333380) (lf 8412724220483030745172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 4058752127208773959718) (lf 8191237149027105013768) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 647185) (lf 1117012563415990362) (lf 909835983359918150) (lf 647185)) (node (lf 12416589989) (lf 94566456573996) (lf 12416589989) (lf 12416589989)) (node (lf 5167988804) (lf 1117018060370149476) (lf 5167988804) (lf 5167988804)) (node (lf 16175194349) (lf 7305793435686459179020) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 7379508360984463310872) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 98964503085108) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1103473178908606496) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 7453205264187376533526) (lf 3227913) (lf 3227913))) (node (node (lf 10671579283) (lf 1080947480969691160) (lf 10671579283) (lf 10671579283)) (node (lf 16711688377) (lf 954873080621727816) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034767) (lf 828739306377019400) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342663) (lf 909811794104107034) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 105561572507659) (lf 7453367404769078444074) (lf 13221798021)) (node (lf 3422871587) (lf 810742499382820908) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 1117009263874359380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 6493920523659648335884) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695919) (lf 123153758814219) (lf 1695919) (lf 1695919)) (node (lf 10994736873683535806474) (lf 7822320306140008218676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854107422429315212) (lf 1103475376321282056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 7453160227091591118868) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309060) (lf 864774698452910104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 8412634137495366893632) (lf 132504104607919) (lf 132504104607919)) (node (lf 1630359) (lf 1103478676869480486) (lf 1630359) (lf 1630359)) (node (lf 3227925) (lf 828755799991205910) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 8043591149838238384156) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 9150611991234194735176) (lf 12953575599) (lf 12953575599)) (node (lf 6510329888) (lf 828744803935240200) (lf 6510329888) (lf 6510329888)) (node (lf 3309935) (lf 891813892027105312) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143287027277830) (lf 1026932874287022156) (lf 891809490222497840) (lf 9740205143287027277830)) (node (lf 12148056227) (lf 8412634126500250615852) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 1035947768177016922) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177933) (lf 7305586270103599759372) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 131948912394251) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 918833288486420532) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 134702523580428) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461496) (lf 747678908983590932) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 18143619768329) (lf 8265060162915189489688) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557064724) (lf 981890278997311552) (lf 3557064724) (lf 3557064724)) (node (lf 15101239449) (lf 1103492971191943216) (lf 15101239449) (lf 15101239449)) (node (lf 3227941) (lf 101165136936982) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 900805694495195164) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 9150539935839179931724) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 720650714149552136) (lf 1859683) (lf 1859683)) (node (lf 1080947482513244184) (lf 7453232293481722200100) (lf 1080947482513244184) (lf 1080947482513244184)))))) (node (node (node (node (node (lf 155653) (lf 864776894657298443) (lf 909828290805055524) (lf 155653)) (node (lf 10805829787) (lf 918820093004709916) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119008) (lf 981896877409255500) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181459491) (lf 738665112659066888) (lf 7181459491) (lf 7181459491))) (node (node (lf 106507) (lf 1117004866834595916) (lf 891820490707484740) (lf 106507)) (node (lf 12148121765) (lf 8043735273822407524396) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 1117012562409242714) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994217999302828) (lf 7305604284502109274124) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1812111379) (lf 131949851967499) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 954862084163272756) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174932169) (lf 134699570495500) (lf 16174932169) (lf 16174932169)) (node (lf 2007261) (lf 7453277320681902964756) (lf 2007261) (lf 2007261))) (node (node (lf 88520954929289) (lf 8265096191712208519192) (lf 88520954929289) (lf 88520954929289)) (node (lf 134152566636692) (lf 8486511185782886891584) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711753881) (lf 134703463465030) (lf 16711753881) (lf 16711753881)) (node (lf 3309863) (lf 8191237156723686408214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 94565113888779) (lf 891813892429758502) (lf 1204359)) (node (lf 35736342732817) (lf 8486511165991677591580) (lf 35736342732817) (lf 35736342732817)) (node (lf 8338874188302428700867) (lf 112158642618444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 882806691161735176) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293049477) (lf 116556688949259) (lf 891817186803892286) (lf 95118293049477)) (node (lf 15503515811) (lf 1008900881645305900) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 9150666047623862812768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235950) (lf 7305676342096147333132) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29139004465157) (lf 7084324427007554584600) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449468967) (lf 1008905281033994292) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069563076752) (lf 1103490770423824406) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3187075) (lf 8781559987581718446100) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 1008889886529028120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 8265060189303468556360) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 134703462809670) (lf 15101305051) (lf 15101305051)) (node (lf 3326271) (lf 7453223280784909303834) (lf 3326271) (lf 3326271)))) (node (node (node (lf 4630683653) (lf 918839882200645643) (lf 1071947978162110502) (lf 4630683653)) (node (lf 123708011454609) (lf 1116978477951549468) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 1008922873220038740) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857387704518) (lf 891787499989942280) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 647215) (lf 1026943867054456843) (lf 1071967769371410506) (lf 647215)) (node (lf 101166882275492) (lf 7527136372163099492404) (lf 101166882275492) (lf 101166882275492)) (node (lf 14832738507) (lf 1117019159881777254) (lf 14832738507) (lf 14832738507)) (node (lf 17248952497) (lf 8781541968785162420236) (lf 17248952497) (lf 17248952497))) (node (node (lf 117108257235077) (lf 8412526029114077249560) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737416605713) (lf 7822320312737077985344) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704810516) (lf 1103503965234642976) (lf 5704810516) (lf 5704810516)) (node (lf 3195149) (lf 828752501456273430) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 6641602571436743295004) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752076954) (lf 9150566955237920948296) (lf 12752076954) (lf 12752076954)) (node (lf 69825364451359) (lf 630578721601978376) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211615) (lf 828753601639006240) (lf 3211615) (lf 3211615)))) (node (node (node (lf 319495) (lf 1008916276754251848) (lf 8191264189316566958122) (lf 319495)) (node (lf 15235080355) (lf 8412580083304722071596) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 8412724223781565628506) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282160193960349040712) (lf 7453151215494289850380) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 95669055742114) (lf 900818888634728500) (lf 95669055742114) (lf 95669055742114)) (node (lf 6375989319) (lf 1103490769484300296) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 6125039689778361270292) (lf 2007221) (lf 2007221))) (node (node (lf 1252017190694215686) (lf 7822320290746845429784) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 132503030833297) (lf 8043735284817523802176) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745097) (lf 134701315325990) (lf 1745097) (lf 1745097)) (node (lf 3293463) (lf 8781415873493153955862) (lf 3293463) (lf 3293463))) (node (node (lf 720662262378037388) (lf 8855247889082935050268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 1035937873914544200) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 5903651732698609958920) (lf 15101321377) (lf 15101321377)) (node (lf 3219847) (lf 7305766425083811184672) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 1035913685262712860) (lf 8781541981979301953572) (lf 548871)) (node (lf 10671579287) (lf 8412670146501176623132) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 9150593979034708475980) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7305658325498614562824) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 981901273039798283) (lf 1071964475802632260) (lf 1155085)) (node (lf 15369412773) (lf 954857686116761644) (lf 15369412773) (lf 15369412773)) (node (lf 1646791) (lf 1117012562812010586) (lf 1646791) (lf 1646791)) (node (lf 69826572574823) (lf 6493974566855176880140) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693907596) (lf 8265123228703135580212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758963857) (lf 1103478675661520916) (lf 13758963857) (lf 13758963857)) (node (lf 69826908110942) (lf 909828289731313684) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10268893321) (lf 8855392002071987912728) (lf 10268893321) (lf 10268893321)) (node (lf 12819161239) (lf 1008911878103760960) (lf 12819161239) (lf 12819161239)) (node (lf 51683154083914) (lf 134706147819630) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244331) (lf 8191246163922941165590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 864790093561856052) (lf 1071957877524906022) (lf 1597587)) (node (lf 53330676293649) (lf 1008892086894460956) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042021443) (lf 8265123246295321624660) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 101164197412872) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523460) (lf 1026940568519524363) (lf 8191246189211708604484) (lf 774704907479523460)) (node (lf 15503515811) (lf 8486529189186280128556) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300482) (lf 9150621013826612281444) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407076245678) (lf 891813890684928012) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83418980732527781374738436) (lf 8043555118842196099096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 9150611980239078457396) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1103512760656707606) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 7453178242589612261398) (lf 3260675) (lf 3260675))) (node (node (lf 10404368998033136959498) (lf 8486529178191163850776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526453) (lf 918844283602698312) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 134706147213416) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 765696606027989018) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 1026926277217255488) (lf 891813892698193962) (lf 11074084997)) (node (lf 8265006124671624773776) (lf 7822230229749414133804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571875973) (lf 9150611997831264501844) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 1071931485487693832) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433745) (lf 123152416636939) (lf 1433745) (lf 1433745)) (node (lf 101166882259080) (lf 8412580087702768582708) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871693) (lf 1117024657439916144) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 1071933684510949388) (lf 974899) (lf 974899))) (node (node (lf 117110136348821) (lf 9150395792063801491480) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215908654132681342992) (lf 8486403099391829803072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832803989) (lf 1103478676735262756) (lf 14832803989) (lf 14832803989)) (node (lf 3162383) (lf 6494001593950499291158) (lf 3162383) (lf 3162383))) (node (node (lf 17594132414484) (lf 8412490002516081475612) (lf 17594132414484) (lf 17594132414484)) (node (lf 69823350956079) (lf 1008916274808094792) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195679) (lf 7231790284410349322248) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211625) (lf 7305676353091263610912) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1368199) (lf 1117002666804314119) (lf 909828291610361904) (lf 1368199)) (node (lf 29140078338083) (lf 7822320301741961707564) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106405347334) (lf 9150593986731289870426) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 5903633720499123699724) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 125352782102539) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 7822338320538517733428) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 1103512759717183496) (lf 1695943) (lf 1695943)) (node (lf 1684415537923154022) (lf 7453205263087864905748) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 1253527) (lf 8486403077401597247512) (lf 1253527) (lf 1253527)) (node (lf 132504104607889) (lf 954868681233039424) (lf 132504104607889) (lf 132504104607889)) (node (lf 2040033) (lf 1103490771766001706) (lf 2040033) (lf 2040033)) (node (lf 3244315) (lf 7453277321781414592534) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489035404) (lf 8043645193033766928412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362469408) (lf 9150666034429723279432) (lf 4362469408) (lf 4362469408)) (node (lf 1843421) (lf 6272613635771236352008) (lf 1843421) (lf 1843421)) (node (lf 126452897726475) (lf 882793494874718240) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 286739) (lf 1116978478555529244) (lf 7305676356389798494246) (lf 286739)) (node (lf 14966579351) (lf 9150539909450900865052) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8855464088253328293964) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 7231889363602151653384) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 1035944471588290644) (lf 1071965575314260038) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 8412697176895033917484) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 9150612004428334268512) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 8191075021639542636556) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 8043483061248158040088) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 8855419039062914973748) (lf 3288719403) (lf 3288719403)) (node (lf 16175079625) (lf 1103492969312894996) (lf 16175079625) (lf 16175079625)) (node (lf 17249018097) (lf 7305793440084505690132) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805780629) (lf 8412697165899917639704) (lf 10805780629) (lf 10805780629)) (node (lf 104465954029718) (lf 9150611986836148224064) (lf 104465954029718) (lf 104465954029718)) (node (lf 121510733373595) (lf 134702925938750) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211569) (lf 909809595080851478) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 1026919680147488820) (lf 882796793409601574) (lf 872488965)) (node (lf 106113677910173) (lf 9150611967044938924060) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042086981) (lf 8855419056655101018196) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 855758702970912776) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453707908) (lf 1080983766396960858) (lf 999906876395864132) (lf 918828892453707908)) (node (lf 12416589991) (lf 9150620983040286703660) (lf 12416589991) (lf 12416589991)) (node (lf 119860593516738) (lf 125352782151780) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129789796400) (lf 1071957875780075532) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 117108257235091) (lf 9150359763266782461976) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 1035926878798266420) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 1103490770692259866) (lf 1728707) (lf 1728707)) (node (lf 3350935) (lf 828750302432985110) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 8855473066865280729112) (lf 10537361555) (lf 10537361555)) (node (lf 16711622837) (lf 954873079279550536) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 5903588682303826657288) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 909828290133966874) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 1116998269764829248) (lf 7305766430581369323562) (lf 13221601413)) (node (lf 2617548835) (lf 8486313016404165951532) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 9150621005030519259220) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 6051198665889813790732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695879) (lf 1117015861950873696) (lf 1695879) (lf 1695879)) (node (lf 10994466657705893576714) (lf 9150449850652492824628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832738445) (lf 1103469878763061256) (lf 14832738445) (lf 14832738445)) (node (lf 64877763379250) (lf 6493929535256949604372) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7822230220957885309074) (lf 8043645190834743672856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849709) (lf 900825487046672448) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728663) (lf 1103492970386636836) (lf 1728663) (lf 1728663)) (node (lf 3293455) (lf 747680008495218710) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 774704906270769180) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581247) (lf 8486529204579442917448) (lf 1581247) (lf 1581247)) (node (lf 1008928926708908190) (lf 666607518621007880) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211631) (lf 7453277327278972731424) (lf 3211631) (lf 3211631)))) (node (node (node (lf 79791760533807327459983364) (lf 981896874993221643) (lf 7453367408067613327408) (lf 79791760533807327459983364)) (node (lf 10773348923200854310916) (lf 9150485875051465343020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503794375) (lf 8855464095949909688410) (lf 15503794375) (lf 15503794375)) (node (lf 58830449360938) (lf 6493929530858903093260) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 10805715081) (lf 1117019159478976523) (lf 10805715081) (lf 10805715081)) (node (lf 24741830492172) (lf 8486421107193269551156) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966972619) (lf 1103472078054785036) (lf 14966972619) (lf 14966972619)) (node (lf 991350) (lf 828753600833699860) (lf 991350) (lf 991350))) (node (node (lf 1253401) (lf 900803496814116888) (lf 1253401) (lf 1253401)) (node (lf 3557179428) (lf 8265123235300205346880) (lf 3557179428) (lf 3557179428)) (node (lf 2039961) (lf 1103486374122078256) (lf 2039961) (lf 2039961)) (node (lf 3244321) (lf 882806692101259286) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 9150449837458353291292) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 8486457149184428113996) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843361) (lf 7231844327605877866504) (lf 1843361) (lf 1843361)) (node (lf 1026904286984699928) (lf 909815092638990368) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1106053) (lf 810742499986800684) (lf 7453277330577507614758) (lf 1106053)) (node (lf 53328528793629) (lf 981870487788011548) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 8855473095452583051340) (lf 14161600707) (lf 14161600707)) (node (lf 55531914428452) (lf 7231916385199915925512) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 81000834017453136196747268) (lf 1117009264881107028) (lf 130854232637544) (lf 81000834017453136196747268)) (node (lf 10847144907794593103878) (lf 9150566939844758159404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 1035951068054077536) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 828753600296828940) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801122323) (lf 8855139800492854706200) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 8486511179185817124916) (lf 3154468903) (lf 3154468903)) (node (lf 1008919579920498832) (lf 1103473178237517846) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17248952513) (lf 891794097059708948) (lf 17248952513) (lf 17248952513))) (node (node (lf 101715631349897) (lf 9150566928849641881624) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 1116998268758081600) (lf 12416622745) (lf 12416622745)) (node (lf 999920078253867162) (lf 134703328591940) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162431) (lf 7305631313796454940698) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409392645) (lf 1116991672695062580) (lf 8781541983078813581350) (lf 1409392645)) (node (lf 106113677893777) (lf 1080949679992946716) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681115941660810297348) (lf 8486511196778003169364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 4353927054535982366758) (lf 882780300735184904) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 253963) (lf 1117012562409111563) (lf 8781560015069509140550) (lf 253963)) (node (lf 11879620745) (lf 9150666019036560490540) (lf 11879620745) (lf 11879620745)) (node (lf 5167988748) (lf 1117019159479009382) (lf 5167988748) (lf 5167988748)) (node (lf 17248952559) (lf 7453367388276404027404) (lf 17248952559) (lf 17248952559))) (node (node (lf 86321931657349) (lf 7527082313574408159256) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 9150666023434607001652) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1103478676466827296) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 720658410730946582) (lf 3260681) (lf 3260681))) (node (node (lf 14698143899) (lf 1116976278525526040) (lf 14698143899) (lf 14698143899)) (node (lf 16711622809) (lf 8265123239698251857992) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 7231754255613330292744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162443) (lf 828752502127362080) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 918844284206678088) (lf 882798992432857130) (lf 7231862348606289805445)) (node (lf 11208532131) (lf 7379562415175108132908) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 116556689129556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 828743704692031500) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 927837191354318982) (lf 1035953267681312868) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783047434250) (lf 8043681235024925491252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 1103478674856214536) (lf 1695823) (lf 1695823)) (node (lf 16376414418) (lf 675621314945531924) (lf 16376414418) (lf 16376414418))) (node (node (lf 1237015) (lf 8855301930079440338968) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 918839884214009920) (lf 12953460909) (lf 12953460909)) (node (lf 14161600663) (lf 134702523793446) (lf 14161600663) (lf 14161600663)) (node (lf 3162391) (lf 7231889371298733047830) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 8264952078723155656732) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 1026930674659786824) (lf 12953575583) (lf 12953575583)) (node (lf 6510329888) (lf 7231799291609604079624) (lf 6510329888) (lf 6510329888)) (node (lf 3342703) (lf 909828290536620064) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9731907717) (lf 1026932871938015243) (lf 8781541988576371720240) (lf 9731907717)) (node (lf 15369281699) (lf 8486421102795223040044) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 8855473103149164445786) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 7453160222693544607756) (lf 16175177901) (lf 16175177901))) (node (node (lf 1319057) (lf 136347495776263) (lf 1319057) (lf 1319057)) (node (lf 95119232770189) (lf 8043735278220454035508) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1103489670241091596) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 7305676346494193844244) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 918817893981454360) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 8855419045659984740416) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295834777) (lf 1103503966308384816) (lf 14295834777) (lf 14295834777)) (node (lf 3162407) (lf 1071957876451164182) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 9150485866255372320796) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 954875279644983372) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 828752500516749320) (lf 6913040483) (lf 6913040483)) (node (lf 1116976279532273688) (lf 7305676355290286866468) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 286725) (lf 918820090991050763) (lf 7305766427282834440228) (lf 286725)) (node (lf 10805829783) (lf 9150503880653881835548) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231053472) (lf 8412724216084984234060) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 106993846205060452603936802) (lf 828753600028393480) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 221195) (lf 1117004865827602443) (lf 909834889216999492) (lf 221195)) (node (lf 11611185285) (lf 8265096202707324796972) (lf 11611185285) (lf 11611185285)) (node (lf 57179504148488) (lf 119855224012890) (lf 57179504148488) (lf 57179504148488)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 136348502573176) (lf 3422724115) (lf 3422724115)) (node (lf 130303739076749) (lf 8855392017465150701620) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079631) (lf 1103464382010146836) (lf 16175079631) (lf 16175079631)) (node (lf 1941725) (lf 792714905257377812) (lf 1941725) (lf 1941725))) (node (node (lf 101715631349911) (lf 8412670144302153367576) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819308711) (lf 1008911876761583680) (lf 12819308711) (lf 12819308711)) (node (lf 1117015867118911640) (lf 134703731900490) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3326247) (lf 882787997316579350) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 1116987274648551468) (lf 909828290939273254) (lf 1335431)) (node (lf 53330676293661) (lf 1008892085552283676) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 891813890416492552) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479093893) (lf 1008926169741606919) (lf 8781541996272953114686) (lf 112710479093893)) (node (lf 1433767) (lf 8855446056262632734764) (lf 1433767) (lf 1433767)) (node (lf 120410416455883) (lf 1080987064327864416) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 7453250294686092181516) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46731190509573) (lf 7379472332187444281368) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449600047) (lf 8486529193584326639668) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1103492969447112726) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 999880488116797460) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 8855446045267516456984) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 8412634141893413404744) (lf 1515673) (lf 1515673)) (node (lf 14832853205) (lf 1103512763877933126) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 954868679756480523) (lf 828759099868315690) (lf 4630814725)) (node (lf 7084274890716363292816) (lf 7084360466799689891884) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747322053) (lf 8486529211176512684116) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857387704486) (lf 8781541966586139164680) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 81605370723245044590002182) (lf 1035951068658057312) (lf 1071978764487688286) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 7822284277342989189172) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906480331) (lf 1117024657037197418) (lf 15906480331) (lf 15906480331)) (node (lf 1153054011731837104) (lf 8191264172823892541452) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117110136316053) (lf 8486313005409049673752) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446957) (lf 8043681241621995257920) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916741) (lf 134700912672800) (lf 14295916741) (lf 14295916741)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 7379472334386467536924) (lf 18143888236557) (lf 18143888236557)) (node (lf 1392794) (lf 981894678385999944) (lf 1392794) (lf 1392794)) (node (lf 12913153249393756454942) (lf 5682263782215928414216) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3318163) (lf 7305658338692754096160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1026930675263766600) (lf 909820590197129258) (lf 581639)) (node (lf 15235113123) (lf 9150449846254446313516) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 8486511200076538052698) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196222757368004680) (lf 8191020978444014092300) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2214731785) (lf 1117018059967332363) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 8855337974269622157364) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1103492968507588616) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 828750302298767380) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252017190627065862) (lf 8043681219631762702360) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953460881) (lf 8265096213702441074752) (lf 12953460881) (lf 12953460881)) (node (lf 2040021) (lf 1103512761730449446) (lf 2040021) (lf 2040021)) (node (lf 3326231) (lf 828759098526138390) (lf 3326231) (lf 3326231))) (node (node (lf 990879889489084564) (lf 9150395794262824747036) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362584112) (lf 1080973869248757832) (lf 4362584112) (lf 4362584112)) (node (lf 17248821471) (lf 828747002958528520) (lf 17248821471) (lf 17248821471)) (node (lf 83571943604235) (lf 855771897110446112) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 155659) (lf 1035913683047514123) (lf 909817291662245924) (lf 155659)) (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1008918475173527628) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363))) (node (node (lf 42333143965709) (lf 1008922873824018516) (lf 909835988728627270) (lf 42333143965709)) (node (lf 15369281669) (lf 9150539918246993887276) (lf 15369281669) (lf 15369281669)) (node (lf 13490512009) (lf 8486529217773582450784) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 828750301761896460) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 7379400274593406222360) (lf 10403094675) (lf 10403094675)) (node (lf 1062944631225090188) (lf 8412697181293080428596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16175079629) (lf 134702523645972) (lf 16175079629) (lf 16175079629)) (node (lf 69826908110910) (lf 999900282278887444) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 12416393367) (lf 9150539907251877609496) (lf 12416393367) (lf 12416393367)) (node (lf 12752191654) (lf 8486529200181396406336) (lf 12752191654) (lf 12752191654)) (node (lf 51683154083866) (lf 1103489673596534846) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260715) (lf 891795196571336726) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 864790088797028363) (lf 7453340380972290916390) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 8486529180390187106332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 8412697198885266473044) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 1071957875511640072) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918820095555379332) (lf 1035947767908483083) (lf 891820485338775620) (lf 918820095555379332)) (node (lf 11879637157) (lf 1026915280154820652) (lf 11879637157) (lf 11879637157)) (node (lf 113263389532354) (lf 1035953267077333092) (lf 113263389532354) (lf 113263389532354)) (node (lf 1974385) (lf 909828289194442764) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371656237060) (lf 8412490000317058220056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040468655) (lf 1026919679543509044) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1103478676064174106) (lf 14295916739) (lf 14295916739)) (node (lf 3285391) (lf 6125039690877872898070) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 8855464059666025971736) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288703129) (lf 8043735289215570313288) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037)) (node (lf 3342661) (lf 7453277323980437848090) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 1035933476472012864) (lf 909828291207708714) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 8043591158634331406380) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377247941) (lf 1026937271729553492) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 5534689831825006821388) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 1080987064931844192) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 8486367063997741006900) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 1103458883646619656) (lf 14832738501) (lf 14832738501)) (node (lf 811091) (lf 6051207677487115059220) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 810731504266543128) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124826914795126800) (lf 900825485704495168) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295802005) (lf 134702523777060) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 828753600967917590) (lf 3211535) (lf 3211535))) (node (node (lf 17594132414476) (lf 8486276978811053899804) (lf 17594132414476) (lf 17594132414476)) (node (lf 69823350956063) (lf 8855446071655795523656) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321375) (lf 7305577260705321746440) (lf 15101321375) (lf 15101321375)) (node (lf 3228009) (lf 7453250305681208459296) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1630343) (lf 1117002667811340360) (lf 101166881767472) (lf 1630343)) (node (lf 55528894275619) (lf 8043681230626878980140) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106338197510) (lf 1008926171754922074) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320979018) (lf 6051207673089068548108) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 10805715085) (lf 126450951569419) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 8043699249423435006004) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 1103463281961631756) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 720657311219318804) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 900803495471939608) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320592) (lf 8855392024062220468288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1843353) (lf 1103492970789290026) (lf 1843353) (lf 1843353)) (node (lf 3277083) (lf 792716004769005590) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 8412580074508629049372) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1080973870188331080) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304993) (lf 6493974564656153624584) (lf 15101304993) (lf 15101304993)) (node (lf 136348502523915) (lf 7453376406470775062560) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 548883) (lf 1116978477548142603) (lf 7453250308979743342630) (lf 548883)) (node (lf 14966841503) (lf 954848891365916700) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 7305676339897124077576) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 1035944469373550603) (lf 999910180299456586) (lf 81000833945388945089052676)) (node (lf 125906229436549) (lf 8486484153190006341676) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 1026943868799320160) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324303) (lf 720652913172807692) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 945840594210685075) (lf 8412417942723020161048) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3288719399) (lf 9150566944242804670516) (lf 3288719399) (lf 3288719399)) (node (lf 16174882961) (lf 134700107366420) (lf 16174882961) (lf 16174882961)) (node (lf 17249018081) (lf 882786897804951572) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094446217) (lf 8486484142194890063896) (lf 101715094446217) (lf 101715094446217)) (node (lf 12752044182) (lf 1026926276613275712) (lf 12752044182) (lf 12752044182)) (node (lf 122610245001371) (lf 1103490773510832196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 8781559988681230073878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 1026919677798285323) (lf 8781532975879558823974) (lf 1409359877)) (node (lf 123705863954589) (lf 1026906485403975708) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021381) (lf 9150566961834990714964) (lf 55531042021381) (lf 55531042021381)) (node (lf 4353927054535982596166) (lf 7305793433487435923464) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 253969) (lf 1080983764853276683) (lf 1071964470836527172) (lf 253969)) (node (lf 11879637129) (lf 1035922480751755308) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 9150666049822886068324) (lf 1679437) (lf 1679437)) (node (lf 7584202800) (lf 7305766414088694906892) (lf 7584202800) (lf 7584202800))) (node (node (lf 99516339626131) (lf 774702707247513624) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 1080962874132480052) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 1103492969715548186) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 7231844335302459260950) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 9150620972045170425880) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614280857) (lf 8855392028460266979400) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832738461) (lf 6124949611188743929864) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 7305793443383040573466) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 1116998268757737483) (lf 7453340383171314171946) (lf 11074183301)) (node (lf 2885984291) (lf 810742498040643628) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 1035944470984310868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243913) (lf 6124985642184786214924) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433759) (lf 1117015860944044043) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 864790092957876276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 1103472077786349576) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 828744804740546580) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 8412580072309605793816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460911) (lf 7822338327135587500096) (lf 12953460911) (lf 12953460911)) (node (lf 1827015) (lf 1103503965503078436) (lf 1827015) (lf 1827015)) (node (lf 3326223) (lf 8781397859094644441110) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 7379508363183486566428) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 1026930673317609544) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 5903633718300100444168) (lf 1843297) (lf 1843297)) (node (lf 3260783) (lf 792721502327144480) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9740205138888510980100) (lf 1008918475777507404) (lf 882802290967740464) (lf 9740205138888510980100)) (node (lf 10773348927598900822020) (lf 900814491930394668) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503777987) (lf 9150612001129799385178) (lf 15503777987) (lf 15503777987)) (node (lf 495454789460115498) (lf 828744804203675660) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 11879456905) (lf 126452293746695) (lf 11879456905) (lf 11879456905)) (node (lf 26391299260428) (lf 918833287144243252) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040714443) (lf 1103475376589717516) (lf 16040714443) (lf 16040714443)) (node (lf 991336) (lf 7305658332095684329492) (lf 991336) (lf 991336))) (node (node (lf 18143619768341) (lf 7822338305145354944536) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557179412) (lf 8412697187890150195264) (lf 3557179412) (lf 3557179412)) (node (lf 15101239497) (lf 1103489672657010736) (lf 15101239497) (lf 15101239497)) (node (lf 3277089) (lf 891813891356016662) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 864776898818342940) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744801) (lf 954875278302806092) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821409) (lf 7305631303900850290696) (lf 17248821409) (lf 17248821409)) (node (lf 1035911486239457304) (lf 1071944679627227168) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1204357) (lf 900814488306286599) (lf 8781442903887011250214) (lf 1204357)) (node (lf 53330676293663) (lf 8855419025868775440412) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 9150621000632472748108) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681093) (lf 7305703361494888349704) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 95118293082253) (lf 1117009263874179083) (lf 7305793463174249873470) (lf 95118293082253)) (node (lf 1324114368157466630) (lf 981879285223211052) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829979639883) (lf 1080987063388291168) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058063) (lf 7305658327697637818380) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004497941) (lf 9150287705672744402968) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 1008905279691817012) (lf 4228243499) (lf 4228243499)) (node (lf 1080977173958426768) (lf 1103475377260806166) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 17248821441) (lf 8781541973183208931348) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805780617) (lf 981868290106933272) (lf 10805780617) (lf 10805780617)) (node (lf 16711622837) (lf 105561572851776) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253801626) (lf 1103512763743715396) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211583) (lf 7453205266386399789082) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 1116991671687872523) (lf 8191264187117543702566) (lf 2483134469)) (node (lf 123705863938193) (lf 1116978477548781596) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 1008922871877861460) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 8781532959386884407304) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385031) (lf 119855828156506) (lf 999907975907491910) (lf 385031)) (node (lf 12416491657) (lf 1080958477025542188) (lf 12416491657) (lf 12416491657)) (node (lf 42336164282380) (lf 126452293779558) (lf 42336164282380) (lf 42336164282380)) (node (lf 141303419363505) (lf 882782499758440460) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339658901) (lf 7822230218754297856024) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622125) (lf 1080962875072053300) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704925252) (lf 134702523744288) (lf 5704925252) (lf 5704925252)) (node (lf 3293449) (lf 8781370837496880168982) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 83571340296216) (lf 14698111123) (lf 14698111123)) (node (lf 12819194011) (lf 8486484168583169130568) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701903) (lf 7305541231908302716936) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195211) (lf 7305649331493499338784) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 954873081225707592) (lf 7453376411968333201450) (lf 1105927)) (node (lf 11476967587) (lf 7527136367765052981292) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 7010429357724455305228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 1035953265466703883) (lf 1187857) (lf 1187857)) (node (lf 11745468587) (lf 8265042163909842763828) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 134702523547656) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 8781325800401094754324) (lf 2040053) (lf 2040053))) (node (node (lf 10256524826167014998022) (lf 9150449835259330035736) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879686289) (lf 8855355995265201438784) (lf 11879686289) (lf 11879686289)) (node (lf 14966907031) (lf 1103489671985922086) (lf 14966907031) (lf 14966907031)) (node (lf 3211543) (lf 7305676347593705472022) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682645) (lf 8412526031313100505116) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 1035937872572366920) (lf 1564847) (lf 1564847)) (node (lf 794656) (lf 7305586267904576503816) (lf 794656) (lf 794656)) (node (lf 3162487) (lf 999900283084193824) (lf 3162487) (lf 3162487)))) (node (node (node (lf 10268778629) (lf 112157300195339) (lf 909823888732012592) (lf 10268778629)) (node (lf 99517413499043) (lf 918828889097732140) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259987013) (lf 9150621008329054142554) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676941) (lf 675616916899020812) (lf 15906676941) (lf 15906676941))) (node (node (lf 1450129) (lf 136347495776267) (lf 1450129) (lf 1450129)) (node (lf 130303739125901) (lf 8265096207105371308084) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893214409) (lf 1103490769752735756) (lf 13893214409) (lf 13893214409)) (node (lf 2105581) (lf 7453250299084138692628) (lf 2105581) (lf 2105581))) (node (node (lf 84122774184073) (lf 9150503878454858579992) (lf 84122774184073) (lf 84122774184073)) (node (lf 134152768102564) (lf 9150566950839874437184) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711852185) (lf 134701986414640) (lf 16711852185) (lf 16711852185)) (node (lf 3211559) (lf 7453340372176197894166) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 900805695837372444) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 8265123241897275113548) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 7231862342004387381256) (lf 7181475939) (lf 7181475939)) (node (lf 1116976278524854283) (lf 7453250307880231714852) (lf 1116976278524854283) (lf 1116976278524854283)))))) (node (node (node (node (node (lf 548869) (lf 981870486713761803) (lf 7453376408669798318116) (lf 548869)) (node (lf 12819112095) (lf 918820094346887196) (lf 12819112095) (lf 12819112095)) (node (lf 1153027619828400288) (lf 8486511192379956658252) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 7010510420318724866056) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 112159246762060) (lf 999906881764573252) (lf 352267)) (node (lf 15369347237) (lf 8412670155297269645356) (lf 15369347237) (lf 15369347237)) (node (lf 13490512069) (lf 9150666044325327929434) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929895) (lf 8781343810401557757964) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570207763) (lf 136347898544139) (lf 5570207763) (lf 5570207763)) (node (lf 792728653582860428) (lf 9150539922645040398388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101173961) (lf 1103472078591655956) (lf 15101173961) (lf 15101173961)) (node (lf 140753864851676) (lf 882806691967041556) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10805780631) (lf 8486457120597125791768) (lf 10805780631) (lf 10805780631)) (node (lf 12819308695) (lf 8855446067257749012544) (lf 12819308695) (lf 12819308695)) (node (lf 1794139) (lf 134705074077790) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 8781532967083465801750) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 1116987273641295883) (lf 999900283486847014) (lf 1597575)) (node (lf 53328528744465) (lf 8855446047466539712540) (lf 53328528744465) (lf 53328528744465)) (node (lf 42336097181763) (lf 1080976069211586636) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003074083391570215076) (lf 909828288926007304) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835717) (lf 1008926172358901850) (lf 1071961172301643838) (lf 112711552835717)) (node (lf 15503581351) (lf 9150593961442522431532) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 1117015861346893920) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436039342) (lf 7305703363693911605260) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46732801187861) (lf 7527046284777389129752) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 1026919678201331764) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1103503964563554326) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 1071938082557460500) (lf 3219847) (lf 3219847))) (node (node (lf 10404098780955983101962) (lf 9150593950447406153752) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 2039993) (lf 918844282260521032) (lf 2039993) (lf 2039993)) (node (lf 14832853197) (lf 134703731245130) (lf 14832853197) (lf 14832853197)) (node (lf 3178821) (lf 7453232287984164061210) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 981890277923356683) (lf 7305703380186586021930) (lf 9463472261)) (node (lf 8264866511433774596240) (lf 7379508371979579588652) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840344261) (lf 1026937270387376212) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008761233574) (lf 909801898499457032) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1187975) (lf 1035951066443415563) (lf 1187975) (lf 1187975)) (node (lf 101166211170440) (lf 8043645206227906461748) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980237) (lf 131949851967594) (lf 13758980237) (lf 13758980237)) (node (lf 974947) (lf 909804097522712588) (lf 974947) (lf 974947))) (node (node (lf 99516339626117) (lf 810731502924365848) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695672337) (lf 8265042170506912530496) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916693) (lf 1103512761327796256) (lf 14295916693) (lf 14295916693)) (node (lf 3260685) (lf 7453223278585886048278) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 7527046286976412385308) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752076954) (lf 8412724213885960978504) (lf 12752076954) (lf 12752076954)) (node (lf 15101321435) (lf 6124985639985762959368) (lf 15101321435) (lf 15101321435)) (node (lf 3342687) (lf 7453232291282698944544) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 1035937874518523976) (lf 882806693846089776) (lf 1122439)) (node (lf 1017906985415508131) (lf 864785694911365164) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 98531217785703672605851654) (lf 1008926170412744794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 666609717644263436) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3288473609) (lf 125352782102535) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 9150485879449511854132) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1103503963624030216) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7231844334202947633172) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893331) (lf 8265042148516679974936) (lf 10268893331) (lf 10268893331)) (node (lf 16174817457) (lf 8412670166292385923136) (lf 16174817457) (lf 16174817457)) (node (lf 1745049) (lf 1103478677137915946) (lf 1745049) (lf 1745049)) (node (lf 3162395) (lf 7231916392896497319958) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489084556) (lf 810733703289798684) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362584096) (lf 1117002666804592712) (lf 4362584096) (lf 4362584096)) (node (lf 15101321377) (lf 7453178234893030866952) (lf 15101321377) (lf 15101321377)) (node (lf 112159246352395) (lf 7305793446681575456800) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 286731) (lf 85769020735499) (lf 6494019617145101828134) (lf 286731)) (node (lf 14966579355) (lf 954848890023739420) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8486529206778466173004) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 747672311913824264) (lf 15504007331) (lf 15504007331))) (node (node (lf 42333143932933) (lf 1026937272333533268) (lf 999907981276201030) (lf 42333143932933)) (node (lf 99517413499013) (lf 954857687458938924) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 1026943867457142880) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574799) (lf 7305631306099873546252) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161191059) (lf 7526974227183351070744) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693858444) (lf 8486484157588052852788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101173905) (lf 1103489670777962516) (lf 15101173905) (lf 15101173905)) (node (lf 69826907979838) (lf 101165002719252) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 88520954912905) (lf 954846692342661144) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752191638) (lf 1026926275271098432) (lf 12752191638) (lf 12752191638)) (node (lf 51683154018330) (lf 1103490773108179006) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309867) (lf 8781541974282720559126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 873787397950718084) (lf 918833285130780683) (lf 7305793449980110340134) (lf 873787397950718084)) (node (lf 87046200935750735069642768) (lf 1026906484061798428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 8486484175180238897236) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 7231979435594699227144) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828891648401540) (lf 119855827992666) (lf 8781541999571487998020) (lf 918828891648401540)) (node (lf 12416508069) (lf 9150611975841031946284) (lf 12416508069) (lf 12416508069)) (node (lf 119860593524939) (lf 1080989262411546724) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856913457) (lf 999900281742016524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321931657363) (lf 774702705905336344) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 8855473082258443518004) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 134702523695130) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 6272613643467817746454) (lf 3293443) (lf 3293443))) (node (node (lf 10671595675) (lf 9150611964845915668504) (lf 10671595675) (lf 10671595675)) (node (lf 136902151184565) (lf 8265096218100487585864) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 5534653800828964536328) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 882806692369694746) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 105560230330379) (lf 101166479114282) (lf 10000375941)) (node (lf 8265006124671490523280) (lf 8264952087519248678956) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 117111747289221) (lf 1035944469642133588) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 5682263784414951669772) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 1080987063388209163) (lf 1302663) (lf 1302663)) (node (lf 25841543503907) (lf 864790091615698996) (lf 25841543503907) (lf 25841543503907)) (node (lf 15906480325) (lf 1103463281693196296) (lf 15906480325) (lf 15906480325)) (node (lf 811059) (lf 6124994653782087483412) (lf 811059) (lf 811059))) (node (node (lf 6641530511650192507012) (lf 7379562404179991855128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333678096) (lf 8855337980866691924032) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002017000365523092) (lf 1103489671851704356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 7305658333195195957270) (lf 3244303) (lf 3244303))) (node (node (lf 15944663597068) (lf 774704904928591900) (lf 15944663597068) (lf 15944663597068)) (node (lf 1432179870104141854) (lf 9150593976835685220424) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14967070927) (lf 7453151213295266594824) (lf 14967070927) (lf 14967070927)) (node (lf 3309929) (lf 765699904562872352) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 109960223506504) (lf 1071957878195994672) (lf 1122313)) (node (lf 55528894341157) (lf 8265042159511796252716) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 8486529214475047567450) (lf 127007083520195) (lf 127007083520195)) (node (lf 60480320978986) (lf 6124994649384040972300) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 11879456909) (lf 1080990361923141643) (lf 11879456909) (lf 11879456909)) (node (lf 26391299309604) (lf 8265060178308352278580) (lf 26391299309604) (lf 26391299309604)) (node (lf 1958095) (lf 1103464381473275916) (lf 1958095) (lf 1958095)) (node (lf 8121139304) (lf 7305649324896429572116) (lf 8121139304) (lf 8121139304))) (node (node (lf 1237139) (lf 8855337958876459368472) (lf 1237139) (lf 1237139)) (node (lf 3557187619) (lf 9150539929242110165056) (lf 3557187619) (lf 3557187619)) (node (lf 2040009) (lf 134701583761450) (lf 2040009) (lf 2040009)) (node (lf 3178785) (lf 8781442895090918227990) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 8486367050803601473564) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1117002667207360584) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304993) (lf 828750301493461000) (lf 15101304993) (lf 15101304993)) (node (lf 702645113813434392) (lf 891800694129475616) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 548899) (lf 85770362912779) (lf 828759099599880230) (lf 548899)) (node (lf 1318945) (lf 8265123215508996046876) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1026932873683042380) (lf 15235326147) (lf 15235326147)) (node (lf 57181383442500) (lf 7453250292487068925960) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 81000834017446539126980612) (lf 116555346771979) (lf 111063023288394) (lf 81000834017446539126980612)) (node (lf 8412526040113556504708) (lf 981879283881033772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646729) (lf 8855473106447699329120) (lf 1646729) (lf 1646729)) (node (lf 69826438324271) (lf 828752500785184780) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 8486204919017992585240) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 981883683269722164) (lf 4228259887) (lf 4228259887)) (node (lf 16175079569) (lf 1103469879702585366) (lf 16175079569) (lf 16175079569)) (node (lf 17249018049) (lf 7453376399873705295892) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268876937) (lf 981868288764755992) (lf 10268876937) (lf 10268876937)) (node (lf 12953526453) (lf 9150620994035402981440) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1103492972534120516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260721) (lf 999881587628425238) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 98965107064884) (lf 7453376409769309945894) (lf 2483101701)) (node (lf 88521223381137) (lf 9150620974244193681436) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926090784102505085681668) (lf 981901275455766612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 4353927054535982596134) (lf 7453367386077380771848) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 385041) (lf 1117012562409111559) (lf 8191264204709729747014) (lf 385041)) (node (lf 12416508041) (lf 1116987273641803820) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 1080989263351119972) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584153648) (lf 7453340366678639755276) (lf 7584153648) (lf 7584153648))) (node (node (lf 117108525670547) (lf 7084360455804573614104) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 1116991671688314932) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 134700510019610) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 7305631311597431685142) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 1035911485635477528) (lf 14698127515) (lf 14698127515)) (node (lf 12953526425) (lf 9150539933640156676168) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 6493884492663606050824) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 7453376403172240179226) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 105562176995392) (lf 7305793452179133595690) (lf 13221666949)) (node (lf 2886000675) (lf 9150395803058917769260) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 1080980466318524500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 6272559594774731063308) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695903) (lf 123154363039840) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616842) (lf 7527172400960118521908) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121509793800333) (lf 1103473177297993736) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7305586274501646270484) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 8486367048604578218008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 8043699256020504772672) (lf 16174686383) (lf 16174686383)) (node (lf 1826967) (lf 134701181108260) (lf 1826967) (lf 1826967)) (node (lf 3195157) (lf 6494019608349008805910) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 7527082315773431414812) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 8855464086054305038408) (lf 12953575583) (lf 12953575583)) (node (lf 794718) (lf 6124994647185017716744) (lf 794718) (lf 794718)) (node (lf 3285391) (lf 882806692772347936) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143286557491204) (lf 1008918473160097803) (lf 7453376415266868084784) (lf 9740205143286557491204)) (node (lf 11611185315) (lf 8265060173910305767468) (lf 11611185315) (lf 11611185315)) (node (lf 15503843527) (lf 1026940570264436826) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 7231799293808627335180) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187977) (lf 126452293746699) (lf 1187977) (lf 1187977)) (node (lf 97318390292645) (lf 9150503893848021368884) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1103478675124649996) (lf 14966972615) (lf 14966972615)) (node (lf 17249018041) (lf 7453232284685629177876) (lf 17249018041) (lf 17249018041))) (node (node (lf 13745439023113) (lf 8043699234030272217112) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140413874196) (lf 8486484164185122619456) (lf 29140413874196) (lf 29140413874196)) (node (lf 16711950549) (lf 1103490772168654896) (lf 16711950549) (lf 16711950549)) (node (lf 3195173) (lf 909828289865531414) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 7822320292945868685340) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 8855392030659290234956) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821409) (lf 7453205256490795139080) (lf 17248821409) (lf 17248821409)) (node (lf 1035911484024225803) (lf 828753601907441700) (lf 1035911484024225803) (lf 1035911484024225803))))) (node (node (node (node (lf 1335429) (lf 1008900883591462956) (lf 855785095410728998) (lf 1335429)) (node (lf 35736342732825) (lf 9150566931048665137180) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 1035940072937799756) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 7453277314084833198088) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479126669) (lf 116556688949255) (lf 882809987549134910) (lf 112710479126669)) (node (lf 1324114368627269638) (lf 8412724198492798189612) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99739700883462732043010058) (lf 1117015860944126048) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 7453232280287582666764) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 702645113209454616) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 8855446060660679245876) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069697327248) (lf 134702523662358) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1157561459784024256) (lf 8191264177221939052564) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12416458905) (lf 8412724187497681911832) (lf 12416458905) (lf 12416458905)) (node (lf 1581241) (lf 9150666030031676768320) (lf 1581241) (lf 1581241)) (node (lf 990912328639266970) (lf 1103492972668338246) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277119) (lf 720660609754202138) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 98964502642699) (lf 909818391173873702) (lf 4630618117)) (node (lf 123708011454621) (lf 85770363551772) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 8855446078252865290324) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 7453376393276635529224) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 119855223881739) (lf 8781650087062056714310) (lf 385055)) (node (lf 12416589961) (lf 1116987274044571692) (lf 12416589961) (lf 12416589961)) (node (lf 5167939596) (lf 9150666050922397696102) (lf 5167939596) (lf 5167939596)) (node (lf 16175194289) (lf 7453376395475658784780) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108525703317) (lf 8043591147639215128600) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688749) (lf 1116991672091082804) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704925204) (lf 1103489671583268896) (lf 5704925204) (lf 5704925204)) (node (lf 3326217) (lf 6272631657866327261206) (lf 3326217) (lf 3326217))) (node (node (lf 981871590655615122) (lf 9150666008041444212760) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1556650) (lf 981894677043822664) (lf 1556650) (lf 1556650)) (node (lf 69825498701855) (lf 7453115184498247565320) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260747) (lf 7453223284083444187168) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 981894678989979720) (lf 891806191687614506) (lf 73735)) (node (lf 15235063971) (lf 7822284272944942678060) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 1080980467258097748) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642313) (lf 7231790286609372577804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957193) (lf 125351439925259) (lf 1140957193) (lf 1140957193)) (node (lf 11611234467) (lf 8412616116499787612212) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1103486371437723656) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 828747003763834900) (lf 2007269) (lf 2007269))) (node (node (lf 10256524826167014998022) (lf 864774699795087384) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686381) (lf 9150503900445091135552) (lf 16174686381) (lf 16174686381)) (node (lf 122059885166742) (lf 1103490771497566246) (lf 122059885166742) (lf 122059885166742)) (node (lf 3227927) (lf 7453250300183650320406) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 8486313007608072929308) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564831) (lf 8855473093253559795784) (lf 1564831) (lf 1564831)) (node (lf 15101321437) (lf 7453160220494521352200) (lf 15101321437) (lf 15101321437)) (node (lf 3252619) (lf 101165808025632) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490135177) (lf 1080976068271767563) (lf 1071953475720249392) (lf 13490135177)) (node (lf 125905692565667) (lf 9150503889449974857772) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 1035947769519194202) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 8781325796003048243212) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 8456585227) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 8412670159695316156468) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190349) (lf 1103492968776024076) (lf 15101190349) (lf 15101190349)) (node (lf 2105565) (lf 765693307493105684) (lf 2105565) (lf 2105565))) (node (node (lf 101715094462613) (lf 918817895323631640) (lf 101715094462613) (lf 101715094462613)) (node (lf 134152768102548) (lf 981890280339488832) (lf 134152768102548) (lf 134152768102548)) (node (lf 15101141145) (lf 134702926594110) (lf 15101141145) (lf 15101141145)) (node (lf 3227943) (lf 7305793441184017317910) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 8412634117704157593628) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 8855419052257054507084) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181492323) (lf 7305649318299359805448) (lf 7181492323) (lf 7181492323)) (node (lf 83571944439832) (lf 7453277329477995986980) (lf 83571944439832) (lf 83571944439832)))))))
set_option maxRecDepth 524288 in
private def p38266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472c3b647a18f8a1e823bfc7a50f811d9e3f0876685371f7c3f187790efe1e4c139829b0f0719341a6472f80321cbc3c1523b820205d40ae5239840a036a91bc167022946be8d782daa3cb13e48f250e3809a438a91ac3330d5548ce031829aa463084c1ca522f8dd21c2a916c06724591d460239100818b1d44062522d8ada15a404051a180c64682915c0fd245313ac06d522781fa489627680daa32f465c04b522389f2036a1aac35501b548861ab80daa43f0f8c116521d8aae0e5290dc7af0e69471627791c4a43307041225217874a0e3290ac4ef0d4d484e07880aaa42306148c1474d818a1ef43a644a3881e128a8a8c31b22a1471619691c4a41f1ec43dec7e30f79483619380da8e97017c062874b0fc21cd403a800522a50d8e1b180daa41303e412347b380a602b23a7c0c50e961d3c3f087df0e6a1ecc9048464a41701ac19480da8ef71cd43f0877b22a1479619b91e4a413001c03a520789d212ca902c033012d480e39c878aa31f039c26e918ea403039c2718631231d47fe01384b2a3fb144406d47558eaa03128fdc70907a147e6062874b0fc21cd403a415f80be05e40af44a38cd6128a8f6c0c923d9463e240805f231d47de3a580c4a2a7454c14d51f587920e528f5c05f23d547ce1909162a2cb45943c551f18e721e528f7c7350fc21d6c0af51ed89a202b203cc05f00f147ae01b8070a3d305e4072831522c5479e02f914ca3cb190435551e380be00e42418072a3c30f8c1a7516380be45fc3e287830532004c0029162a2ff017c39e876322fd477e02f817902c51e7e3eb879e8e4f006406287270e4947763e2878ea3b7036429047ab8fbe1eaa3dcc7a50f71465e8cb80c4a3b31d34062472d818a1cb40d351d7887a0a028ead1a70459474e02f80df012601cc8e8c7390e89473e084815c85a7021c16951cd89d6190a8e5c7d70f1947263c787c50e91471e07782ff2345246648c811d0242283a48cc989024e2462397c7c50e5d471635f86a6a387149c29f51118d0a19123a9c75301891e1e3c39111069547061cf8400a37f191432384f90d4d46f61598394a3770e7c1c751b9855e0e528a5c0ed229546de26880aea36b13bc06d51b381d61cca8d8c19b07de03cc12251af818a1c9c3c451ad8fc21e1a8d5c7df0efd469e3b987398fbe1ce23afc063234d1ca603080c50e9e1ca43af8164a3531e248bc834c831f01240c751a7806a01c23a1c7e30e85453e8a7834ca34b03c48d1c05101554686062874f0e521dfc14f5189810e018c12b918905aa467e3be919d8fc61e228cdc23f080d46660319188a32f1d2c3f08740a32b03c4268919380a602ba8b9c0e305da0d32399c04701551cc63dc80c50e661d52391c77b0f061c8c39887350f6e45ca8c8c74f0189463e062874b0e9e1c8c39487350f6645ce8b98074a31b1f7c3d9518b8f061f143db518984ae0a6a8c3c40f08d9461607d91838be609328c0c5e3049945fe038800302b945f6049834b22f71d0c8bcc7e30f2545de27480daa2eb1f7c3af47998e621e628b9c00708cd294e3488a52a297076c8a551718fc21d6a8b4c06122d145be030803701ca05e48a6c071018a453439a516d890e11628add15b0189457e8af877aa2d707dc0ae47bf8fc21dea3b4c7e30ed11ebe3f087ae8e5b1da4393c7e30e99002e0d487690eda1c9c396874d0f7e0314005849e8edf1dbc117515ba2b61d4a8b4c10922cf03143a791658e521d7c0af47618ec21f5c3c0516382ba01c48b0c75b22bf1f8439a47578fc61d5a8aec4c7095d456e14c91598e621e0a8abc5fd0cd9455688b855ea2a71e0c06287310ea5454612b8298a29f03143c8914d8fc21d2a8a5c04f01554526374870ca28f0a2c88a51458dca1bc28a1c4ef0d55450632f86ee84c7098c36d51238b6a448a89fc2210bb144f6368858ca27705ac1c851398dce195c37751378dca1c3a1bfc6e306fd44d628a80daa2671b7438986f8a263441c017512f8a4e16321dac13d076944b611483e6876b1b741da837e86d708941f341458dc205141bf435986d60d6406d512b805200ac30851298b6a027c11e81e6a24f0994892c33305c5448e11d809f03cd148e19782e28a3314640668522a24300740158456a23f09741e2511d87820f1488dc25d22330cc417150f3883243ca88bc4f1083212ca88ac6e307560df260dc10b029d304e6098c1b0c9a196460e4c1b984a193c60d4c13982a304c3298c0ea2270d343bd91118fc21e423cdc7e10f35443e06680d7048d063e03380f3031e0202886c7b522171f5c3b0510981a600ba883c25f0db5441627984b2a207067c2c2510180ce03ec0ce8497010143fe27d80daa1fb16ec2ed50e181e6019c0ce90e0a1f7064c2c2424f818e033c1254249849e032412450f98bce43de2768520a1eb03e41b64131826209f401750f389e212aa2f2c5f70bde1c1a2efc5e50bbe1c1a878c4ed0a4203242e950ef8dc60a2c31450df8826437a876c4eb21d701b4243841108f1437627590dca1d308242f390e789da174a872c06709d6123423c50e380ce03dc870c4930101437e26084e909554376246852085030a54140802ea1b716d438350d98936162a86bc6d721ab1a04869c5ad0e0d43461548390a19f126c2c850cd8a5a14bc01750cb8de61b2c1b950c9868a1ada863c34505dd) (ReplayFast.packedGroup 6 0xb543e8900d24863b1c14d804521c63aea926c3c9249a0af475682e904ae021c94552a58672488a951c207049a49ee2d781e8a49b0f243c3c25707ce021c926878705d23a626a9c0091aa649ec6fb51a9862646a416a527ba4f6400c7df527b857a3f6a801c25706260b9c93d4d5380120f0c6a98e2701da0fbc95082e505ce380402880af200606148f4d2a51bbd400e67280ed040e47a26a9c3c300124a8c6a9900303064a947bb500387860b9c02380ed05ca02bc8d981df1aa6400a942c4e30ea54266014837f052d400e0768067040e400c6c2909721324a1438383f523d14a968a8876122d5354e02380ed05ca02bc173820707de0af40cd8d5323d14a8e00492a184ae0c4c93dd1d305a94266357924b213140368068631091a401a8e9c2570626474a3c9c10903de1dee93d8744801300247e380e907861dec70687931d3e0ba40e2803301261d14812873900e205e41c38f508f271e4c812529f8e7201e294ec73900e1491e0f781c3006a47523c9d2471dee0e1c7a88179009e03a43c982e50eb601c401c903101e246da931c41108b51e4e0bc805f01d207bc18980872536001401c82d520621e2c8ce87390f26476403c834d09b611ec35680f124c54a6e074817902124a6603892978e6a45c40af529584aa00dc948c2d5251b480c038524780be03a40f78313010e070c0bd8103006a01c439a87370e761d9c3e787570eea06a4095822f0a4e16e42c5477b80123f1c074831307861dec74f82e9038a491c921c03d04aa472604991c905a91dee7e3877b204a05cc0f781891ea20424921831305ce09548b282d4a4f745d40ae477b808e03ac07481ef01021dec812524d810e0b9c12a87868ef703ac1898087057a0e1c7fc8f5105ce095403082d5233a47643bd8215249900261e1927b001149161c38f5102ee45aa004ce9f01c60ba4189808707924a347fc92911dee071c01d80930e8a1d0439c91ad05aa00249228e0d00e205dc7a885570ab240f481b81fb09c61f3a948d29120494a4e07d8246a523081c1f7819123094a3e8b08070a51b038c1748217010e0954945c3e70f0d49ee1e1927b20494a2620b84150db54a1e1829285125e0d144ac528580a20c140578679137149ee1038d61070e4a047a88ef724f638340738177006a4a0e038916122d54a060c890d4a4ff01c493ec73522e20572138c2710ef21e2a93dc31303360af47fc903f05ce095402082d50f161de4139861521c640c28bec0e3007a0bb48be527981f6146a93bc0fb24eb17cc28d5273885e12e2938c29724df1824017526d8a4e49ae216853ca4770a64915c78122160592902c2e924030b543c591ab22a147de0bc916aa1ab013c0ed90d4a3d3497412651e184ae0b6c8e9c78b23560a628cbc29f2316119a8c7c10902c9002e044800a8f0f0c4c3c3517d810645f28c4c083232d454e0319152a30f02248c7516f862a4802391c0650e4505060f8916e82630504098476d863a1db23f1c31723c1128e04484a28fc3137c8c347df8106474a3eec1f124751f6e036922a82bf07c40af47d983e247a23ebc08324091f4618d918880eb017c03a407180be01c203bc05f00ed01ce02f8072834f02140d3429980c60a6204bc083012d026e041809a85b3021c16c42d5810e0b520d4c085035106ae04281aa88d30194234446780ca119a049c0830125128604484a088cb0194232446d80ca11b2235c06508d50a76031829c853f018c14f416580c205920b0c06102c1058e030816282bb01840ae449f8112127a04ac08301290266041809885b7021c16d42d7810e0b5a3e6c7df0f991de63ef87788eb31f7c3ac46eb8fc21baa302c7e10c091f3e3f091f68e431f8439047bb8fc21eea3d2c7a50fb51f263d287d08f8f1e943e347ad8f4a1eb23e2c7c50fb11ea63e287ce8eeb1f5c3ba47258fc61c923bbc7e30f511cae3f187768dd71f7437546058f92181200cc72b00311c9639280188e431c8400c51d581ca017c8ea526983f20c741e7515180c645428b5c10900c245aa932c1ef24c947b602991eca363081c8d850dd81ee437287cc0fb21f1188e36f862287031b8c1c043838dc60e0a23cc06d08f1020603380808c431b7c31046298dbe18a2312c6df0c49189e36f86268a9f1b842a746f98dba1be21bec6e306f9438602690e0a4970ce48da477b80ce136c06d833920821394925475f81d20c54031817b0ef61d7a933c67d0e0d47568ea8070a4cb021408181c3034d498e268851ca4c33c2c92fc0e70ebd497626a85e4a1ab03b405680ab048e4354122525b8d020c22399c7330f1302bc2da81e48537018c3c5829b0f1149661748eaca4af495c0e281c31cc5495e74881c71dd5495615e8e98a4a70c5c07483e3069548667f98631091a3fb23c7c2d50f121e3c3f187c50f261d241a5809307c24862928c2e905ce3a62927c2bd1f463ee4173863123111db604381f90eda069a3c3c78705b545e68bc8788a1ab1c7486a524da07a138c925c48d206d492604380eb0ee61e2c11682d503820b9439951cf83f2018c8e7516580c24592923cff9248b0af48125243857a3fe23adc10903ee1cd43f0875b02bd47be073806323de1d7a8d1c08705b60b5c12a82e523463fe2920c5f30a4148fe2fa8706a47b08242f182468edb1db416d51cb8ba61f06298859e8edb)) (q (ReplayFast.packedGroup 6 0x1e246df8dcf05d20714921803f05aa380471b91dd06f615343a48155013200ac25a849108ad1e263c481c5007e03a41748257062a0b548ee8749097202623c4d00324a9010618a8041126203a41c38e7b05d2071492182bd1e8d010612b80e9042e0c547ce80310f1203dc0208195057a0204928900d091a1f440e28ebf0c623b1a020c31524ae010492a803b057a3bc23c4cdbf05d21e2416a404185ce490c0208e629f3b095c07483150f1e36fc92a8257062a0b9c16a829b1d8d1e3e07481c505d24722399c009062a118c1e187331f523a147ce825705d2038c10382d50f161ce482c8de7006601c40b980fb0f1d416615e91b11f46070492147338012118c1e187871d4a3f343998d5382e60fbc10391848e671ccc70b80e31aa60e1c7af4d5380664a0a399c0e3062a0af48d88ffd0382094c176803d01261d143a4877923561e641399233069a193483240099f4e002480a44638786354c399901b1f5a412470f90591fa649f407281ef010a118c76c519d821249fa231c0f10636095c0318031007241cc26880af05ca0b543e8878b233a18ac39c91d921da01e42319076a4fb05e4902c3871ed541668248d79070e41647b58f0302ee00d4902527b82ba442c00c5205a40a41f2927d27d00ed481618d924f240a01da927c0ed08f6120c240907320ee13442f9921989d6146a76cc31b240a01c2399cd5307861ccc80a8d6d1c2e3b6477e83871ebe41643ec8fcca3df49f48f55059840e4a0276ccfa902060e1c7af81f702ee47ba69ac73524bd248e07881e109a602b23c4c78b22ea45aa399d2871aa60f0c69a92191a6a03a494383c30e661e241c3892302f23e4c1c3804f01e23b6417280af09a23c8e7c08f1f80723b8624192589db3095c18982d50fa246a43c5862b0c62195439c8f8900ea43b401c8f8092470e1c02780e901e2248c17280af09a21f647c08f9320b2478a491c25706260b5493d878b249e3e4a3c4c1ef01d203c412b8313010e1e240bd81791db201a410885570ab23c7c78b84e322a618cc9258f228f13248c028821701e23b843c4927a87e30fc4383529586f615340aa8029021e0a5c948c61f0db54a2e0168458a40b481439a524fa2ea47da90ccde7070e1f64795505984ae0c4c9264ee18ebe3c8269ad28704ae0c4c6a983c30f0e34d46f38f9d040e4a0477083871e5605dc92f8735235a0b6a6a9cd53203641240d0831b008e03ac04090e3057a11ec246907320fa3ffc83b8615008a18c420587d123320b943be80af0eee12d421c4d53808e03ac6a99015062a068482c5113862a18bc35791132465416604090e3057a11ec246905920ca3ff482e82530c62102c91991658f0a1ee42344d53808e03ac189928704ae354c9278f9d251605cc0ca81891dc24864795810105aa07c48b2528b81020af42468fb91f463edc17386310fa1493e189804701d6066c040924f091a3eda943c0091f4d49263e7876ea4330b9c15e8fa29aa701bc3994959808e02040748313091a4ab417280af0a1225640f7825707c249248d58d532331480e19c86a8a3d300a414b4ddf826a09e401749b9808e1e1c10b80090f124a824acc959068a26e2399c0f1078600243c3873323d207bc1c392871bbd48061729200a3d3013c0ca91d3892e02023c4c2e50f111cce39980eb1b9e474c0ba8930a3a70e1c8f4473384ae0c4c8e982d505ce0b9410b87331c0201443c4c78901551cce10b80470e65344e0ed819104891e1e0048257010e0f0c1e4878701ce344c95380fb2405481612b9218a407344c3c380e70012095c18983c3240648140b981911d5a0ba40199290a40b081c12b878f1d5a081c902527b81ce095c18987d105aa46a43c58655253d480e6898787001249ec0b9819f240549ee00482570f0e0f0c103878f1a2649ec756478f81ce0c4c04382e900661e3a901c25706263ab478582e924be480c16a527b840e0fbc126927b0489344e689928b1fb54a1e0849286a50b4564942528b9a260f0c00483871e7204240fb9287a4564542689c78700120f0c68992a300de0b22930d107052d496603a90d5a2be4542689cd130326344c0cf90d522b21cf493050d584ae0c4c14c4d13840e344c12b83131b0a435492c8f0aa47f039c18982e72529344e076820704ae0c4c1f7824503b6248c92680ed250e09140ed824d0b5e497c689923e9247095c189892305ce3bc492cd25f249b1cd490cc7bf0531248e073825706264a5416a8ef10f161ce492f47878012095c04383c30792248c90c87871d220ba4071928a8f0f05cc3c380e31b7e438c75d8ead04ae0c4c15e92511d320b54022878b0ef209cc30a8ec68f0f095c04383c90f0e49346df478782e60f2407992ab0f0e012c040848d24b24ab66a987d0a55703cc12b8313057a46c492881c105aa47743a4900d0062024c8018e98a01b40340405219924600249558df702e63f6c07582bd1f7e0b9c90c87d0a557248c1e187511c4e4a8e076820702e648161f791829aa7425c318908c92630e1c6ef4923878648140718d531d2236fc49182bd1d59248e071830724a23ab410380dd07de46c40cd824d12464a8c1a4818f0a2624c290cc0472432020292ec0ad24ba092a954c4d5015d481600483c31aa64812953ce91249b0ba4945520584ae0c4c92692051b7d403612b92510626) (q (ReplayFast.packedGroup 6 0x18f436d4d6180aa0b1a3bcc6110db51cce1fb80f92296076c027830305fe02b44ac85b10dc20ff2396c5b30e0d010612280091f4e0104706805f0e663f1c0728179204a3d441c38557205a40f439684e30ab240da20dc41d08361b6a396cfc703de3efc00982550e5a3fe40e091c71d311cce0208e0d1ac209140b980090e66037c74f900d1db23bda399d025001209140208e0d201a3bdc07c817307ee406c74f877903821ccc816820723051cce18e87331c4d1de61fb81730ef1406e1fb8d6105af452c0ed830305ad403607c817302ee40947a88fd387ee08148c1472d810e0c743964fbf810e0c748d74ed9a296076c181835b05af1794124424580120b5c12280dd016e3b646b68fa91fa6385c07280df1f9a3a947df804f2296076c4918f9d05fe0ff492e8ffd040e081412990551ffe3d7a7dfcfa91f7e3ff415c904c9f7f3bf401a82531f7e0cac10387db20ba4194240863100ee400e8af92329f7f094c82a8fff1ebe3efc8264fffa39e1d8414c4fd380123b647be4fbf840a0fdc9084fb9a512115a1fec3fd0e0d3ece27584789f47125c2904d13840e344a7cec303255109160048ed91f3a09147d1904c9f5b149c2c54fa39f520e1c7af810903ee0ae48f78ffc848b3b648268ed905ae3e740048fa320a905fe0e081c7038a3bf47e6817f01f20fdc10282449f470c8415c8ffd04a649348f5429b85360a727ceced90012385c7bec2bf20993ce6034821101b53b868e880949d33495c74c8e7b038a3ce274cc1c11d323df47708eac9efb0154085837b02fe053a74cce99038a3efa795c20507ee0614122476fa2e21dba770c1c51fb53b6616b876d863647821f9c06924710b660fc81f71ef90b5e0048fa7202a010470682d91d3e0b5c19583f31dc21db407e831f2082037c0198ed89dc30fb48124ed980e21cdc3a1809305ca3b1e35f836c8edb002480a804105b23a7c3b682d69d771b0c36087068edb3e9c3b68e0c9d5317ec30d4d7981be00cc038476d87e6037c3998ff9057240921f9c1c1038a071c7e38ef701f20fcc10382450322409216bc0411c1a0b6474f80df202a3e9c81682d70ed91e2e06c851a85b703e428d851d0d82179216bcfa7202a010470682d91d3e037c019800900e207147e380f9038240b40fc831d01be017c04287350ece46b43cd87cf05b60b5c00982e50356161c3c58d7906da1afc82084e7207a08242f3824a9af30f84934478b865a410427390e920790b6600480ef008238347d390150f163f1c07282d90eda40b41958d79006200dc01c8ff920620bfc8db4d7981ca07bc02f808500e21cd439c91711af201a410880db09b6464418f878d2081387e2d887068edb387c39a8071000600143b64e1f863a1d9c8d68e0100260b6a16cc0e501de07040e191c71dee3fe40278255006e02ac03882e50e6a46b416c4d79a3ee3d423c5d0251af2010470690151f4e00243c581db1dee040c01a8e1f0e6a01dc754876d205a0cac10387db206e120481f4ea984aa389e15c8ff89c3f3e9c08191710ece3804922902c9c0307e40d34d79838240943c5c0091f4e4054020878b205a38348e38ff9006e0e1c7a881f7021235e4927478b9c1a471c7fc803701de0c748d1878b0e7201dc8128d7981de0fdc81f84832062067c8f68244808301048124cff87ae036a4dcc67921b5118e10a846292b30df40ac493188161192020c2bf00130104004906a8f1f016422b478d842201a49254787845e02543a1877080130104004904c8f074a2422d475b89f6480a3a4c3150c5e1abc34c4463867243fa14dd18b08d502663ac8744801301047d9809902e6002412b831505360ba40208787038a1e3c3ad803f1c4e438c842409980823ecc0048257062a0a6c17482d523ba1d243c6877501c6021c03180410f0e07bc0e2878f045e1d4c3ad8099007e175426d84b5210a389c07b84930a350a6e0208fb300823ab43c381ef01d2021c004831500c6010414d8e2708c605e47bb85570ab242548a892852119118e23180f10f051e262ac908c8f07013c0748783015e134484280391db11e0e12b831524011d7e8d3822e88c71d7c785429b81d6011c14d817323a50a6e14d804100121e1c075819712b10a6e07589b880830f0c231804120363eb48248ea905363f4c0f780e10f06387c93e8033070e46747b547839d52406c18d8fad1fa607140708733057a3ffa399c2eb24850a6e824825706363aa46bc83ef0536387c06f80330e663c0c0c8877903821d6c17282eb1ffe015494a90731dc241f23bcc5f304911cce399817724091d6e01980df23911cce01980df1db10a6e1f7820720923aa407982bd2362066c1268fff0b5e0bac0f4818f091a41f43e8863120ed010623183c300120c5439980e900823ea4742825705d20b543c58739070e3cac14d8de7006605e4038429b81d23ea412b83151d0a0ba416a82bd1f4600f414d8fb8808301043ad83870fb23d7a3adc31504ae1d6c019878e8eb70e1c0748e7b02121de401c8ebb0ebe398c0bc923f1d32015467f8ec70eb601e423d84811d7e1534208845b0aa24a423bcc1792531010607480411d4a385c0e282bd0ef200f47fe4779862a0af48328ffd04a60bb404987450e921de48d5879904e61e0c919404180823e747008789126138067ce803102e6095c074831502ea) (ReplayFast.packedGroup 6 0x47c41a653678dd24d96345870a9b934d949b38dc900d2019c0ba8dd8a6cf01a49b280671bdd4d969b2817902f63b529b2cee502ee3cca915d22b24654d8e86d880aa6c3034c06385210cf2146a9afc3b302a94d761d39354a6b716a40db81e49d9f01b4035806902f205ec7678ed70c623b6a9acd3510fe54d5e2d48706a6ab01ac0348390a6a719fc314535180da01ac9a7c6070c8d4d36130835f05c50f3e0f983cea69745840b15349862a454a391c72324654d1e1299345864648ca9a1c04701d602029a0c4f908f14cfe06b80cd030e09328fdc201064a47ea8c7c1f7231d4cf603081ff0ea54cee29984210db51f460fe81648d33169c2528958868f0224335825722a648cc3e88785068e1e9434c5339823e14fa99bc21f07cd4cd627a842109594cce1cf8402a65f4cbc99889150242282a998c11d024e2612997c94313ba047c57f532d81220742995c6e70ddd4ca629486daa64f19648a253258e3a1c1a991c431264317f430b531b82d615c498d531f8d9214fa98ec39b06fd4c6e298859924e2157a98cc42f0cba185a98bc207255d4c5698386cd0cd94c4e19c86a2a6230ee4979530f8e0a079c0f2804f015d4c363038620a4ab188c310805924a94c2e04884bea6131a248ab53078b76162a982c687260717fc33653018d0202a418552ff887a112c01752fd9c0a408423f9022a5f711cc3235003a00601d297cc5b70bb54bde08b853ea5eb1b642af52f38e2e1be2120c241080d4bc633b8706a5df1c1418552ed822e07a2975c4e10d361f143a952e98bfa1862973c49b0cd94b9624d8672a5c7149c090853ea5c314ac2cf52df80663f4e26e8fd2a5bb181c36d52db8a4e16ec86c52d98dc61c1a96bc5bb0b194b5632c86eea5a71a448a452d18db609941e252cf810e0c4c3a952cd81fa147a965c06304a61c82964c4e1081e18cc23652c78c6611aa962c4ad0966169c83552c38112137c3e752c1864208048c852bf81c603a46d952bd81f24a9a95dc04b01014ae632e865917bd2f5e32986570c9e2f5a43cc5fd0c35216e95c885b086221e295cc433085a219295bc34507c94ad62c4849ea56701540aa410983ee04240d34f5585663d52958d1d101254abe19880daa55b04040848e4ea5571354057867b0a3d4aa63928736a54f081c06d52a380c2459a950c2e904ae0b4a94fc059005d4a5612a82eb05a54a46079819d01014a1e30686daa2f30c4c1a5917905a54a16272862d08cd49c62789270a50319bc93fc3c923930b341df51af8d8e1c2a47bc5610ad2115a479c0ef015d23be1e983be91db16d405481ea91bb17ec30c48c787660dfa456c28306f9225638b870682b316ac383415382b200740a9480d8d121c323fbc083115a203404281cd039e46bc47987f7118e088447647f7915a20348d788f30aee160444a811f0fed22b646e88ad235e23cc8e4856b118d23b62b987f691bb16a447b8089010e23b446e920311dd23768d788f30dba1c4c46e8706a4fb03c428f5271883211e2937c7130e0d49a6041808724cf09bc179445f8d9e186a22ac4550042117a92ec65b0d6d495e07880aea4ab104c22b5251886612f2927c52b0a9d4936041808720c942560549094a49706dc0f45245889a153a921c16b0abd48fe38d83670d8948ee38c8706a4731b64311862100b2105422b5211889a189a902c16b071d480e3448670a40306dc1e051ef8e3a08fc20151e18b5247828f6c6090c4147860db859aa3a7099436d51cf8c1600ba8e4c8f7238f021404491b78b76163a8d8c085011240528d7c8f723531b9437951a78e360d9c20351a38dbe499a8cec71b0e0d460e29f915f8d921bca8a5c2290bb943fe0a4854ea1d3182c937509583d6085c2ee507d8a561662839c1b720d714c42cd436386a60d8a11ac23d046a036a832c34505e1418e09381cea0b30a2c1be505587920f9a826c25d05c541260448083097541060448087203540fe1ad8400a07b085c2025037810a020c818c225039940b628b80da91bb0224043867711ba23b480dc5fd0ce540562938590a01b018c3db918d22b2464400792329ffb022427087ce9ff31d0c3d84fd3881e12047e6c4671f8f486c03a4fbf841203ec9124fa7a2e21d027bec1c901250f3e18b83e3079d3cae01c80e71def120c03a4ed9862e0f8c3a987a1079d3a7e07184b7007e462274cc5af03d535b602380ac9aa70cb435f8d1389de1a924acc5cf0a621662399c68109b10b6e06680cb0d4d0b662a9859885af1b6c8839270848b0f8c0f991d483f307f40ae417f8a62168c2e3859880830b9c12a91a8801300241228041202a3df470b817f1f9a05e48268f5f0aae418c1c39055064203947d481ef010a018c2ac905d09c61f3c39a81f900ea00dc4ac41f9890241920bfd04d1efa385c0b983f70e6605fc6b680df05ae3a920bfc7331efa385c7d48d6d05b23a940198d131ebe0e1c0bf905506420ae47fe8253053207e43be915909b61d0c39e809500ea12d423d82da9a273ea40fb81091a263a646a990549d330c8491d4d1384a6256615c8ffc85b30fdc07c914b03b6344c17f8f2b20aa3ff47af82d90642094c084923a8e673df470b81731dfa05dc7af80f91fa507e60428063064207e48ad43038e66452c0ed804f06060bfc12489590dc217923b6c5f10e0d01063b680409c4f)))) (q (q (ReplayFast.packedGroup 6 0x5e47f5488f8fca05cc240847f0fc211ec0348ed71e2a223c0bc8f84911f223c06980c70a424d847f58ef5a73a4e8a76bc06d27211f963f0806d27221f8423f84810fca066478a47e591821f8423f84811d9e07fc2718ed70fca01b4035805d20664e5483a86bf0c923e0c85a4ed78902034c063847b0a4215ac9c14ecf80d23e123f0c7e11b8b11ec013801b01a6031c47b851a8fc311ec9d787e103321534011801b02aa0dec013845b1fd223042db8f168fdb1bd43f647e188f637443f085ad1de91f864608ed7275e11ec3f084811b89373e00987289b8f0fe43834dc58fc212d42718dd101a6031c03580691df23b6c8d184cd0982134429081ff1e42399c044840f0066037c6e2846d25923c9c35f8f05062a3b3c9d18eec9b8b037c044806b1df2034402e80250f6246343a191910fae0c6c17282e31dfd1f8603384b509c6374406980cf018e01ac02e80231b8e468c26684c109a214846e7840f1ba618c43f087b10f7a127c2c385891b8a06fc9d181ea8f8f1d543e385c4a157094c14c4f178c463c06036806925e93b5e23d8ed70bd6374477ad1a30ed93b5e23d806d275e230406980c700d2146c26090ab1dae3c5c0ff84df1dea151403680690b6e157a77ac06d01a6031c28d90ab09a2398404184cd23463744383806d00d23b5c0358ef500ce373406980c70a42017437b86c30b0a3c040b99394a15706649bf86f721554ebe23d8dd101a6031c0358067275e468c3b693bba71a148276fc5891dbd4ebe23d8027003615242668456a73f08942ee539d819e031c0ee8191048d4e5607383150f9e4a8c39a800300e14e3e12b9152a70309bc1bc5199863646628d1c0d3018e133c9c0851ca01316b422b4f838c661fd2720c01b24ae38a633d87069ba3009c00d86e10dbe116a460c8c11ba211ec0368067004e006c7c185e10be238a472081991c9211f48048e38a15715349d48fe98a9a3f72447c02300361b8c370815490b7216c438842f111d3e0e4608f8308fe120c03685e121793e0e4608dd10bae17847c14fdd804e006c22d867d08ad3e0e23d802700363e0c2f88fe91fba40262a6845b2012115a7eec19903263f727f4c5f31fd1402633e93a89f073e0c03680690046006c07291a32156423c7c5854d033207c40aa815106f607049c79008a34711ec24085eb0be2158485980270036116c8d18456a71f1d7c8f54f8388f6009c011801b02e63e0c2a6845b08ae054436f867d0be2436a7c1c0690bc217cc7c181791fd123062eb935d11a6230489c88c491834e3c2eb8dd1272a4d7423d80d3018e01b403580670c9223049cd81990b0a152c9d78520a73738ac23e8e229183234c23d806726fe2304715539588f601b4013801b273a4e442a6935108b54e3e6e8939526ba11ec2c28199271d4e569cd85d726ba234c6e8806d273e4e5432b9391273a23129cad39f1ba2152c37085d70ace4e5423d80d3018e14843f8847b00da01a47c681791fde4d849d1539f8bae4d74469806d00ce2304721539ba6ba374423d937f271d3c6636583749ba337442eb8f18a6f716c4792c5290a9d3c660368f191e3617849ae88d31183195c4604dd18bae11ec06980c700d6374423f848127363c5477c8f250bc2148428d9361096a13042668f2126f62314319939f1e4d4ede94b91ea9ba34d74033806b1b8e37442eb93b70ada234c6e9863111831974462935111814ede2f093b6a7731ed48c6910b232200340ae53b788f6034c063851b096a019c2c285b1248a14a42a784c11b9e019c0358dc700da37346e9937b0c624ed646d88f0909b08a442653b38d0a01b4035862d0c921fd4114923f10994ebe9b093aea763392c23e8e3ca75f1b849cf53598ff644e437a87f50cba4d629d6c6070c454eae2a5870691b7195c32e88daa753008c00d815502a21b8c86d515b862a01748ad53a19ffa1cd29ced39d00d601b4324847b26ba034c063806926fe06642c286e10a964ea423f93a1206614849b086bf274641d43ec8feaa7534d742c286e100d601b432480d3018e01a481c8f8d0a424d8435f93a320f21f647f753a583e2458a9cec06d08f64d74034848309024e949bf81991efe05e49a8939ca74f0934266919ca74b4d7406980c700da4dfc0cc8d951fce161429093610a964e8e8ce937ca7434dfc7c24ecf80ba3b3c0f8914ca6f7103c26e80d3019e18ac2e9858726f611b29cfc6bb0e0d4e763fd865d0fe54df606780c726f94e6e013801b0dc21b7c22d8d0ea73300cc8a6539588f64d740369394a72f3dcc0bc8fd6a72b16142a69391a7224e4e241847f21214e46841848121114e3e036908f01a6033c2e980d3018e146c290806d00d6360c03385a7271b3aec1644f9ba0960ba4834409983920262741ce831f36071c7474e838392070c741538b80da3c6a9c4c06d00d23cdc0bb8ee8a70f00d40809298a48b14a42d89244a70b1b9438553838dea1fea9c0c027003619e433b8458a6ff06642a68584a6fb067c126537ba41e127a9bcc0d3004e4dd29bbc40f093d45a60fb91689077149c29e4825904a20ec13788e29b6336c46d981c71bc536c60e481c31b61026604a809902554dd633c84ac9f9b005c0028fcca6e719dc310443988721ddc39b4dc980d2019c6e453718e6a1ebc232536f8cfe1c1a9b6c1210a854dae1ce9354a6d3) (q (ReplayFast.packedGroup 6 0x1c426887371cf21d0c4474793909a089c0bd80e5006a11ec06980cf018e01b40118d330a364d8429084b51b9a34d44048ddb0b6a169c26681bf0f26120c7058745111e3b02705c17b01ca377601a929c8f2701b40348eb91efe3ed43c9888e9bb712d40bd80e5006a01b402e87071d761aec6ed848300e21cd439b8743111e3a9c7618eb9062a13047fe8ebe9bb705ec01a8ec120f2223c8e8925e9013045c23d806d00d21b7c3818dd11a46365467e81eb0202072404c8431101134d606980c708f614849b0851b00da134426384d31a6a36f66ca84831b4534d60bd80e5006a01b402e87071d761aec6de83231a6a120c85493a100e134d6191817b01ca01b402e90b920f23ff469a4dcd81a6031c23d851b109a01b4113806b1b9a3a74268902f090640e26e6c06900da01ac7a7810101a6031c28d84b5006a223c3a2917502bd36f68578483218134ce426822702f6039401a8dbd1a651fb62f587ec9b7b4a743b94d338baa2134113817b01ca08bc06781c1004601b4113884d1a663a0c0df85a3039211ec6de91a31d72120c7604dbd80da33f43b64d338386070406780c70046006c05685ad098e34cc0bf81be9a6701b423d8d330fd921360368067044e11ec0348ce31c4a3774080884d1bea05d40f8815d22ea1dcc6e685eb1bb603846de4ddb8bd61754033806d00d237740f8817519c608bc0e48dbd8fda36f26e6c06700da01a46ee82271c4a21346fa81f1020205d40ae87630f321d7423d806700da37d406980c70a3614843568dcd1bb600ec0218dbd09a238d26edc4b50e86019c03680691bba04040358e0b00ba223c6de84d11c6a131c6ed8e3f1c2a10346e54ddb818e006c05582e500d601b40338e0b05f2387418a80e90699223e0e4888e9b9b12d43a1806700da01a46ee8df5020201ac705811701a2017401281c111da23046de84d1098e38d471f8043081a372c1718e149b97021c12b8724918300ec447c0e101292136036806719c611ec1fdc0d3018e21342f9937d07f6146c9b090da909b067c06780c70fcb17cc12347e18076071c0954787804e006c2d590088a8f07243c343478db2153a113c47b01a6031c036806711821f842a383470a3614849b087e51e2a089c6e6806700da3bd46fa8e43033201ac7058dcb111e1aec722862f1099223e0cc888e909b01b403586490d8a23143fa871b1099372e0cc86c3111d089e78a847b26c2034c063852100da01ac034806709c6089c6e58e091bb638ec0cc8ef503fe18c46f98e111c361afc32493b127662312708c631062a03a4806846d0022005c9a4422788f6138c78a80d3018e146c9b0852100d601a4033840b08fa374c6f081991dea07fc6fc8e0f044e1aec447422780da01ac0338649276201741918633118a1fd43f5846d231a089c8c84dffa6f616123f2c5470fc20fb6036806707d90d1e2a387e100da019c1a387e50be637d23f2c0670fca17cc6f947e580ce11f42f98df8868f151c3f0806d00ce0d1c1f6d39b1c490d1e3f285470fc2230403680671e2a17ac1f68e35068e390a3f6c5f10fd90d1e036806708f617c41a38dbd0fdb1fb438343478be207d423d80e1007e1c1c068806d00ce00946ff86c10cf61ae49bc8e1d05c6391471f83151c2a139c31783469bff034c06880c700da019c02e80250a3a12d434084c505c638fc70a84df0636462417482eb1c3a0ae46ff43ed8ac20fb23f6c6fd01a6031c26a8e410a390fb63f085470bd63c6c03383ed1b9611f479084d51e0a36b21f6c7e50fc223042db8023003606640aa837b07da18c41d98f010c4a4ed4354c06d00d6191a1f6c7e10a8e019c71d854711821f942b585eb1e36138c0fa80d1018e00942058f210a1a1a0426a87ed05c60efc3548e1107da0db2708c21700ce01747088755257e03846db4e11862a3842354c4e301a6034403387b908da18ac31986a91c953c8623d80d3018e147433b885a9e37151c78a876c90b711ec42d4f1580ce008c00d86e30dc2333c0cc81549e0b151c033802300363c142c08577076605546e94f058fc2151c0338e3b01c2020c46087e10a8e1f940fa8ed709c6019c78282b91c420c546e7915a9e0b00fc07084e303ea11ec06980d1018e01ac033805d004a33a46e982c51c06066478285f11d761c1c28e84b50d020b8c70c831b05d64622708c31b1c213b5e03480670ff3376c23e8de08fcb151c3f0806d00d6019c7058e0908fa383a2a3c7f909061f9476b85470be217ac0368da30e0d151e23d8ed70ff2120c3f287e1118201b49c8806d1e36034c063851b0b6e06642a386f70aca4ea22a3c19900da01a42c285470abd1d7e3af80709e0b008c00d854b02a216bc2c24ed78ff2120c3f28ed71e0a4e2a76bc7e11dad3c4e39a80709e0b1fe401c84830fca230423d806d00d2008c00d81991f1a07fc9b08ef90baa3fbc072817900e21cec3ba822f038215840a84eff85da025a77cc5f326c11fe603687e10fca420c78980691efe365423d80d3018e1fe428d852126c23be40bc8ef51fcd3be603690ad033236543f987fb0dee223e9d593a88ff301b43f087e521063c4c0cc80691efe008c00d85f31fce05e444787f30ff615dc9af47f38cae197c32e87f50ff21fcc767c6772619223e3f087e500da42b23f2c48108fe1f84767847f0fc2120444785f30fca) (ReplayFast.packedGroup 6 0x19c0e383b10c620fec6f443b19126047c9b141c780ce0fec6fc4109844e05d405fc05d0f250266292853c812f00ec2a3405d8156089c1f68097017e04241d8847b1ba210940cf8173038e12d4266872f00760404035806700ba37a470680e1111e137420780990e821eec41d849e80bb00ec045810100ce38446f68df7257e0c5426e840f0ef607dc0fe8de31be201743d8846d0c6237e202ec06700ba372c1de8dea8ef70174041810122cd0ec60cf8173020211ec035806708c236fc6d98db5011213743bd83b11b6d1dee23d81c7099a3744397cebb1a65042623d8109017d0ec618a8824821313040e340bf812e0fb40cf8173044e0404055847b01a6031c03383b1021202fc0f887e70a3612d4263872f1b7607243bd88c08e5f11ec06980c70a36131c25a81f10202019c021847d0e5e1d0c4478dc28fd31b5c2af47e782e6067c3f380bf020217542f085790fd2010c3f5885b0dbe3c8412747eb83e2019c25a84c70fd602e427185471b811fae03387eb1c2236da3f5c1f1020201ac03380e90a8e36d43f68dc08fd307c403580671c12386c71c831501d2138c95141098156025c3f383b107da067c0b98227020201ac033805d02121fa426e87eb1c1237cc70d831503e203a48b347eb80ce11f46fc847d00ce3884080806b00ce1fac703831710491fae07481f10202017418a91668fd3019c3f441098156025c1f6819f02e6089c080806b00ce01743f58df71c1a38dc0f8840b00861cbc3b48dcb1c2e0ef46f381c3021120960f8884c8fd702ac1f680970fce0ec40cf8173044e04043f547ed83fe37123f5c4dd00ce1fac41281f11bfa1fb4701c0e91c4137f603580671c420c54707482580ce37e23f6c4dd25451fae035806708fa38246f98e1b0c6207c4074831523411f9e3f5808900ce1f9c26387e99c6e11f472347e788f6034c06380670a361f9c2bc87ed0fd210b467047eb8106019c6dd847d1b851cbe3ae815c85a70b4c8ee92ce8763025c1f680ab044e019c69986bf276201ac03686490d820eec033810100d601741af82b9076218a44128e0f1c76380c319840b0086094c3f5872f268d2096033847d11b620946fe4d3388f6034c063856d0a4102fe0338df308fa37e204bc3ed033e02ac23d847f090234cc04b84611fd5025e69980ab09020fb40cf806b1f9234cc0558227006a0fb408080970902067c0b98e95017e0ae47e040979a660fb40cf80ab044e387404b80df01ce3a2a04bc47b038e12d40cf81730202034c0638e4124be1cd48b88ddb012e38d474986ad0bc214820e3c0d3018e009c00d851b0af2115a04bd25f0e6e1d0c01a81c7012d39062408fd49c6b120492f83150e7a1e641a68e95038f040492f873522e207e439b8743090200d404a82e9038e3e7c7f283bd1f9d387669980ab090211fc1f6819f1fd534ce11381731a651e1e0f881010f0e45d43b9822f03923af26e4c0e508c24a3c3c3cddb216511866e88786817f094c04180df23d61cd48b887bf2596057423080bf246534ce0808d329b8b0c54426c0e925450fb61138117109a37240b98067015611ec03483ed1bb2347c23f8dc51ee50fb6113884d02ee0fb4033884d044e05dc23d8173022e372466e8dc581a6033c0638ef90be6146c9d38520909b019c42680ab2736019c426806b19ba11ec06980c71b8a133470e93ba9c2300ec0808e109c3b371425a822700ce213423d8cdd0f0e36e401d80691bb204042f98def1c2307c43bd888e8f0f468c06980c709a2146c28e87190f0e1c1a426c0ab08f6034c063806d0902213406f80e527223ac47ef84d124e92136113803500e202ac2408227006a11ec06980d1018e01b4035806900ba009439b8743272240a47bc884d0be6040428d84b50982134484b8eb1081e025c6e582e505c6413a6eec10102b921360338227022e01a40d18793a6ba4d62127c5f10bd61c1a055c06d109a1e4c9c8884d044e01a403687931eea05dc6c180ab006a11ec06980c7234617cc28d8521096a13342688eab01be01c439b8743012a07048ce824e9bb707fc0ae47938156213423d879307f537362d98f249b7b0d141f5479388f601b46e88dbc884f120c6ca40ab909a089c03687931fb202ac7e884271b9a01b46a0847b01a6031c3f6851a9b9b01b46ed8fee884f01b40348f37020201ac7e28117271200d423d805d004e006c747808301be37346ee8745012a12d415c8fbd23d6094c39b87250eae109c0958fe70a76115a6eec06d1d1e037c08b93891bb937360368e8f01be01a479b806b1f8a045c9c480351d0637347f18e0b83fa47ca6e6c06d077a3f2c6e682eb05723ef26e6c06b00da3f1412b831b01be4a3416940ab844e01b403487931e6e04040358fc5022e21349c4925f062a1cd48d6917103f23f8c6e680ab1d1e3a0c1de92a11f9502ae113884d0f2601b46e681c100d23cdc0808117271201ac7e2925f0e6a45c40fc873d0f320c5407380c7003602ac17283e70695376e24184d11fcd373603680691e6e040408b938900d63f1492f87370eae1d0c073803508f604ac29d8dcd1fce120c7f74dcd80da009c00d8457096a134404a8e8e9a6b04040bd8d3381ca00d494c480982024a5a3c9c79303e201a403681f51f16213411385e100d201b40bd80e5006a11ec06980c70a3612d47c684831efe))) (q (ReplayFast.packedGroup 6 0x4af658e8b39160649bc58852b9960a388457e52ab9e4a4a8e94784b285ef0b2417b82c6a5431b7436d4a3b9476049c62b4bdf8d121a445ef529d8d121a4464b52998d121a446285297824e048448f528f8dba4cea8aac50122a94a3601792758a6a1b6a937c527260d2b7e80d8adea4d314d40b7855ea4bf49a464f51559e4a4554288925ea4d316ec641525f85ba12cc20f911707823ce42af52478b7608942ec51559e4a12cc01581bf0416107c8aa51f38dba49ba8d6c2dd0e360d8428084b3004e00ac8d691dd8a2233fc1e051ad877a06fc1018404912b1b7444a51a380aa0c3a792c5a71e4a41aa8b3d2030ce21a1c62a515b84ba189a827d01b209e19c2856c35b061d1fb63f68be4a133406c65c9203196941ce093853ea09f2cb43448b28a0730a4c31350338d9e0dd2817c6cd0a794026520812718b93ffe34591489fd301641874fe584d20de27f1c12706e93f7634286c49f9f17e43394fc9824e0de27e2d203260a2cca33ac6910bfe19d27e0d39f13b93ef60938f9d9f3a14fa7dac2870c513e7e80d8c4d240631227cec6cd0ce53e5e143830e9f1b08844aa4f85824e150a42ec05d10b93e0e32d93229eff08940e54f7d9066406c41b490b8452242a749c65d1d253d4e19986c49e9f122c3244f27844a2e7a792c4c70b2e129425381bd05be3b5c78d802f01fa0a141874f2189ce462278dc2dd0376036a78acaff20362c0a782c3c908093bfe29f8ef98da20dd277ad1a9147d3b5e034806d0abd3af619986a69d2b2cfc59d9203166d3a4e569914515a9377e1448dde9d17042c84c4e8389ea4b12721c64f2655025e07080969c83018c9604e3b86423ffa3f0c1030fc138e601e8efe9b97018c6e54e35865e4d32710c6892629387637093289c3703c49554e1789ca4b1a708c64f2571383619592bc9c1300ec7be4e0782f6491a3f1c0e90fc5128e26e84a28fbf00cc3ef4dc58b52371243dc5a510f50ec610783b0911f00ec4474dfd8c9a23726fbc5a920e537c60788f9c8fbb01843ee47d781be1f5a09ec13d2639248e02789229b6f02b40298db69bdb19ec33c8db51bda033405880af1b7e00842584ded8cf619e46da84af095a36fc01080b29b6b36d46eb80ae9bd7014414b4de7895e12b42958de38826153a6ebc01f0042375617180d90959374631987229b931b342c84dc5836e16726e1c0211b8313a42564dbf836e0f126ddcdb7015e02cc066887b095d36de010804f249e12c26dac0cb019a0b8c01684ac91c313ec19980da91bf0b8c19382c4905f17fc3394823904620ba43fc11706f121ee0db8522904741240448087104619dc33e883990fa21fc90188889047208c43d867911c2237c0448087240623aa411d26910461a0441c4823a082208a41cd04110f920be824882e906b196437a482f905e19f441c9041106936c637e8daf874e1be26b6c17923e534ce073872297bb45840394bd785ce494a46dc4f511830ccc35247239f9a1c8a449c4fb10b708542e9484d80aa055a405d097213619ac82747f9886621e23f9c65b0caa197c65547ef8fda2f8c3438be88fdb1a2c3448bdc8fd7181c32147e7878a0bdc88e479398a610cc60e47878c9a196c32c8be08ef72f645eb8bd287db00cc1f641638ec2058a3afc18b0e5f125c9a146f784a60c8414c40eb81d635b2351c9c7139610cc4e446a1953e10cc54245238a56166a230c6db25120fee307802e84c3098429143ed81be4ac403843b189e616542e942278b5e042638c8e28817f1a8406c86a2815718cc9a2405d80d2019c02e83ed015611ec05f810919a20fec6ea410988f611fc1d8848100d20fec79d40bf817e01740558227022e11ec10b810908fe12041d886f708c2151c397806901a6031c036806b26c2148438386bb1cfa3d4c7cc8649039218cc405472f80d213347c2446188f611fc240806908c23e1237bc47b01a6031c28d4109817e11ec06980c70a36089c02e806900ce04246d781c9042e02fc055811708f6034c063854726c2148437b84cd0ff11bde033806900d6375c668806d0e0e1aec6f086490c62202a2a3c5b503d5042602e80ab00ce01a423d84610ff102fe02e80ab044e042405f43b180d237446904109890217842f9806902120ec40fa8f96876301a479d4109890217cc0348f3b090211fc23d806902123e1403484611cf904260bd80e5006a17540e4875e817f01a4033805d01563344127847b23463b5a02ec05d07da11ec05f83fb0be61b8436e8584817f017411380bf022e11ec06980c702120ec20e3c5b10a9d0426113810902ee02ac240847f006a02fc080847b0baa17847f580e51b921e1a084c0bf00ba089c1f680ab08f6019c08481750a8e17cc66981c708fa37ca2a3c11708f6034c06383b1a6ba1614294854f0b62146a084c0bf00ba089c23d810907624d742c243b1822e033c06380670046006c294854f0b6616c42d282470fde06fc0568db082130174084856b0ff5042602e80bf0fe61bd205fc47b1ba201741f680ab044e034c063806b00ce042405f8177038e0ec42b285470dee37a431888f111b611342b0851a8def11ec6e883fa8a8f11ec036806b0c921bdc8d185468def034c06385f10d7614822a3c17708f60ec42a48dd10e0d0ec66e880270036116c22b8fdd0a8e4d441d845478dee17c42c243b180d6) (q (ReplayFast.packedGroup 6 0x4eac9af93b18ce219cc80d86850bf217fc3218b24a757106427884aca7532cac80d8b36a72316a40db859b078a1b5c29c841f05be467438384ad0e32033406b9109014607a40f3813b04994e2e4f6843113d14d8e1438308a6c306fc1e2458f834a163a993c3df077d4c5676b931501ae12cc20f8675222e4c9c108855ea64f035c259841f222e0f0c105855ea62b19d498a83c4a63f1b943748caaa62b3b5c88b9269037d4bde28084b3005647fe1e283bf041a06fa431c05d10c53b5e33a83c50b2e3b5c8ff52d5898e3aec18551ff8cea12941e281bb037a129c1b183090616029c13b802ea34702140419062a2cf13a429050ff844a087c4cf4445888a426627484b30dc24cea84ac137005d3f160d981e89f2f08842ee4de3805e053c6f14f8d9f1a27b2792c65d0de92b7e32c865b17cd11162d8852b088a166a51dcadf15c521962d8844f21fd111625284a7059a12640db81bd077a28ec295801b088a01ac03485b110ca11342a7814f03320e4a78dc05d10d9210602e884090cb21a480d805d10c921a602e8868888b16c4222854f0af6053a51dc1bd05be14ac2d88f1b005e0284227854f01fa468a3f5c02b0042055233aca3b1e4a1fac33a476da352317a33ac6750eda0b347cb4f9fa35232227cbc4991efb4c5433946758eda0b740549389059a126433a8f7d1f3e3f149b08c5c9efb16d424c88951efa318462e8c351c42310233ac76d0b6a0b3424c8f970cea1b7c9c58fc50e0e42542fa9098a12b321c9018c8a8ceb1db433a80a90b6a0b3424c91670ce61b3c6e481a527513e5e3b680a9059a3e5c84a50998a4e4bdc47650958b6a225424c90988edb42543b689a3a352316a3b6c675212a268c2da91ff0dbe1db49c551ff815212648ff85b5263d47fe8ff909493470b7405493891efa268c62b8c3118b630f4372936325aa311a285c50b01b5268e0548f9701524e247be849923fe4c9c97189a2a7170b7c054938a9f8b16d416f80a927124d147e25389804e4e224d1c0a90b6a12644d182392746079a993d26f198e20d465951ff98e232149938c80a12b19d42da8499212a47fc62d8c59268a30f42dd9307236e1b240d283c107921c3a9a2c6dd0e2a1c1a8ffc527015216d424c91fea63f149c8ffd015034a4bdc0f450958b6a30c464186dd0e0e1c5463385b5212a045c77f47eb9e4a28ec33a82df05ba0b349c887eb268a47fc9d591a9263d4ebe166901aa63f126498f901b18994c7e88b849920361bcc373931f195a048432189b10db2490a9d5c5b523e612649d093ab2036312a9d5c499203616d48f9849924de143464953a1a03632e28ffc2df27220b349d091a9275547768ee850123fd4eae24c901b18ed4e862da91f30932406c63a53459e4a28ec16e80a90cea12649a293a118b616d49d5850d18794eae8db9307034a1b449d4c1e9274f045c1ba53a18fd6445c28693a0a747069480a53a1a74246a437986e7106e32f29d0c5270b6a47cc24c8c9f260e33229a2c5b523e6321497ad1a919054af63688372a5570d7c1874fc5a5564bd27bec5b5047e143c0f381af22ed08c607d823101b520de15486488fd702a42da84f50966009c28880db035e079c10383c0846f08dc0aa467585be0b7488b82cd09323df49c89345106e1fac7e28b2f0cea2cf241bc5b50dbe02a424c8837257a13fc28785e501b64e760d781e6a737109429e53918b6a1b7c38380a9233a1c649c5d2f508824aac9c4c0d309654bd627486212573108425952ab8b6a110422884b3005e033406b81b303d2079c097824ca09f03ec0f34f7d859a126478a92ab1efa406c8278b2d0a1a49bc58c4f7d89320b349558f7d05ba02a42da8b39202a49bc0d28b1d03ce13a411a51dd8a0214448ee81af01b54aae588901b1619459e80d8c73240631da8aac501096537266e48672966b108459a4f53864e3d4a8a0c26504ba188a74acafb25722c0a51dc2dd22aa3c949558a3b059a126474a92f526c24e2c90191670ce64e24363914117714e2e62d86e52716313c9c4914117654d8e37285bb22822ecc9c49367189d4d8662c920318c14bd69a29117059a126462b8c5f0cea1fac6284e959d2a455479292ab14760b3424c92f526c219cc2fc9362a6c346a49b0538b8ca645129b0ca3f024e470c64252f585ba4d1488b82cd09324d849c592030ce6290c2fc86cd0d9e049c97a538b9992320c9c587eb19754e2e34586e9202a06941e0938387921c329b0cc87257e290274ac499059a45549558a3b1d2a4d849c192031f8a19cc363938922822ba29c4c44726194e0e8d48b3ca6c71b3429e84250c414d8624c82cd1d2a4d7e8d48b38a6b30e3c9a6c20b022206fa9a4c6d10a7d4bd61bb854104d210943134fbd81f6148259ac4130c4128ee95591551e4a12641668b3514764bd47cf8fbd2036480c51a52f5859a3e7c16692f5024e406c8e18c72a68b13d43534a3ba69a28ec9ac9345269228fa9a2c12726894d6664192bf147928ee6408a3b23854d3662b8c5b18b24c9c6235349a64e28ba9a2d1c3190a4c9c6384b35a09e2cd295cd2b916112cd659c8b37164e4c9c59a5329a03619cc51993158d8e1bca97ad01b14611bc678c86f0a59f06947bf52ab89d24aaa965c4471f694b2611281d0a58f17ec3268616a583149c2a052bf8a4e41ca7cbc35b1f2d) (ReplayFast.packedGroup 6 0x418c1f29425834a508e1e483c6a84336bc55753cb8e321c6c3898b932796324aa0fc91904e24ecc092541d873e0e32a0cc16b21a104960928b39283246a46d78b36a837085c1f554198e2646a459b541783760d6436254158dba4672910d27f0e19206e59f869116611a8e1b49220824b169c24c812510361a8ca0a901b059a23bc6d78ad2a82b1264a08d01b059a23bc2848ac1281b197499146a3965a2b2c44a86a29037126440d940d22ae1a14362850d0676504437c83a907d6504e112821f128150469cf8b20a81f503c3488daf1661503e6d78b3e94a7294c52c540da73e143459191450cba142456e4ba596461a4458d481b903236bc59548198dda2e92092c71b0e2604942dfcad523522b4a092c7130e32129424c8ba52036455c16683c5077e06941e48125164216fc52b4125859a0efc1ee83c9264e0c7c38c84b5024a16fc41891fc8b7f089481882e907d104961e4881b1032296452780db0d2a44dc8188f7f01ba16fc0929188974b2cb4351d1a9165509c65d28dbf04e21a8c50a940d15ea282aa06c499141e164c5069409a7565032351c91904e21a8c5458bf501224f1e24c84ba8d472bd413889190932503c35184990b265044a0491570d0a3c549d593c717e550266258c450dba13a4a045411a75612645438a8922ae1a149e3540fa3521a8aa06d15728071a1441b46a397f63c545474271974a36fc48c827128061a8c50189cf28162bd4517540b84de10cc817d02f0c351a8e57a86a2a80f290c2c98a3694031b9c37946a392322e946df82712806501c351849914024ef451a8a330b261b742748a2d281312b420f928694034eac24c89ff140e13a48ab8593095a1a1450084210c851a8e24c89c70d4612e2a03cdbf27b5500e4e18af5093227844eb89dd277b10cc80d84bd05d61fe2138caf512322e941389403024e29f49de809120c650160d283c4a77b4e046084a7d824e29f49de8aaca807126457a8a54a8032afc2c98ab2a7fb30a42c98c1ca7e709a49d6427184e24f560938efea78f190c2108dc0a59f1c6438d8713078a2a9c9678a64a72302449e3906294f329e48a2837906ea18549c8529594ee089452e427184e22bd659a8dc08b2717fc348866c84e32e942c982712756126457a91570d0a4f7457c8af727aa1c4c32486f905661b1257ad1f3165509c65d2859304e1023e047901a84e34eac48c849915ea09c438d870727e61b540478a3b95f24f5451d915684e312649d58af527fa5004047c43322ae0c7c25e87f90122023c12a8271252950069fe849927562be456193d522ae1a14a0086490d8a13a407e84ad2416107c0dd859aa8031c649cf8aeea7fb12649f9caf114a23c5604884ba9bab1b5c3834ba5923237549f98ba51e2a4ff46fb8a0ea7fb0b3424c94010e364ff480d8a0aa8030b3424c901b1b6a282c5b385a9036e079c10b83e727ef0f241e04f15974a24646ea93f3059a3c549fb8261059a4eac24c94009e2b126448c82cd1baa4fcc5d28f14a7ef2a2c5fa93f7188d500680d882f0ce231149ffc6850c914ff62d493fb836e1c1c36b859aa7e346a451a53bb89ea036a994c3d307813e7613787f8974b3e7448c93fd1baa4fcc13082cd09322e946fb9329277628ba994c499059a4ff49944ba5a75612645d293b19bee27827cec91927e24ff46ea93f3059a4eac24c93b11f3a4fea9fec71309d212b40168f539ea60b8a9fdcab718424fdc6584f9d824e0b3424c8f9ca7f317e436d53b1a76229529fbc26f01220bca9f8c9191baa4fcc9d9849927560b341308a55174b406c3388673174a1a142fc864a9bab00a40158dd495eb4ecc9f88a5594aa2c9c57a843327eb024425e53f39bae2cd4256914122114fc69d993b0a7df014405645938b260f129f6ca152352284a9f5d1a916e14fa61af8308a7cf0aa432353e5804202b29f1c2690c514f861af9362a7bf08941e283bf034a0f2481883e901160cec18553918da2150276bc1272779246648c8ed727220d7c184830b050a03c405653dd886612e29edc6f30d921b9437a90cb0a7a185451a53d986be09a418453d78abe0e2c324425f88424954256801f04be0334056830ca7ab2bc457993d18d22455a92ac4210c21246676b891905be13a42568027005610849e892549f9f3f3c31353d387920f929e8d2ff0c4218a42108293005d4f3e1348372a79b46a45ce53cba78e3dfa9e4d35f166d4f1e0d2906aa78b1c642d18706a78714e40de859a923324648e0c3610e360f4c8e053c180fe0b125d2cb27105e2c9248cc2cd1dae4eac24c8919174a406c5fa8c5b235231642b7927317652e96623882f188a19cc33885f914771a14321491994760b3476b9391093224645d24ba79df2150248cd01b277615bc2b584550ae6054c1248919174e4ef62198542974f280c5ad8ba7181210c49de53bba0364eec2198543024e4efe77a8a3ca77730849d98a02974b28ec1668ed727564e4424c93bb0ade15ac22a857302a609249978ba51f3a2e3c5178bd5191e10b49dec2251dcd2e9612489ff16b22e9460282251dce3ba423e8eeca7774eec65893b3145d4eee33986cd0a7e049c99453b3824e460a51dc2cd1dae4e4424c93b323e6168c2b78a3b0ae63c549dd8b1d13c24e7c56753bba0362bc4997842d0a854ed632e9144a767126476b82cd2752))))) (q (q (q (ReplayFast.packedGroup 6 0x9a404582cd06190496047812514ab2cd4259850109610496092808f14f229540938a7b15121bb40938499147629f4a104a3b89d228ec2574a89824e4ecc8e18c8294fb4e0454b926f154529ee65993811571295624c8b1116722c9c52a926f163a28ec2b48b37276a2b8a53cc08f03824c544e64a5da4de323a505cb35240d27fe0d283c290330b34477412593c2023c40c81c113c24c54092808f13fe14345054a3b8b5a47ca505c1270932282c8ab86850d224e0488b849909d212cc2108643154249bc54a4a0ba22e126427484b30842164c5058685206619b2505c64318de49bc6464a03992649bc63a49ff93fe07044f09315024a049c04791170932280c50581270382445c24c91570a0212cc016802b0042107c0ab82971476142452e826f10f2341c77784310c5a4a1c5f14a5d824e4f2a51dd2e9264609bc517c50914e9283e13792e89417470c63b4a0383821c4c9d082cd24d247fa4ffd3b30249278604789cc905f406c4178cac939f1c241f24919823e25322c0c6d50c8504960478125139a445c24c88190b02455c342891909d212cc2108643281d246638c871316422cfc9378b14824b023c24c891907c22734a088124939b13a42574919811e049448c940d139a142456049cda73e14242868adc938f501480a49198382126425784b101ae00ac80d82cd26c104960478499024a160440ccb3522a916060e08b0d165a149c9378b190ada4cbc29f41258962104c21086211031023e04781250cf219ec24c8df70b022fd45078f15151516060928df7011e160450a8677141612648ab89190d22283248cc6771416126448c91568b031604092808f0cee1bf424c89c7139a3c5433c8db117f1273633b867b09322a3c8ab8a8912331a1448c49c79b5e312a2c0c08f024a19e424c85811e2a243e8d48bfa8b0319ec33b86790b024eac24c8a8f22ae500c5444581a3523132047c1250cf219dc33d84991bee023c2c08a2f13c2273ca058a028b0319e433b867b0e0a160452a8127270229f22c0cc11164e4e44556408f8932160448793bd024a19dc6fb89c7011e4f6c81e49cb8f521eda487c581011e04946fb89c70cee19e44ff826f06f2048448793db0ae628124e3d3d5011d16064e5858109324f72493c433174d16064e581250cf619e46fb808f139a19dc9bc87050e022a044e381272786126480d82cd078a06940e58597024e297494a8a79043e29fc2c089269397049433d8df7011e19dc9ea89ca939b19ec24c8a3b14f63b5c4e6859313a50e8e47783d30746507253dc6790cf629ec9e88a80947719dc33d8ab10b262aaa4fcc64904c227e40dd83c493f30a9c2749134811f27e404781251bee12646eb93bd0cf24eac33b849914764cd448c4dd78cf219dc57889dd0122473a2cbd32911de165c6eb91d3250e00ba8e7c6790cee4f1c57849f993f2023e6fb81250cf6126433b8679138629440478a4894a719ec33b8a510bfa294c33649f9824a19e433b8499239e126409289f909324c0a4fcc6790cee27e434891cf95e64ef459249f995f24ef459649198cf24eac41b4271842e4152092c2710b4e47cc09289191bee4fb248cc12504e2169c4fc89192786142436f84a710ba40bc26086210db20a3416b4bb387d62ecc17a502f8c52188c22891ce93f309c428682710b4e47cc4fc4bb383920de2544ca8727a22a224fcc91904e2169c09289f9205e4f8c6238c59228a19742848bb2a7c7169c25284992352312c44d941716dd4e2e1b38400a6371f348c8502fa3524e7c62049f99612316c5478c4d188609bc97489f918c21b748ce939f16e127e632e85091771271611283ea824b09c42868124846f09a4311412584e2169c092850923e6169c11b48338a7e150c368842527c60dda409c425013108de36f85850a624b7498d412584e2143411b812504e2169c48c89c5205e204ca1593fb13f1204e2d3902f093220cc2d3902f094a4ec4a0a826f10261b748ce8509271621e2409c499102627cca0bc71b233a1b5c8ab859b0d0a505aa0ad1f313a14ec68f989e4a05f40bc9fd91f30e362e4a817c9ed282a28ca4e2c237024a09c42d38919138a509c6fb89f993c2273c137902f086214244fc49c5846e0494138891909324ec4419849928520eec13789c5286309bc43c84310a1227ec37c8379075250be090890c938b1c4c43c84310a1227ea1ddc9d10e26271421885430df204841dd8908a85327944ed871322ae1a1436286f906760eec48583eaa76337dc81ed41f146508de09282371bee4f6a4e2c509138920ce9d78dbe846f04949d8812504e2129448c8499046e17f433982cd281a36fc28489d4846f169c9e189dd106606dc6df83c106620f7c17180db003e027e04f81e7046e07a2092c2711232049481e93b3285150b61378fc8a853049c2d39427270250a2a15c71b0e262e6aa14d1f3156d509e8f98cb0a84332c4a0fc7131b5d5076130838ca59f0984a0e503d923209c4092941f024e129424c903d20360b3447792cf28424e046d78a64a843049ca1393cb9b5e142453984310a854b3e0938713259e4c9c1df826f07ba21e421885090a2221b406d503d824e169c25293cb284250a499483d323e606940dd88e303960d6481e54299b5e2e4aa10c5a7024e4f2c24c9421284f049c1bc83750d9e19cc16682eb05ce) (ReplayFast.packedGroup 6 0x16942958a44959b31c4047887b024a14ac2d293c30b36274c5318acd1b76281451489f313a209bc43c842f13f615ec2ee8229123936ee047852b0b4a21ec9e1859b159a31c409289d314c612646f38b5f17122994048826f097a10942178dbb0a9e2d442bd824912ba053c1108de29bcf023c29585a510f64f0c2cd8acd18e204944e98a6309324e7c5538c0b04de024425e8425085e36ec2a78bcf0af609244d3814f043e378e5448e8898e3023c43d81250a5616949e1859b13a6298c5578c710a1a2e4c43d8a330a5616942cd81a519263dfc6dbc11d109531c65c98a33034a2b3460a8a511925298e0d2849914ae298c28689e516562b4c59093a9044a072c0e6811705d6153c5d2c42510f1298e4f28ad3034a2b3457b8b2114a302448184a4590f2162c1bc49d3824a023c5228a5114c6023c43d89d294c714245318b8d174a283c32e91a916a52e9653393b514b52e368d48b9494c712645318ac3a352432c37a826f0cba29d2531c50d0a5616942cd81a523521bcc5588c950d8e0894818867305d20faa528c08f10f604945228a5113a74fc48d490cb04de274a528c125148a1264047852b0b4a166c0d2887b27862b345288a630bfa158c8d48b6126322d4a531cb59138e298a528c08f0a5616942cd81a514a22b0c59ad1a9219609bc5544ac39efe045c2748de694a314ac2d2859b034a12645288c05138e2a7a528c52b0b4a166c0d2822520620fac8d490cb05da2ac2522c08f10f629144ee89e70dca294428489d50cba1bba528c08f10f61264528940913bd29462c989e6948b0494047887b0a5616942cd93c3148a29442848ac11d262b2a528d39f0a1a46a45914a45834a12645668a51273e2b0c4e38a44959b13a4256802d004e00842bc8de294a3293c57789c7812223a625e81cf0b17109408b854e888b2bc40488a50824b049433d808f088a162a417c3dd077d162e33d85a50dc24b52092c67b011e169437093c5278621ec24c8125105e2e845c985fd0ce6455c16686910b162e5a425c567135d20be370852b0932097c166858b10564f7ca03482b994e164c64c458b8b4a14ac37092870db612b430780cd1f82442212fd3f90ce50496092808f0cf6162c24c93ab105621ec2d293c3105e4eac24c915720361a14166883704be3872417c5a50dc214ac24c884b0b262e3494386db095a17e430780cd0ce600bc6db82cd18e120ae33d8b9522ae406c34282cd27b24ba432788371731162e33d85a50dc24f14295859b034a4f0c43d91a90932162c80d82cd077e0f241f2833b06120c2c1348db706f2033408b8de68b171b8424c88e9192a28d49ef8f7f20620894166811701160fac417854f06763fa423041258cf6023c37093c510f612642c593a915a62c8409289e48b17271c047887b0dc219ec9e285a50b164f0c29584991056164c59a8acc938f19ec04785a50dc24f149e1887b0a5612644e388311632455c80d8ba5059a4a1c36d84ad0c1e03340178fc19b6e31c6544830c938f19ec047887b0932271c7e04b35a50e1b6c256860f019a00bc6db92ab1513169429589d780b201542a749c78bfa21ec80d82cd27be275c98c856313a9162e33d849915aa279c5968b232036049616693de811f023c4e381250b1629564d18c5893c319dc59a458b8b16023c4e3c4e925450ee61dc83670585163e63882e28b17162c4f0808f138e4e242c784f5096600b4544851114a92a261ea8333077d163e04789c7024a4e2488b849909d21444259802d084229541ea83bf07820b3413081a50c9637242c74a5581b60b8c1eb83be938f271c8d692f6938f0d8454446758c9e283a2c7cc370b2630ba2c5c08f0cea023c8aa81250b1e023c4e3858b14172dc43ead1a916dd162e2fe91170932162c61a8c611882164c339915718a60b3434291b7260e069429293d70785162e51d8499141617f43399157059a0c7c2c587d3a352310a2c5c6ad0b1616ec8db9425226d162e31586f30d921f4c2c585b90d351f4e3ea879f0fa61da436486cb0b1616441ba91fb24ca0f9a51dd1a9186d271e09289c694370ceca0d4a0b9c8646a462a49c7989a46a4625458f811e45540478675024a2bf40478afb161216ec58386e509322bfc387901b07920b342c783c68ceb19dc5054125824a023c33c89cc87774a3c2584125811e049451d8674824b023c1dd86750e261b74092849914aa271c50d4a558e261b7451f89c7a1b6273233ac08f22aa0eec047867514aa271a638c60b22b5271e24c89c718e247fa22fc45f06e547fe59c8ab91dde3322638d2f524de28968d48c9e943728949378a1a94bb149c50cc4330a79271e6388a5d19650eee4e38125011e47fc52a8a3b0e261b743768499139a436c50c84c3276250c41dd4a19944228d49378a18a3ff271c38986dd011e1c1c4e685b526294776218853ca39f28d450789d2938f271c04791558a1a273281ec05908b5271e0478a55138d375e348922e964f06949944a0385520e324e3c675011e12644e38dd723522c9c5014dd7a22e12648d48a0322ae1a14348883718f9271e24c8dd7207a45544e393a0a2ab1bcc36390150ce6069489ac2cd078940f66458c77153a3bbe13790ca9baf2cb458b8b27a036271e16689c695134c0416e91dc8ceb023c4e693150cea29ea53ec121230529ee1af930094f3)) (q (ReplayFast.packedGroup 6 0x217441d885e9e2f19f478b902e81a719f42e980d327c6442216bcc6b0a4e3102047c67d25aa21ec0db81af21ce06cc2da867d0dbe023c26c80a50c4218a436c8f0105ad03468a080d0a7f3009413382e101b5034606893b4a7c709ec81753d984f64ed284ac0c701a6148243dd09510f64f629edc83127694e4604584be90f716cc295887b036e167c2799390a7b3425422984430a5238749b08819276a06bc06993cca7af17fc343866ea12b425429581b726c220629e8c6470c860a9c35350959c3a16cc294854f029204dc3058609212a442406793cd8ba63c02068c0d105c54f2e0d2911ca78f2c2c57790cf16394ea69d483c1040e07929dac02f276306cc40c5323a64631aa9d4c1e503d203b41265207a40e13629d3c32705c54e8664e8aa3256e2e129c8c44d2713104c2565379893648ba9b0c6df0c161b6a991cc0b262b126c25c530789363882940c5ff0d224a048a453038d920f24337858d13ff0b344ff52f78552181c32251ad8a4a1b448d652f58cee47ca84ac5b30db2182c30490950a9d4bb69e78624a5ab447431452cf8936480c16683bf07924552951c1171fc94a5632b9144a51f08541e0526f8dbe19f486d522f8b7646dc98381a50d9a1b24339870f239f0b34a1151ada74e153a8adc6cf06e54556344866d0d8e1c321f4c3c9042e0fa289bc3d3259e23ba5d9c345176544661e48a0286ef0ddc179808b25d9426608b821703c940c6659843318453fa62dd85d69f83197c8a24f1581224b2277ac34513893a4e2b78c9e906719f409388329d13181c3124e438caa43226f6c68b195f0d1435a4c0f9862303c6274c7191de0f4ca0e4c198aca3322608c2ed06f1303e2dd936697cb2f9432c865f17a92f96657865d17c92bce2268af18cfa1882555c5bb0e1d165e0478597213129667778ab88b2f023c2b08596949308840e54597a83e165a4e3c67923e5165e0478125149229642d2852b0b361b848ce867b034a21ec24c8597184228f44e38ab68b2f21ec77a85a50a56166c0d293c30dc216948ce867726f219ec29584990b2e46a44e38ab88b2f1b846088c23228a193c2cb8c1894b304949e48125011e21ec52485a5278629645558a3d17364e7c64f4aab8b4a14ac2cd887b1dea2ad49e681a51efe04748d489bd0af62aaa55ad1a91941296652c844910d2104c229802f0c1614ac37086da94b3278425680d30cee296433b8a890c512aae6648cb31e4a2fa2524c08f0b4a14ac2cd81250cea21ec28484c10a9e045c0d28a491d9e28945558ab5273e2e6c5c793b516992ad68d48a3c95572e747bf8a3e944b28946504a49811e1694260812510f6129c9e18a490a561694260854f0ace053c00f92551c39292629585a50a9e14244348679278629240a18a59805e294e30586209493169443d850910d219e49e1814f151240ba092c08f0aca0492516c1d7078927e630786da93bb09841df4125811e049484c48e995aa2c8c8a5894c90330f1488c83c08ceb1b8433c85b1233911161668672824b023c37084990a56169443d859b034a04948ce867b0cf2111433a89e515ee271c52b4675888a023c2d281250dc2467433b887b093219d440c8a328ceb111404785a5024a1b848ce8679275619dc6f693790cf64f0c43d84990cea23a44ee8a2d22ae1a144fc9400945b1b842d2919d0cf619e453f849924e629ca4eec08f024a11142d293c30dc2467433d867926f2126478a86e10932165c9fe48e98b4a1b848ce86790cee4de433d93c30932164c2cb8caa8ceb16942958499157e30a465c826f012212f4212842f0a9e2fbc2ba857b194e27040a7822100422a24256910f1d11111604785a5024a1b848ce8679275619dc9bc867b10f6126433a844513ce164c4ef8ab513ba4ed44ea44458cea0494047852b0b4a166c370919d0cf24eac33b93790cf6069424c84450bfa23a45168a53156a292498c8a46945b1264047852b0b4a166c0d286e1233a19ec33b8679088a4eac9bc91570d0a1a444e38af313f24ed456b48e98cf219ec57c8f1514b1111622288e915e119d6092808f0dc216948ce86790cee4de433d93c310f6126433a8aab103228b255ac6b913f128b637084990b26165c5164aab8b4a1b848ce8679275619dc9bc867b10f628d424c91cf22ae193c32e8685147227e44fe4675824a023c33a86e10b4a467433c93790cf614ac2cd81a5278612642cb86e1233a164c33c86770cf62aac40cc81920352aae60789c7155519d629585a50b361b848ce86790cee4de433d81a52786126463885970dc2467433c867b0cea3c547218ab48ceb307c33a8a8098e3305c4e38ab0824b049457a808f18e204942268ecf10f612647e08e93280d3f062268ecf172e164c5d04e938b4a1134295854f0a1a045c2cd81a509323dfc767882a9bc7182c6ddc27b0c4531c6092808f1b76378c2268ecf235231c26f1c08f0a561694226854f022e378c6f3cf190de5378e047844d1d9e14ac2d2854f022e21ec2cd8509034a14346f18f7f13aa44e44ef4de3963644e456e4dbb95ea0492638ca0117312bd633b8af4959b1bcc3738c9a94c71b943738c1e93a7182c13f8622824b023c43d81250a5616949e1859b13a6298c6388acd0a1a36ec51489f30bba08a42b3891c9b7714346dd8b890bba08842b3895c9b7714349cf8aa704de) (q (ReplayFast.packedGroup 6 0x4d74a0048139e2e10949fe867d10f630bc8a08c37117a500440951419076426278bd3fd0cfa3c5a84ccc5518be2ee432a9140985f19f487381a527fa21ec84c8c2f279a204e3108813254130be9408c2ea13316ec9ae94010b1a14949504f7d855e191a6f6d41f284d212611b9427181e21226ddc53f21321762607d427181e15bc30392a110f648e437e86f90aa2191c1308385077d303e303867d27fa36ea424d41f10f64a6464b81a51092303c6f68c231efa32126f6d2d7190231e45bc8ded152d4a6633e93fd21ce4a6422393cd0c414a6633e90e7034a21ec424cc0f25324b5c6638be9197a19544245299990231e45bc8bbf1c862a5a8dfcb61282a2dfa613cc27282a32228a0ca8f228231545b88c5f0d0e43228a0d281253231445b490c9868a1aca84ac01f0052034a424cab9173a432466344bd85d612f211bc849046e509c43d8c9790be447440c8625003e00b42b7845686870d0c19e80c4980f2fc461f92cf18552f2e24d859292f31a1c64d48498cfa08dc87346438cfa4b542289094846f509c1d181b703660694a13887b046e212432189cf283e25e45488b73286231a24bcc527219e21d49408c0725ba2f2c37e86f9075225e25e5c607261a188c91c92ff08e6096c32349cf981a505463649798a4e433c29f812112f1190e6158bf11886433c24d92cf0d9a164c61f866d187619dc34286070c863b3c9d6856f08ea1e3a424cc3d18ce30242b782aba4da2f2a11bc1b7284e19f42da93fd23e650d44e782ab109206dc9fe867d034a2e2c46b8aa918da0d14a0090150d6a19ac11b90c6909319f40db93fd0b6a47cc4e782ab27b2325c940943110922e0ca008dbb9b764c3264bc81f119b50049af862085572334a008ca525424a042998c97276a0aac8a08645077e0ce48df49cf8b6a19f48f981b7034a319c5518ca1170a327429383450b1a273c35a5435a84e16d433e91f310f62a1461e8b65286730fc6219431868a1a2435a53d9836e4ff445394010cfa1884311844127b150ae94781e7261e03341e28db52395509e0479421836e20642989360a78f14c436d458f89e612b204cc3c507820cc42c7408f8132023c415cb1523522c5a047c09910562cdc0478af709362c849178b3ea6bf109441d482b811e0264415935f10f6023c04c942926372bac9bc8b08905721ec21ecafd0a4e2c8c58e8aef278e4b3c0d28b1f067f19dc8734099811e026421e882b18d621ec61a8c8b1536320c23d88bb116e184c9408c7d25ba149429e84251d9e321c34485dd0bae1ad435881f50b7a03a419f931b0cc9505e1518646a5f70694976c3c504c22ad61d2913a90572ad4293853f022e20ec21292ed1056506c0d294329057302c653849b259e20ac7678ca2a5db327c5fbcfe919912ad643d9416887b10f455a915f17ed4af69408b7697ef14f421291a90de61b2c3738c7f0c0e4bb255ac87b147510f60478099087a2ad45fb8f7d8a4e20ec212853f022e0484a1981a525ae433c2b889bc97ef149c41d84250a7e045c0909433034a4b5c2b8897e956b2ad42938bf70936433c0d283c5059a19cc3678f7ca23f19dc9d64f7d9032007c1ba81172862439a5fbd1a918192fd633b862890e3181c97d443d887a21ec4d1849b10e206948af90ce90e30f141668f7c887b447c43d843d17f5112e11483ea887b21c45fa86e50b761c2c6eb868917e62fdc7678677089610f49ec93aca23f21ec5f88c4310f630f424d888d259e164c61f8c3b0cee3b3c9d6844b087a09a49da911f034a4af486740998132023ca109427285250ac58a54298a4e50a441d853f034a109408b943390be447440c8627003e50c63829216a8572bb456d842d227214f4a078b0ea8534b5c80a8af909362ce2a13caef15ba508e9368b0aa84321ec5848afb1fd22bf2a03c1a521cd0266047940701314c8e090897098af302c16b8c6b219e327a04cc87b282e02649948c71034a0e84991941b18022f0c4cd842d26d9026643d9417264602641308c57283b217c88e8819003e00b422b8624a42f07940f480ed015d315e0d283bd28362df48a59217133502661e283bf034a0f24a0d8c011786315c216809925b9506e96b90151852126c664532398162f3c64f842d2645505e61a8c4118b22fe424d922f18c1505629390cea8231a24358458f8b1e0b8ca05c01f005a115aa04c04d0589372624d8dc8a80f023c43d94070cee502ca04540f8a4a4b72a05d1a90de61b2436586e70a7a0dcc21282690c4a181c531842d17c5502637a91a91772197c62f5407a80e1094a0486f30d9214f296ec6df25b9502643d9407084a023c8d48bfb186e4c5462d5407a80a47b2a01cc6d280620ea96bc52725ad50161468628a3db47b43105403981a10b45e854018c1618249da51eda79a217a6ddc4411b75425642f867d0c42188c220911f276936ee9a88dbb27693c5e84a8a5323da4ed2047c08f10be19f478b408f8b6a1b7c33e808f233a06dc0d993fd279a188c3108441088e09ec88493b5018e14829fec5b50cfa00840528451240d315e6458c8325a631f2607cc57181e316a9e6c1b3035e06dc305860922124f349da53e388ee192a047c67d011e439e42f8f17a23a188a42fc60b1031034e0aa93a8811f49bc38f808f08a2111c220842510f606dc0d781b301a63c5c13d93b500ba) (ReplayFast.packedGroup 6 0x30dc4974a6b926a4a642b29059076a30c48a092d115161a246f6856f14d545061da85b51b7a085c11492e122824b5a970c9891c420e7456a826906f930c661892d5952e1a246f6856f14d930c66188dbd0452265c7c1856f12c930c661886891bda15bc5d652d18bfa1a244ffc5bb0e224b5c33783c913fd4af60908378a53324d482c8fe923d948be5b586891bda488e2b78b42a3db2de43448ded23af15bc5a249358ae624d256ad0c70cd632ba49acad5126a2b541a28565237e439c4de8f830ade25ca8dfc44b131d24d68a58934a28306941e281e7059a022c8325139953a2674873c34508952b562b9905916fe2e74533895f21ce2b54507865b16a6158c9718b70a1cf15945b88a95952a470a617c269185d4266212861a8b073214507865b0b062f1284ac689192d0dde13783769e333c643875059836e1b747e0c5311e2f4b4440c4e958932406a749c13b014a07a2496d14b1259390e8a589929bdb196c3584c978bfa19ba615ca61141e2dd2613c05327692fde84a88189607007c01481548a1713f42854ac580da488a54ac117118d297e1149054939f10bc25c8879093209bc52f8a6111af16cc0db92e0919310c441d48c588664c82457d11d185d228600f80291091226e0f281e7009e0552443c97f24da25ca047d421011d220e06b851a90f70d1444148758a660a022ecc229125503461cc837c8133035c28f408f8132176444380d10dda023c04c887b115e235c43a88a71192126c2c99351118921ee43d888701a21bb4047889b188632944509147171522865548ca1068a273c0d293d30781226e8d480d0910f02644438509110e49bc06886ed011e451c38f488781a21bb404788872352226c8a38b9c9137452c09e89bc910f0344376808f110e46a464b914716fd221e43d80d10dda023c14a91a910ba2fec450849b2802221c25c485d8a4e14fc21ec11701a70e641bf40d1813203440698e92867f4e841e4889b077d034e0688a9517ee320a068c0d101322a540478a9b191622e406988af190d034e3448caf228e2df2068c09901a60cfc21e93fd01a2217404740d18cfa111c310860b0c1203449ed443d867e026421e808f1816234c4578ca7259e328a21ec87b01a6233421e489b84c20e741c6488387ca0f244349414867f0cfc54a9147011d0cfe04c833f0bb3111c9fe867d23d90cfe43d85d9152a2e8455f8c61283606941e0833f07924adc66545d9813221ec54a808f0bb22fe444d849b1c4222bc62e45d9952a023c2dd80990a4e176456288af21b2220a2ecca95011e16ec710849b0bb12b1629390d918492a562b78098915f0a54a008677067e4dcc4578622920b13cc25748cd87664162457c1b323ad221e212828b0c490266562808f228e0262155c5330db502661558ac50132023c443890517a1221e8d4885d91a62332155c2ab158a0264047887b10ba2332434c1a507810aae562809924de1c7c04782ab10d224145e24869958a023c04c926f0e3e0aac482888685570aac14a8869115e241602e88cd8cfa439c0d98295280218843118441050122be41d86f3084a1b9c7678be290d319f448288cc9027045c1bf42ab8cfa501c96b4099958a023c14a887b10260aac61e8c4318562fc49678c3f0cee4a0404c8c3b03662c0a155c813158a500c457886905563022457d1a918d521a643d8ac5102650740d294152352302a2eccb5f0bb208a409e897c902721ec562808f102621a47f48b63027a0642434cb71229604f44c7481390f62b14047941d03660a5436f8a950cee48e44098869115e500436d48698a4e0a5429e84250c4221a4a004813958a023c4098c2716fe325e8a5813d1339309e562808f10f6204c4438295283a06cc5818c2716fa44e45bb4c27811e452c940813d1329221e8d48bc2902721ec562808f052a50740d98a950cee069496b881324da221c4664a95a83a069454a8c2719062efc6428fc11901309e96b8c2324da204a54ad41d034a2a54581c6070dbe1aa436d8533184d2bb65368b4528622f02409c81317552bae5758afb1606126c74a4ac5a6222bb49fe85b525ea3c5c22080d101a621ec64b8a4b16062c1458494311589325e9888aed27fa16d497a8f170882034421280d310762c4458b8a4d162650c45634c0f8b76069489740d18cfa03441e281b3181e30be1ce837c981f4dac1404aed985e034c5768c0f15dd2bb643d8c2f01a62bb46078aea95db30bc0698c97181e2bb264bc0d3181e50a261bc2290bb130be98880d310f612d45718c0f852a21eca0e81b3279a303c9b58c2788ae0a043124c0f8a66303a409d4151025303e36f93cd0db50a560a3829507052fce1d986f895c72b8c56e942315f92b8e5f9885f896a217c98d8b0290bf49b442f8ae297e72b1c8a58573127d217e24d8527245e49ac574484982aa485a409d2d724da2fa2069c371284e4c4406946439302112c6198345150508de02981e88323452c4c040d3846e06dca1385a910f637dc9ae864310be4a8440c90e70a72007c37e942b01a6485c0c886f8846f303c6f68849046e509c409887b192e06942b78a9597e62a545e28c8918fe2a747218b7e952b4af49408c7b28622a525f9cbf32132309c8df9415183e2a047218baa97e748bc2dd92d70936375c5f94813a7fa19f46f68849046e509c40984470c42)))) (q (q (ReplayFast.packedGroup 6 0x24d61de8394925b064463081b7114f31641e2881925020b34130826518a6444464b485f84c20b12409d0cb1076185437a46a18f761d02321c4330ff224b42a1444b859a325a1d7d2e90d660b9c64b42d386260b4a1d1c39912f10cfe64f8c6b154e24bc605419187460644047833f191e0ebc6029059192a318c967941f19210ebe0c8808f067e2e042da89c70322023c19f8c91153e0e768a083a712f10cfe1d18191073a416419f8c0908962974633433f83220e745c28aa3067e2c742da89c7193a09bc968433f875e0e740c8833f1812416463388130897159461e433f873a06442da89c7067d0e761ce844b20b2064404785650c862a4453b86a110762a12321c64310be24bc577826f10f210c42b78ba290bf2c2c7ce8bfc8c872fc457e826f0ade21e42178bae873b112c82c81910aca0e741be837f04d2045c43c86f90e2615bc49a885f2386301a225c3a30b6a271c0c8844b154a25842b28a848897229c0c885b5138e112c58f86430aca30fa321c26f138e21e4218856f1799112e45385b5032215944e38643089609bc57e8f8312eb15bc56e444ba5d225d432d86850d12112c41b8bd08c8715bc321497993ba0e324bacad522ad229e2da89c720b206442b283af114e2a9454289619f0615bc53748a78aca16d44e388a712c22a5461f4961914e159461792e90cb6258456a90c722ae0b3434483c52746310a453c6dd114e31b41ce837d06fe377c2999287250231924b0c56f168d24d66368c0d14ba310a443d41f18d121ee01493b090bf2ff42178bba8c872e1c5648b470cb6283a2c1c0a50a8d112e94e8979194906469888190875f0ebc97943b580aa47a21d4c5b5138d06460479059075206441da844b1fd2305c2b78bdb24da452c62685671361112e2b98e42876b2e3c5ca8b5926f22dd20c8c1911fd2112c2c183a9076a0644321885f0ade159453a926d151d217e0c883a9076a190c24d93bd0ade159442f8bb904de10bc43c464395f2308c540826f0ade21e42b28bab08622fea2c1d41f198d06461da83a920b2160c0c8914b1505064682c844b10f641641d4844b076a160c321856f0aca15cc0c887f904de2b8a321d41f17fd160e5638b5716f22984137856f168a1fe44e743b587520ed432185830aca221c2dd8935150e4de44c4856f24da25b249acc3712ea15bc29391dd12c1221e2b283b52296263c2b78886925f126c9de4583a0b2112c2c1887ba83e32022c1d0590752112c1da856510f6190c2c18190925b045c134838290f721ec5ff464388960ea43218565125a2d6c5b5856f24da2d32496c92d093629742b79273168524b65ae887b8e262fca321d05907522d5c5bc856516c6160e2198c2f10f1112e04783a920b2112c32185831fd221ea459c5bb077e0f141e481a50e1e22be364858c90f721ec5408ab9093612e42198565151d21ee1a2887b167209bc65786b71bfa1a1432d8cbd106e2fa243dc34510f609bc507865b115e1fe42b28573237d22be2b78baa90f71ab457c849b277a15945754583811e41641d4844b0c86160c96a834510f62c441378caf0d6e37f4342865b18f22efc41bc473106d21ee35686891bda15bc5764583811e41641d4844b0c862a7458b85832271190e3218fe916f22b1c615865b23ad190e5b08a6716fe2e7424d93bd0aca2dc2225c3a920b20ed422585650c8630c443d88af150e24ba457c6891c4237b424d856f14d121ee5268dbd045225ec4c488138a4e10cc1ce88130a81190e2b283b50c8621ec5408a5d151d21ee6de822912fe26f443d898e8c870ed489c444b8aca112c8f6922f0c8629745ad46438d1238846f6849b0ade2d02225cb6116fe29745b843a9a0b2023c2da89c70c86112c65b8b9118e616ec61b89ad0ace0ea46078c48889715cc4578643011e416449a88b31516112c556834514d9112e04790590c8624d4496808f11662a2c344834513fe1594225898495172ac487389b0926b2e3c5ca8b750d1227fc2b28b66915f190c0479059076a159445788b3152a24d2543c5bb186d27fe2dd91af13fd24d65438c4d2862311a459ca9321ce264a457cb951fd22dd2321c57320b216d44e38643126a22cc4578a8b153214ec54b4a998b7616d44e3856515312a2e4ad8ad10aca4b8c5b648af8b6a271c2b283b520b2190c49a88b30b762a2c54c92d7034a22ba54ccc3713152a2e2da89c70aca41643218935116616ec5b683b3225e4f2c1be48b3953232044598b1304de2a2c55ec57313312a2e2b292bd186522ce45986dd07660df41bf92811bbe31ec535c41b267614cc944860d084524d66448abd198e24d459e826f10f2159462f84310ade2fb249ac565152a317a321c5b5126a29ac3218c4f2532159454592d7034a0ea45fb5299926a29343214c4f926a190c2dd8a6b25320d149b38a4d14da159c62792d7034a0ea61d4913b04c20f12627cc4f07525062536c5b50aca29b454bd2d7034a2fda536c44b131129362dd85fd0d121c44981870a8c8729ac49a90590c86293454b868914da2a0e2b9892a94db29b454192e182423bfa536c5631bda29b2321c5730c854b4686382cd077e45061e492b68c874a641a28a6b126a416432191410896265a8a0c6891f06455c56a826f0ade2b6a321c5b5138e15943214a6ba53224d482c83b50aca30c42dd914114d6) (q (ReplayFast.packedGroup 6 0xf041e282cd0662143c2e58e951b891b4632d83ae8b1723245f6450f811e06dc40c9129004a036c25285c91b8913fe2188ba887d3316450c8c2084730f041f481e4843b193434383ae8323143c27f80da811f023c10e81910472324c8d48c948473023c10e8239032232c48d48cb2847344dc11c821d011e162c2b391a9171a452c4d8458b84720874047809f0b1646a45968c4d18ee1bcc97186e713620ddc656458ba352313442e8c76813f06dc298809f10320f1437191d2847308740c8808f197208e437088e310f61d9c63a9379182a4a0429489cf1955127e38d8359080d08764ff85b3093e08742c588b91545162e45989ff0ece127c10e85b30dc214a452688a71522207c2c586d11e2e06948678a770ac621945379295125a2a822c5c5290b15293610e88a71551162e2c5856314dd162e32e93210b160dd2453c9ff0a52229c24f48b3893e08740c88aa7116627fa1fdc60d07f52916307941693ff08e424f821d166927e603f82c6939f21944c4d28713f200ba3b3c6e10a5606dc78b449f8ece46a424f4767843a32843b385fd093e0874591821d02960e0c13485630c3223a632e8bd08ecf1d9c10e8c4310ba2c8a3e5c43f0a9d1d9e10e8b23130a31b224fc21d03222c8410e81910472052c1c185b311a621ec24f422b86e6069489e421d8f9646a410e822b0f96158c561422ba26e1f2c8d4822b0ace1d9c474497b873e258638d938a813f21ec0db85311bee16a41e088190b3e17442e783dd003e009401684ad013e036a496d28713f24ed245cc529113d22ce29488a78b66227a3e5d1370f95227e13788128f9708e429485670f9616cc37081910ece3c5c0d281af113e16ec45388b30b1a09848e983bd0da20e541718069019646b41ba824d2512045c61381ea914f16ec5698c371295227e59f881304de2afa40dc22925f1204e1bc8373022e1b3c84c854e8f9708e42d986e103221d9c2948f17036e2c5454d8c8304de29123b3c22b0296034a24fc28904f21b8c23790cd2512153a237c279051200ba19fc2a90c1a11bc323422b847246a410ed1370472064410e833f045647fca06849f102629745748af90a1220d459e449f953a0f5e7778b1684570cfc09e83d710ba08ac4ce43d790ba2dfa1d1c339066a192219fcb71151e0cfc7778b0886ef0aa455a433f827a263c115c22907ce0f241d1421d847206dc88e821d157203447778b38843b08e410e81b7078a0b342d4901b0932167c6e285250b6e36ea10ec1b7078a0b341e083c9223a2dc44518a8f113e316c0688b0904de431c507901b07ce0f94327822b043a0cf49758c96847308e40c8808f1972324c6258cb1250232ac19f897b18e90cfe43d88e3036e16a41e083c51032007c0168df70a624a3c2e7859f1e2e4abc25686e3013d08e619f819104722a9c45c8b2104de327c2fe8ca7114e4a0443c8c99086223bc5e782cd04c219bc23993fe867f064411c8aa711722c8413788d3193e329c45381c117120ddc19f92e90ff24a0443c8431086a2f3c3e582cd264e0efc1ee850a86ef064411c8aa711722c841378c9f114e24b43fc8c0a8473229c1bb823903222afc1eb876715350f5e0db83c5223a206413081b7078a099401683c107ae16a46fb85310b9e167c9fc9123095908e61bb88a7117206444978239093e320c3b3cb2725ad127e0c88239038223bc16687671036127a3b3d329034a4b5c58a449f84de21e421a842b0bfa406c337926705de1a5407180950e821d9c3dd849f0b764b5c2ed926506f108e659f8c8b04de4b8c4e0823911de0f4c1d082cd07fe0cec177492f836e4ca21bbc8a7117206444b08377157e295c55b8a9b26f227fc53f86850d2216d496b92e31566069449983c1078a447440c8e9310f60f7c1308265013e192c23b93f886ef064445388b912c20ddc6648b3719064b8c96b92fb13750dde0c888a711722584497928110360ddc6008c1d12f727fc96b88b30d0a0694130864504ca20621bbc191114e22e44b0892f10364a040e08377034a4b5c58a8b7d04de283c43c8431086a2f0c3e582cd077e0f24896857113351f2e1379267218e0bbc33380e3012a1d0c3e543778322229c45c8961125e21ec1e2911d103209841bb481ba6f21fe41378b1486ef17f41e282cd0cde1a141e083c904ca007c94085b5013e0f7c9fc897b0b761c3c365837727c6206a4bdd3e318f924be59f8ba1191609bc971892f10f22704614843117de25ec0d2901515aa1424665497b84de0f1488e82cd04c20bbc19d93c092c322e42d481b725da2fda496c8b910f606dc1e083c51032007c1328261223a16a404f83df0d324fe245cc6e3114e064445c897b125a445488e81a51312328c4b08c56931344740d28191125a31ac64f8aa711a6329c35686891f0640541d78bcf0936193413c8289181632649da860d08de13f49e8497b832222e464f8aa7114e2e244c28c6b067e0344134911d10f206942189015179e2b542848ca2917325ec453813d032226144c488b91736320c54389ba9173064494088b925ae06944e748b98dc622e463e839906fa0dfc5358dde939f4474068498990ba322a4c2c6e3036e3f024bfc5bb1335229e89b88a692f70f4c1cb897892c31c6c4dc492d836e447488a48a7832231046308b6f125a30d42dd88a7186e2634459816b04c2) (ReplayFast.packedGroup 6 0x18340174dd189ca374221cc039081a12dc21c8f9f81be01d27cec5bb115e1c2a777c3390d4d3b662d586e126493a662c381be9d2b1c1c2678ebb01fa1472749c3210f9d390e20784dd08cd38e601980729c13032406b851c9b7713a49c44d33812224ca67fc7690ee1306e12a82e722f100f60e2803d0129288e33f862093df288c48b822913dd2e2e0248c1a945701240aa49f581e609324d4c62f268e1e143e4866292bf403423380118022005c8a9491f923e2e2c4af822113e9247e48f8a2b043e26a248fc229044a247a65ec7c30b3e166c31284130b1d329633b923e993b4d0c160468f8d1e16f43854c8f91660efc906840098f3181c639c47327cd183630684750c8d31960a5837e8f871b642cd859f0842163a279c5a923e512ae27984aa8b8b17140d487690f85317e7b182eb1cfd316e15482c2872f0e5c1bf4bff8bfa2ffc30c4c57898e49f2627c3151a65311e16e808e9867080c07d91769863077c3834c2f80be47e2615c0350206070c07281a9162201ca613c1ff1bb9308e07b8067042a4892608c32f01b5303626e840f08c9302608181ef035106161028185048d301e1fa870682cb07fc0b24bdd911e3e9c3ee48d3892e03dc2f08a68911b03c427484c7015a008425545238b4a148a431c0e700e920c607287dd006a2f723f8cc070fe2158c43147f1911a20c49ae88d310c615c453e87f0980f0e649aa4c0582ee05d46fc4c03a55201d25ffcc9704d20b3418443618cf61c6c1b086c48d7b19ec35e830e939f02a44e748658b5221925fdc67f1f692fde33e921097e7038c71c4bf181c23822552c5a3154906d62d481b493a719fc4e94bd183e63b625dfc06127712ebe8c5829e97471e0439d8071000a48ca5cec08522d12e1628684ac96d730441f54b67850e4eb25b1c04901012d86153864496bb18846f192fe96b7015c22b4b5781f646d25a6c2dd078529be14580d090bb19dc537885d01520a1c955485d90ba29ba5a3c36905852d160b78390968746e41c74b3d89be16249bb4b3982ce0e4254ac67708a25012537c6771bc61b7c571828706be4eb43148623061e1824029809d14de29647dc8a9500462a3a221c60908861882576c5a915d92cde31486230c12115a59ac677165f114ca024a6f8e3629645374b118ed21cda585c23f1d312be60cc819705912bb64dc859f12b2083c06d4aeb89d2146a571c6770dbe2b5e52c808e95ab03dc1644a8f8b664334547802e821f043c0f44ac983d6079c08692b2958727fc93c4ab980ae05523c5c0cb0f152ac601781b30781108e2998422955b220c2e94aa58b8e41aa551cb330cae2ba2487c4430a5a153a0dac1b5121d220e064888294df29b453786c4954329bc53648758dbe1b6c36f927510e92a661e4838e952f05c41c846ab86721aaa27bc4f708f12a56884851a952716a429c81b51526163c2cf4a938b5226e42cd84ad036a44220d8c1b10b352a3e09b81b3022a07940c393a894db29b43624a8b806a01ca543c39102261b6a541c6230c12182c1c18a81826a00ba53bc5530db529be06580cd0d5529b6277851a94d313b428d4a6780c64e5252ecc0d093631b252cc5af2475224e44992310ba529360b583929477490c2c24a2f821e1b6a4ffc0cd01ae09324e7c5b50e6526e62d48598934704340f349858dce2e62496c09d03cd243e29c859a91c7173445cc1710abd22ce1ea8cfe914f16bc99248a1898a1c1a092c905024921ee2fe931890f3193c32c8b2e906b0b3441a4865836e167a012c0250ac2023a41ac4990ce51d9e559826f1661190e282902c8b230b2495d82c28b17194465f44ff811e0f5e38e823f07a64cca04fc3ab234d009627f809f004a268c1eb91a90b150f5e04787190dc626e44c291a9190a40c441d402589fe027c2c88643004a0f5c3b38a5d106a46a454048358c8600943b391a9107610c45174767a3522a721ebc09f09fe1644321808f07ae297441d84311dde1d9c2b48ad68ecf14248d48ae887af027c27f85910c86009432191a907ad190e04787190dc626e44c286430ece20ec21886f30dca15a45d547678c8646a4601459189fe027c2c88835013e3bbc8d48b08804b00943b34591811e261451d87190dc626e42fe890f093619cc16683c5034a457c2c84835a3522a3a2c5ca59167113fe04f84bd0b1613fa3b6c46f06f9162e41a808f1f3e1bcc37285690b1513fe41a876c897b0ebc04743e9886613fa04fc08f013e207c1d784bd10ca320c29383e890cb027c40f84bd011e15a404783af10ca29744648ba890cb2a6c60087f904de190c58a44bd813e207c0478a8d17f231641d78c35093617f42b48bb7085e19cc25e8878875f171c6fb409f903e44dc04f4239957609bc59d409f811e027c1d78239190620ec218856917cd08e611c885d8a1a023a11cc09f075e023c11c8abb1f06141c5394239811e141c42e88650a4e14f411c843128622faa432cc871f062f0a42ecb9f1f062d421d7c08f151a318462c850d0a0e31745db865b0d120eba40fc56b011d1d9e04785af036e206400f9217078a0984450818103320e42287c1af251d009633c808f0e3206dc28780251031143e2d781b727f60f041e291290b92172c9574239957e2e8404785af19960d142878c8b0a7e045c11c81a50b222b54134826f07062cfa287c08f036e))) (q (ReplayFast.packedGroup 6 0x84c15782b31cba393c7328e671ca6396418b8085006e1564730848109c630ba8a6c0e901ce39442478dac9e2707b4108820d1c9a4ab40ae47cf9ce61f3a4e5c0770906120472f90ed1cc11f3e72987cf23ed26a610282031c9a45ac72747cf8bc636b401b80e700e21cd48b887c51cb60e247338e4d250645fc9c58e4e8f8b081c108820d1ca2463c7264001a7b2000473341658b56153a000c7c51caa0c8c31780011c9a05e4728820304124ab4732829f0f02442c0b24001864607b41028e5101ca453400047c580be01bc0f687c51352272c7268e5d041608147278e51010a03943e78e5b0f223c4a8a6c481173b156473047c58f8a081c7288b9d02f21f262f18dac8f8b178c6d687c5010a393c1018e5102f247aa3e2cdad1cba0c940f687c902f2396c72882b3055e082472c8e671ca6399407386af006e139c384933d185e1f1424084830d36398472f862b21d91f266d68e5d064a47ac72882030412393c73284e7229a00dc72982ad0f92039c72c514d84123994273832500c207b48a680e723ef454c72c51eba2fe399a5cec5e3042a3994273820d1c9e36b407289a9173945fe8a9917ea31f47dc727517fa31e39a46d680e51cba07b406b80d51cb20c5c1f1917f0f320d3c35686a6a31f36b40728e5d22a6396435787e30f2a39cc39c91eb1ca5454e1598e5a9e270acc72c83e30d5e0d3a3e4c08503da1f248f349cb840e08441068e511c9a393c0728179173926a606b80c9019e36b405b831f064a0c6472b8e5d1cb24c5c108820d1ca239349568179055a4edc729474980be0c8c31791530f9e001478944f180da036c9578311066a0cac72b8e551cb2095c915923301ce1e143d287490cd613c473147c9806e4f421f9c0f907e5198672f840b1395123e24785e3856e396a247ce6701e63954330819d21c2178c730848f231e4a4495d8e57004200c472992eb04ae1f222f1c5e31cca438472f86611caa399c033863108fa102c27184670f6e45648cc8e57066626a4726820516ad26a672a8e670c62438472f847d0816178c73284e308ce1edc8ac87b522160a7400981648f934d0431591990efa1cac72d8273057e4bb2330d0e11cd24f0472f8e671caa18bc079819d27b6394c97589a9268e11ec23e87851cc21f2427585f30cc2146c3768dfea7b7012c88053c19cce1abc9d149a99ca64bac4d452a588f6120c23c84111cbd463e27c80f300ce4c5c1998e5d01b60fcc19082031c9a393c8c7876322b242ac9e6522b8c6218bc73092a51cd1003e0fe8061001e464439491ab2781003e006800f24554f6627284e71cc21554732534b806e4d2c03853d19cb60abc72953cda006394a3b0c015002e05743b09232a7971ed43db910b22b205749e0c01324654ef60f983170f9d4ee6043831d23214a7e944929e8bc703cc0ce90e10bc648f4469849721ee0ea46ff536b83e24daa9dac6311ccd4ec61fb8e5aa74739649d0c2bf1cb50d36173834ca72b0e2472d49cb8c5a397c975847d250a272c331538f8316438a9c5c2031ca14e261c28e5aa6f3021c9c7536b8aae3932987c1a11cb536ee2608dba8e97130472f40018c5e00043a544f189e201b431792af1cae095c8cc91130f7e0b9c39a8e532756130472f8f2b1b5a400e15e8e5a9e8339342ae8e648003000400790029ce70abc72d4e6d8312396a68cc2ff23292b4e33c930e94970df41bf805502a127262a886da938734641758cee931f263c17582e71ce5263e73682e91e8124a65b789f3024e2b4a490c919131d24264848921139204844e14921823a047c5254909925224240938920836316a40d8529788164a12917cdab1b4618cc6b151ed80b211726b2c0530dbe1b846b2415780ae055a6b2c413245d1d2e191874a9abf357c31786311b49357e6b2862d1abd283602991ec93bf005423245ef8bde49e248bc917141a04844ef4919a52e24644f3535f81ee2d8a9a8c02d08b54b9e2ff92e6a6670aa4164531b8b6a079a21ec43d23054c0e372880ca5f7087c0e54de7823a379a97cc35f0d89436e34090daa5eb00cc90d8f9e9f373e6c75552ed85ce3962975ce530c2a397a96ac1c5045d4b462a6845aa05f19f481752cf85520d7c33d82c3058a0e949a1830ea55319ec8f943478b6211341a38bf6a07319fc2299038a53b0c3407780aca3a3182c13f8bf68faf47443eb528ba5162c1a94cc0f325754a563df9198a51f21e4592865316514a2e2198af6a417482c322527d8202058212cc25304b20dca939c0772487486c606523b898e03c4274851ca463486c03b522f899211723d9c4d10f65485e0fe8ddca42328a40938c40a3ff377469451f9809a498a8f6c6df0dc2498a8f4c6df0dba1b848df51dd8ca626b28ebc94b04de26ba509ca13024227928dfcc4b18ba19346294c498dbe1b8462486530cb23112624c6df0dc231243278c50a37326d40908b30a35f1a7c36251ad813a0c3a8cbc33b17fd1cb6370872ca317474c171517d85be0f128bcc01f251545a607391eaa2bf19fc1875141850e19fc311513d841e4a3a89cc05f01ce0c4c062512387c60c5c8be51118dc2169438350e780a2495a84cc6890cdd2d9e33f8b66a0d719f43145059898e013c92b50318b66153a816c33316ad3f067ff89c09f730c8414f4fab8c620c848cb4fa7810e02147d54a45948a) (q (ReplayFast.packedGroup 6 0x1efc88587350fa2000c431401180ee010472a8315229a0042013c0770082395418a914d004e39a4008c4e50021009e72680770082395418a81891b5a000473384ef0c6212043fb8c4f230e45bc7318e651c9e179c0138e5723321efc39a8f2b1cbe1244260851a804f40b446d802710ce14242c7416380be1d3a020c163065e395c19b8e6900ee45340c48dad1cce1abc7398e530082094c33587951cc61ce46dd8f2b1cbd058e035800122ee398c19581631cc10cae03580012451058e035800102c64894732416380d6399c03b81891b5a000406d84ef1cd218b418c918702c6396a129c3130699058e4d481ff1c9901de72c8e67177e01dc000862f0c6239a4730832d158901de0c48dad02c601a4035806d00ee395473084811cb60ae47298253006e01d439a87af0f7e48cc061846a82c7123c7348189000219843918e550c92157490680db1cae058c1958087233239748d5855527b239047324723855219865df848f1cd206246d680010646157490680db1cae058c8cc87bf0e6a198473084e50bc519860c48dad254a06246d68075007243ac72f455d864606246d6800101b2136c2ae87cf0bc71204391455d831236b45d7895e891f000478943f7863246420c4d3a320060fdc734806701ee00040c484eb01b6394c6768e670d5e0c448a6848f1ca218bc1299233222646ac17387951cae1f8c1988e5c87ef019c07b8001031213ac06d914d091e394419983391cae39741f190031836394a0c4c0f7091e394403380011cc20fdc0c48e6909de036c19b83330672395472b8e5d233246ac3ca8bd7279906267308e670d5e400c729866121c6124c2f1818887ef03dc7338067000218c43168e551cd20cdc8da43298a3a16b42904077865239348a68e59000201bc0b187db1cc2120405c80b5016e01dc732922700d6395431887612796119a03bc3291c9a453472c800100de058c3ed8e61090202e403b895f08d601ac3188e5480ef12043da87b922161cfc6ed800300ed0ca60728e51229a39640008173276246120b1cdad229a39641968329064e39a472a8e570c5e46643c287b902c639842408e1682c736b48a68e59065239541968e690c5e0c9c72b91990f021e7c1958e5d02c615748fd8e6482c70394728914d1cb200047268e5b07ee058c0b9918482c7453472c83291caa0cac72e832d1cd218bc05a816292bf000406e914d1cb2257c73487db01b63984274900d081e398a806c48125093eae0fa92c29e2703f44af4e4f8bc239446d680c109b600042e98f130b0e4ab472791df03571d743b481aa9e270ec473184dd0f9139b69c48e549c770cdc3ec8e54802318cc0084d6da76a0046806801108d933b62f18e54977f454c72a4a718aae39924e5d18d181918fe31f86da935308041c38e5c8f9f1f6c73041899caa094c73080ab0f021e1488587b909ca18cc0b9846d002a1f3c0c48e648f9f05cc6ed87ce92bf0cb48da47498f0a1efc3dc873508ce001c03b42a7830e46120c4d3a31cce155473082a71cd218b4272806709da03dc00080db0622234c2478e5126d60cec074818908fa397c26085571cc639342078bbf08d90a9e03384ed01ee000406d848f1ca24dac2aa8e61066e0ccc72a8e570c6246642ab87488313399c7308e690c5a396403380f70002036c188818918220ac41538e57060e394c1738a708313399c7308e690c5a13942478e511cb203a472a86492006257c4b582c303e2062472647cf9cda39320b1c1631f711f262aa8e60853f00840404273a45a1482000c2731cb200049d08dac84e7399c0008dad091e39443e48e5503da0c54074827308f612342498e611cbe18c4205895f22ca0a7a139c0011b5a4c3c139474982c63932139c0c90f92395418a8e67000236b406a90e301024aec975801f004200c472982530e9248cc3be872b04e60b9417382e31cad1d26315863121ca3982000c0011ccd0a6e127852080031f2472a874901ca39441028203040e39347278e5d000226a471d8763221600148ac873b139618ac7dc40018f9239543e7874901ca39441038e5d053639840738e5901ae03240008e69091617cc3e2c6bf0a410a6e31884811f56005c14d47498f9e1f2472a81ed0e923984318848112be0c8472e87c51e26458403c47498f9239546b68e650f9e07b48bf8e6301121d243e28e5d1c8246ac6768dcf8ab23932676c3211b9e0a623e2c207042239440bc8e4c8e9345fc73180890f9239546b68e650f9e07b467687491cd21f148f18e5f21da154471347c581121f2472a87350e7245c472087c51cb945fe20c8d6d01ae445c0dd92c491ef13049d547cf81ae032405c8d6d1cca138c26f8e611cc610643e7847b0906397c2608883170a14723e7c0b91ada39942718e610f9e1cd426f8e63083201d401880390916397c26088f7110535b63e48e5503da084c10a82091c9a35b472e429f81861f2472a8631053d1f3e3df80c30f9239543e7862b053d1f3e8b880b90f9239540f687c51cba1f3c7328213041239346b6cd6d1ca11f3e26f918f1cc51f260f687cf0f92394424782030412081c6d68e4f1cca397400080851cd2396c15982af1cce396472980e7062e00dc8bf8c2f09c6137c7308e630c82463e2459270a2ff120c2408e5f1cc2190487647c98f921f3c0f6817901ca393472d82110416) (ReplayFast.packedGroup 6 0x13bc05d4b058cf64c9257dc56b27912b4e0d28aa4928f15cc2ee8229128d05663708158959b10949854ac58cfe0d6c9b14aa980b24d4414b4a9d824e072a46ec26f11b929c65388cbf0d223312538c6890d1632ea536ccc319961a1c6644a679fc23dec0bc8e2c94c7020c02f80df27311f1627787c494bb17440d84a3f81220bd251ac4ef12c2469c07d80ba91eb153447a498f80ae4b42473c8e7131e39c207cc0f90499283e02b854d22420552504c1b71031281e7e18f4d02f238124f3c3d32409278e8ad86188e63019439849d9892a11524e6c65b0cb22fba355c4fb0d5526f60f8822e935305ec615495f89e21844895801f029d251638992f8922f111c83548f580ae1fac22d48e78116263c79f82ed1ead22f600f802902a121ee014802d281640bc22d487186f64aca414c9171052047c09389449053261c08e8b008fef11fc3e747f389be4ad23e8c1e7009e07923e7cfc718191f2691a86ab077d0ece1d988ac8ddf19ec88845ef821a06fa2dcc10d040606fa2c5c0ed0437013c056408d8b4a16c4046821b0b72162c24d85651915162e2d8808d0b16152c2d285ab0aca159c2b186ef0f92443c2f747c9939a329c4e082211dd6047428c809f167d1bbe653939f174116e62b28c2884373064046c58b0b56023465085671f2e26f2046c58b0a9216c4382808d0b72158c5d586f50cba086c60b45b98b4a126c2dc85ab0b4a16c47cb8a5c811b162c04686ef0ac6159c4b946ef8ac6379c2a580d315d1023604685b10a921bbc7928c168ddf16c4382821b0dde298c3038e1c8437195c3108607183d02362d2821b011a177411085b98ace267210dc5ab097212ec2178091192a2aa42d58b671599023623d85a50a9216c42d586ff0e0a4e7c3e7865f0cae023432e85f90d9a18843e48b95196e32b42b3923f06ce26c434e8a6d139a08842f780f11d2102363e786570cbe4c6425d8083012202342ee86730436175c33685b9063e1a6c3d28755105223d45b388e68f9f12ec3e486c90ddd1f262ee81c5219d162e51f858b0ac627f22c5c58b0aca290a2c5c5b1140e162c43d8a348b171524382862904d20a2c4f385652196290a006c00d0fe6162c32e86571951162e3f98cb50c261fcc2c54731a52e139439847a1832e4d7a3cac67b15a51e1633c871921a5056638c81588abb051c2ae47818cf60a14955477b87a64ca408891ba8ec32d746f190e925fe50123a7c44f038d1c8e88a8055072d1b9639186e50dce31fc41b86e50e9e31dc7928bc48e9f1b9437392f718fd1d2e1cd913a8e471b9c37286cb18da31fc3a58b170e9e321439193cf223d1c8e3728b1718ee1b943b0865d0e451d8637286e718fe283c54e851325d209a4967474f8dca32243738c7f05521bd437286e718fe196432f8c7710e22f123a5c6e50dea1d2c644865914de31da3a5c6e50dce31fc45e869f0d3a0e64154838d072218340b78f3908de2d1a391c56917890a0e14180d08cc31a0418745e384d24ba22aec28f070513c60158021029d123e247811f0242278a247ca11023a2c12235c46b1412047457d446b823e04844ec446980d60cdc9dd43f789d245721f7c6fd08010f3e34386550d610d3633f86268657109424c89ce84a700bc866843f20610626340808e82bb1bfc37e921309b102ee19c92a680ef03a41fb40418392448a013c6ff03d500461968ec6801f131c6e19256801b1dec708878717d5001e26380b0800713248c94001800600045df40039cb2000c18b8e5d062a39b2001c007001a3954000c0031c9a00040c48dad01f603f472887d91cb1003606080031c9a000406e81891b5a39cc72980fb1ca205e49a54007800e39549c4800c800f000c7268001031236b40078179000d003e0018e4d0002004400781f1000d003e0078e59000639340c48a671b5900460018e4d000203740c48dad0176458a007c0031c9a000406e81891b5a03e49d28e50801b3974000800d01fa3962006c00f001a000c72681fd000206246d680fb1ca205e40ae87630f420f3a007c00101ba06246d6805f01f603f47288bd11cb1000e00080fd173a39649ca8e5514e20c5400084e3000607d4003c0fb1ca1000e00080dd1ad9000600380031cc201b403b80411caa0c540c48dad229a017c00084eb001e399c06d83331cae021c008919126f21ce43158f2b21da397a008c00f0006398403684eb0002036c19c8010801f399c0078e63011239a40018e6109d6001c03b80411caa0c540c48dad229a000431784f12342004672e81fd04023d02007c0031cc2463c31580410006398403b8e69002239740038e55062a45340078dce8023000c73084eb000e06246d6800109e2399a003c0071c9a136c0018e6100da01dc0c48dad00024f6473480111cca137c731848b22ee49c471d869f24823942008c0030f91001e5ce8003800e03040014007831236b403b914d0082395418a93b50bc6399a001c00300d2004426e84e31cc6001c732401180ee010472a8315229a35b2003c4ed031236b40009177000e11ec23f85e10e96146a003c0770082395418a81891b5a45346e88e691cce0ccc3188e5723321e143df87b90e6a11a40038862800701dc0208e55062a06246d6914d1c9a396c013862b002239a473384810bc6138c7328e4f0bce000c72e846307de4df2001cfb90f02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32da1cdca01195104c698e839b02620df2817c533131140b60868150a02716dc78c500d8cf64fa2801c0a926353efe051802e993b0d6c64e90ac84831c741204fb98d121fd24e6cbdb139a2fb27cfd34d07293e4629585a5113d1d3e5e8808e8a5f2dac0e843838a522622147c1150e9e00ba13ec54f070614bc296828f04fa00ba1a8c35106ba036a7acc0cb066e0204162455d9cea3d0c1758f5884a716cc05481e9036615741c1827d04a53e2e82a8394943723b450d8f649e7f0b1c79f82c29ee30b1c161804d1e7f03d4040436590de50ba1aac36506a93be607780b08037006c77c48e18036238279bc01b1e7d394600d8e5085ab006c16a4ec780363b1a5f2c01b17c9307e00d8c1e9ca7006c7294133803604ca490c01b12412c7600d8b1c8177006c05d4c19803630621b0c01b06c11a8e00d86a290f7006c43d43fb80360fea4c4c01b13113c6e00d91769e27006c94f4f0180363c4a129c01b04a53bb600d90e886ab006c1aa4a4580362912774c01b20592d5e00d8b569867006c6194c8f8036323a3b0c01b0ec12ac600d8ab08463006c11848938036224a541c01b15052a3e00d8a8e90eb006c43a48b3803622ca0c8c01b0321190e00d86428a17006c285449f8036127a237c01b08dd3b8e00d902e88c3006c2304e0d80364c5a6f4c01b2419377e00d92ae9adb006c706436380360d8a11ac01b0469333e00d8fbe9503006c6ef44638036118a4f1c01b244d0d6600d83588263006c098428180360a0206dc01b01b500be00d802e928b006c86648f1844e0092437c127023e24e2436cb470049219e6b686f29083185429e481b84de278a3ffc35b1ec91fee34080a906191fd68cb86b28fe319ec4a2476d8bf2185a1f4cbb707d22f62354c22512cd0c6e00d876c828f0b34178410f85be16d4054810f082a107c399410f80362ac401783bd021d033e00d8dbf23c20b7c18d40c78036051c540401b80360e7c9aa406d881610da035c6791c3d01a638e919a80cf05e40ba8cce80bb169492740238e322efa00dc0231ee2006c3548a010fe9008e02e85691082452c3f8401b80ba158c7b886a900ba1ffc9ae87fb1082033c063806d00d6019c00d80231036093403481771bea37a43188c04903715a402e47ff8ade23c200dc05d0ade006c02e8f7110821fec011c2290045006e02e801b004715a43f8401b819e3dc406385d5049a4d5403580230036206c3ff8ee290373dc406780c70baa09349aa806d0046006c40d87ff1dd1206e0678f71018e175412693550046006c3188eed0fff0e640aa406980da01ac0348f2d1e6e18c479d405d8d520174433935d00ba280443646a98ffe3c6c3ff8f71108215bc35485690ff63c0440d87f08fff21047b8805d00da01ac32486850d523c042db938510de1ffc2b48c370fe13e2624c817e9e374d7478d4f71874a4d527b2c0a90cc102d605a807290af07d411748419082215a429c6870d612106420856f2352214a496c23b125908de02b82369e832f3c32d8ca2875b0eb40a24f3f8a0247f25f2c6df26c24a3256fcbe519622b7c6624f398df6101a793cc750b76324a792c09100013a1604180891d093be6866854e9dd710cc25f44a3a41e128a763c2ab25193af63d8877708753a7674e8f8909be3e2a74ec4e309ba3e42748cf7107c63d92728c6db063714e429b802e85ab1b64728425784ae0c6c16a4b1198122c447314e8b80ea328401a800089eb13d42564e7381ce4da47954e6d8192035c2904e1f8dc2387a734c59715d9399e85a905b0cd642c248dc48f1236049c4a44e659d3a406417490129cc700d4072817b00e1398623f8e6094e3021c189919094db29c45364e61926200e491849218cfe24844e992fe9cbf02a434092069cbb0f241b54e5b874e3b9272cc16b074a0e3a72acbf322f645ca584c5f9084a0d3250ac28706be2fd43d9830e8d5f1abc1f249219caa188248cc9191242285408e8b089caf05bc08a4e55a1d20a4c3144e5384ee0a14017446b88d62604093893e9297252c8d4894c9427394c509811f023a2c1a729c98d123a049c4a54e51822a0fea727c11d1df24ce24d2ceed180a3cea4adc9a512b6089448d4e4d99463c9c5204e3b850e2fd2099c133028600ba60dc1ef183502ee07d80ba811b16cc04649a983de26a271cc4211d05385e0f891de9c23021c89c403d81c200f203cc0e700f1373e1049180952700a454940258c2600926e1c4dd26ed313e2458c4e8f8b03f43e24dad8d024b2a377c71b0ddd35b62ea86e4802303f400842a7840a0a9a3e5c5b10f952e2e0be8b8a989331248f44ced81be38e2650c0331f3d315e2748c56991313d475e4c0983863022608c06b18212bb62d2907c8b17076c2c547a1892e1e822dcc1d30b711ece07887b2912714c457644fb89f6224a5c2c69d17092a4e00e8a92990b039c7e94c7f803a3a2a63bc67f27c1313e27592769857121c90c4c1f80aa44c260dc0e125a9306610692ae982f16548824bf786664132552c48b21e62a9490c4bc588fa4a5a58ec149026e0fea57dc41122d9251e4a393c88d1b0d0434686b2959f0cec35b494795f62c745e28947159d2f4633d872c946b436c0474361946a0d825e2d31127912efe36f92f0975f0e3c9a683c0973b181c5fb4b5d8d161ac25a3c6810e0d2c5e36f936e8177) (ReplayFast.packedGroup 6 0x2ac40f483c503ca045404e85f507ea4cfc706414d889a0532522c67b089a3ed250ac67b142928ee522830894731a146524a118d02387a500c60715e50e0e370838293634d0c162498581e24fba4b0c1530001238e1fd86448d3b1a7423b864890f30ac415e83908ddb03341b6465788822bc2329c05100aa07aa24fc2cb070a0b121c0c67d1475059e1c382ca8097012c2b18656829b16cc33e924520d604dc1c0404b8096053424f86ed02ce194c53791a91665216e1cf835b00d11bb6025814d093e059c32986ed235226dc53e8c5482cf0534025849f1402059a376c5710caf012c0a6849f0cae194c32f88788caf46a45f686571981127e36f860705524bdc639934f0c1a11dc93a849f0f1e1bb4353478f851a09ec01746ed865a3a242398f5889f74eb46f1828d005d127e154934f08ee4bdc1d28eef149911d6298886486c3032c06c851e829b05342b483610ac205321c0c4430dbe188436c84fa86c30534025885d06c219dc286838115010d8630386ed06c219dc286851724721e3c06d847511c5053624f85630096127c28486770ec205340158a93092205bc5fa8b430a06122c42d9268829b127c02586770ec205bc4b0814d13622614314842523521bcc36486e70a7a31524c2cb4323520f2448f898492c315c424f414d873e05344b049b1893e31e402549858de60f9c4c246ed8d3e2d8224fc04b10ba26c4376849f2352284451c8a0117c50e066f18399051643bc31183810c1201ec5ad4aa393de087c11289a0893f0e7c652888309de49e424f4a398cae28e49cf8c9a950346a45518a810cae2a7e5dc93b313f92a0662a93b314711e3e33b93730f1e188a52ec58f0b2d29169f7830a90eb114c77642818502182443a4a3b8c52110477146ed947626c4376804b10ba19dc2c28443089a491483586211f660154776816f24d229145a183c92352247c1f38a10948b05bc5a186ab194928ee2b3804b13621bb433b8a45088211446f18ab5074a00bc15292050a6a43b451d4a4582d626c402586770dda41ac31086d90c122ad45a182a51f6628ee51d82151e6d28465cc865716a5092e06680d7049526c6376804b0c0e0ddc70e858492f709ec76348e9949622e6895927484e309c4900404b9402012a21ec16f1495012e21e804b195910f645c856311d2193c02591a9136e315453e843d166523a62b888b98096193c32e8879a3522f8a41bc3d312f51736294855e88e314c452e43618d3a47321acc71b06b246bc06d414d87b60f6409cc503153d034e16f8308811b0f741ef80da80f7053409c404b81a60aa4306837700f60e7c1b3905b06c20b0c999804b052e0e44307808d18e64a6479c926080f711c463f807b23522a0203dc07b08e246a443c455b8e0a1bfc362407b80f60ddc23891a91362158453e8a1080f746a423888e906ee26c411482a900f619242ac8f8a80f746a403d408d8db2156c323407b88e20ddc154807b243a23a452f89b080f7034c2388377136229f450885290dc21a7c34e82a90c1a389c93488b9148a023406d86a300f611cc16284fb983e153a239c059281111c606982a9106e11c434f847309f6036c28a80d289f717342e884fa88e720dc34f8c730db20aa4238847311722a7e28a80da9513087c29744718d3a11c43244a8195d2197459648e991d23252508cbb90cba31324d8c9b10cba25ca4e6c49915d921e65a9865d172921062958a888a67085406d4167a3523302069c0d302ce1bb4006864f0cb214cc2b18c508a6719643278571136629f421e887881a71bb40b3865d01a615a44e640d381a6059c32e86ed139a0e7c54f40d38dda059c32e89cd01a6059c32c85710ac614cc4208c3f14223e5c4c548418cb2246c8c1453387322a7a069c0d302ce197429940d38552034c0b38659156a210458f8ad122962522420c1670cb20aa455a85631082262c61f914b16d921060b386f30d922104865427184e24d6a4cfc3d326b24ca20b3c167195114fe0b791f482cf059c32f85338dda27320b3c56902cd04e609c802e87370f4c201416782ce0e6c648907d0ca6323415480d31632158c61c8ab514fa267a069c0d301a20aa43068a80873732a40b3839b0dc6194c06980d1022e2a040a58b25188a14cc29f85270bae31bc2db85a926761662592c2a90c192a7e1548837071a13bc7774a898dc22a249304a31826e006a1cdc39b0ca62e3a1cdc39b0ca61bb41d28a9f001a28c45924a9f87360e945c6865f0dda27348d489b1225a0f241df82cd18e620dc2fc86850cde32ca1cdc39b196d28c64d58a7d0ac631121cdd41914060f245c6912d2161059e1cd8c9120fa194c646895518fe059a4aac3d3073e280a0b3cb190ca632340b383a51442379c4cf416797022c64154833f1442280c1c883c902ce267c124821f023a3b940858b8b1ac2053a0b3c07f02ce0b1c72992b7153d0e6e4aa8a3107362e445948c7f873231fa5c8cb91074a379c4d64b9194060f241e9836b172125569f8865312aa0e6463f8cac92ab194c4aa8b8f87a60e7c5018cac92ab194c6568b8f074a4e7c5658de712a92e3e50183c906d62e549818b8e98ff0df414482830dc60aa41c88c7f06360fec20d8646a16346a44d8505b872e416c0858390939b46a44e6507d978e197c648505b88de445265bc653195b46a46564ca9a352)) (q (ReplayFast.packedGroup 6 0x5462da8e5e828b0b5c50c40d1828a15ac06883b3011d03460a2857301a209e41418145119a1b8c14488b902a10a0e2b2814484f3231c0a2421d819614820a2c2a305060e6453781451c5e00944bc8a6d19724c7c9c1414581a20a2413c86e31d8e0e641bf8a6f0506051415183971172323c4bc861124aa3c4c2d386991c1a0f240ae87c90e0e19e4536821d0fde15c4006909a8fdf32b412487ef0ac632340068ff48cd74cec26c4541a1222a0c844428ba1c60b120a2c399028a22b440f814507320df414588ad18ca0a8c0478e2f0ad223a21d6d41f0a3105161cc82a306fa0dfc456826905160a2408b911d028a40b42b8857307d2150c2a0414587321b8c1be828904f23b1c1458611083622b44bc911b11723c4c88e81a524aa38fc706837f022e0a8c1cb81450b4a2bb42b18557049215944ac83911c6e1f2415883ad14ce32a46e7866b196523a622a83e911d138fe1cc837f115a0df413c8c8e8a83150462543e990160fa2180c3011849150630d86cd0bf615046294e379c6e25726d9c0011b6605dc7354e37926625f448e8f15134d08765cf8b93043a2e5a719d17925121842718d207009e484a717c97907ba0df413c8c050c86023a706d3c724aa05fa6e9c6191229331e34590c8991b08a410f8a288f071e0c6468229145132ce5cd8a3d1efe327a654cbe70d222f82647c819180a17ba646c95d0f0627ca602c0d505c64c9a5efcbe71752126c5e1421d973608745324b2d849e17842628598949726ec4df8689138126b64df92b712b91c8e391891c934b26946028dd2931f2cb44c78e2f090242724c7c48308fa38c2125c24b1f79255e8b384d88d5337bc3548fd68feb19343fa48e9801a29b405f90b491274a74184480b9016312c21684311829202e217843117f11fbe4df8fc1136916862cd8cb30b411e0e110821f17111d2e32689be8e47269c112895c8ddb1fbc32f865d13591aa623f8fd88b731aa44a7447181b21bb2237d1330b0910f6551895687b319345594397872e15c403443ab866a0b221cbc397222a0eac21e83d324020f64156838c887b445414583ab08de10f41c882a914961b8c45c446f8ac601a2203c1db09b10eb61d68abe87b316e41ff43ad94862f7c9968c28860310cc62e428188e2383444942439c5604d67ef81791ef1027e27792cc80d30eac04f824323de0f641ed8069072e04d488a86e3114e0a0471983011951090e04f83ab18ca04f498885848483039c3fb409fa28e0eac04f83ad04860e4412086e30552158447442438e3a1004203824304820e2c2c843ad813e0eac2b0856d222a10f41568390813f0eac9798283072e38dc1d6871b013e01ac87d43ad88de1c8c1cb91151c6e0eac3718a6f04f20eb445c8a4b0e960ab43c18ec724aa057487d8406875b11bc537800d222a09e43918e3707560eb470e92550c2210fc0ae8c8f191a101c19d898f017e202a4c7c98f228a1adc6634e3d817e38f271bce370a31389e9958e2688df11bc88a4e3d8fda426a71bc3670e360eac2038e3703260e5a71bc71b0756101c887927892cb25944b985bb12cd38ce2d78eba985703f46154e27a28a2f8a4d2c9a502f605e476d49c99392191a70fd275205e00ba70ac02b08b5378620380bb080130166028de09c27220c3ed45b98b720f02706c4a901b5323e17180cb01aa036464747ef937e196c4d747ed8fde1fb26f3c5b109b137466e8862f0c62424a6e8d0230c5a40aa6e7d393272d358602b845a998317949494aeb89862baa65bc0df01ca3a32659c4c31b8132b6015802102a132a612781910d05325664d8e6708fe325256fc035006600023f7c7ef15bd19ae64d866b08fa32a2335ce131c7a19ac71b4ca99c7e39143358e149937391c70c866b1c95325686090b90cd6417a648c44d0a312f7e4e08ca70442290a56fcbdf17d9263e6488561228e26ec51e8c59023e2f9c6588adf08623c3c8448057131e00ac0a84c91993e28f47cb89ba991b443c7de47ed8fda2fa263fc5a9162d31e67768e1c921f0f8c3ee8f4a80370d1c22685b10cfa243c90380510036474490949b18cf60d7c15489b1061d31ce2d481b70f8531be1a3844d23a20a4c00d4c5586764d8a628c363235a036a626c44d00b9034e016835f1ca619ec0694c45884a4dea601c50910b92e66467903710212e5610f89f0913706dc44d4b81a20a165a567c149026e3bb248dcacf1ec9123e48d848f13152a0e9af847f1c5521be33f8a8286cb21bc1b289d495070a54541490ba826242a513c44d20d527c64f88229144d245648a90ff1f1a2e02129c14b04a521b62da886c972316a49254b8f81f6373a549c02b1525195e30486568f970214742452d8a5a1f2a5c6c19303ba152c0a94a2180be300a2e2c1fb0b8927b621684b88fef00e43fb487b803e21ea4edc0e927790c8e1918dd0906b1fec41a89ce922b27b448a82291441242e48589da96c319ec0ac4b33a16642f423f8e48965b428c719847f213d117602b845c88df0e6415483910dc605bc535846e863705bc18d42a380961bd2133c2a304cd23ce03782c685ff0bfc479426785be099a594c11700b9293624c9202916722cc5264af388922fea568c1b3005d1e060518780950306ec89e859c94fb06ec2cf4a4d877e0f0416e81b901b506f60de88188beb220c5ab41158366) (q (ReplayFast.packedGroup 6 0x21fe129802306961c7c937481380462b922c6c34b0b1a2e5c9e983be8b1b008c047867f18a9094e011808f1976330c64c8253183a204c629887f195621744908a930b1921fe0118cbb04a630744098c53011e1fe443f82cd2036126424d847518f921fe134900c902732ec1298c1d0046023c33d8bed19561d3c80d82cd197630743a78cc3102636fc63e4813804632645659425236d1d3e24c849b11ae31f2129c74f0dfe008c0478c03195621fc629825316620d7c3c093011eca043c134881290ff008c047877b0fa30d2c5cb8f5925c20f2472c89b48e9f008c047867b1976330c3a78c530fa21b7c1af8cab10fe307498082cd1fba325a43fc08f06be19ec3fc826906121b1462391428fa3008c64c8a3526ae30742c6d2db18f9008e011877a89570b7c012402380460f2466183bf059a0f040d284ab18fa0dc43e8858d0e1239645f58bb519751f462938bcc89570f24900402386962e5c2d784ab18fa06dc0118cbf256e2acc1f3821726b61f4408b80cf06ea1b2c2db870f1985008e2558c7d0b5e0d2c5cb815900462acc655826f07ce085c43f935a89570dc42558c1d210232ac81f8cbf02b21d9c1b986cf0c361e4c217857517c140fe255903f183942062d78023197e40fe65d8cc32067126c8aa44ab86962e5c2558cbf256e2acc7acc3e707ca085c19d88ed25463d92255c1590e3212aa35ac3e30d6938de490885c959730742dd8cbb21b21b2455541598cf60564289850d18a62f8460e842d0972126465d817f15952fc616e830a97db3d6442e4a67823a299a5f5d1b9179b15846294bc1823a159c4da4bb5a06619ba3bdc0d116610d2e477913705be0b9441b877b26520f4c1f0839f071a29b405f8d8b210240fc1ad86fd07fe41bc18b8bb5215a3acc78982b101c6426c8458e2d069647c47954bb5842e069404581d5039a28da255d26f004a32aa1a1c0d1128d04fe02990e3092613443d99195025e04fc22a8eed22810b3e2ca84aa845b1d1c26f808901c22fc4062822d04d60b3c1a182ee8d43103425b87f30d4202525a7c4ed0a651d262a68ab88a8b06bc1e040ab9c6e2caa00bc54508b5001627286330e9202ac00b80052462119a349c693094117162c485c492ff25fc4e04ae5850e023a52fc96f05462faa4b7ca5f0ae625ba52fcae50ad62f349888b4f14be15ac5e6817326222d3c1148371074e2fb42b28bb5024243f45e0920102a642ce1248ee495cb034457250b1874e280a556d27f05dd177e2ef8aaca1470a4c13f802e96832b7c03949e993d2296c51f8b40a13f46f41c74fe797c22fbc3488be6978f019404484dd23212e5618a90aa970f2f1c1148b48970707ac0f3810d145527be0b989ef14d608845c149f193e208845ca8b868ca7023c2d78719177e42742f986529beb3f9c23e84831be9427612e80d1052d20d699092e9084a09a441a47f58d0e1fd2754c26f1d5141f638e902f8dbe40ba182d0e7060a177a82dc4810cc93f4e01a8fd293bf45c43d784e313be376a450c4c311413f9e7f384811be52eae99d8dc094772f6c51d8baa81f307ac07c81e89c2b007470a504f93fe3ef281ccc05037e2062817c67d21a540b627384e5211d268e9a18a2b031e268a4fac6ff004e07a410189f49f830d6c1438f649f6b475c4994f9f8fb6192a7c6d02309c6409a7c5c48f12321a2c4144f59889223343104f3993a600bc14983809e4b1b6481c89449c9b332c6438e4d21f9150e2a1866f18b13c56166866e81f3080c07c4ee39ca60c1a76dc2cd27ad02c6058893295974c5463e40b192fa054c50980b11e4a2472543c6771bc62a5432b802e8727181c97b82a90c8e13e4543839306a92a1e15486070dbe4bdc543864709f2316c3c784110c423bbc1f7487590ea23324a1cacb0452250a758c6f90dfa4c349d686070dba0aa49a78a8708221e3a750c6210c4601647634a838b5206dc1e28a830f813a1651e812718b1399e6298127146d397e166909492af2a3409389d086574c84195866c87b7255c28c439387b605c41c943d987b22aea72bd32315cd394615480d11c7e4acc51582c69c9305c41c74e4789e214b2258d33b0961391655389330442274271fc10b21a138de59d864d166138be614843318c1100e37f84029127474c4494e0d81a600ba6e7d2131bcd35e602a82968a6b14d472b4cb38552183479f8b451ca532b616f83be96ab10c42178b548b07116c6b0858298a302a42da88ed18a2079a654c1b30789323e883802e946309dc1428a311ca5323671587d71d6131962758fbc98a3043455c4c4d8fd62ae49034acf9d4218cc7604aa384de0bba541c499275d27e61548610921315c4484486f855227e2133c60f04cd0a46148886e851f14b41474a6f81a24982398c47d0e6129ae1f08aa288d707042354a678442074251dc433085e2ee2474cb391dd9233636c8acf2061231e2298c78915b0b2c59b804d0c5104562d98945005e153408a40f581ea0c3a3ebc7d71af11fbe10780da8ef30bb475544d3831a157a064cf9f078102660648098876702748274399a5120c6a1cbceed1ca1095e8a8919f04ad0dfe4cd849b12f90c6e883877885ff014417f42d78cf63142144c67b01960d4c1988a3b09a60c2a00dcc4d00350a0e6498a33044a2e4a13cc0fd0a35034606886e307320aa41c88a6b0635) (ReplayFast.packedGroup 6 0x158c28d41dd85da1f5a0afd16b1f49027e04f84b50a76002c3d0854d1c0a408401c856702be077481192fd00da1eb439f82ff99da01cc74d80e70606405a0eec48b09d601ac7de415fa0421e84702815f1f85027e25a809f032607720f1c40f09ba4dc4676409f896a027c0eecfc30a761e842a68e052042057e51180e50072002c03987350e6e45c43bb806d086e408c00a855902be3d3204fc5630b62153404f40a5971e1c6c87c409fa6be1bf46ad809f271a3ef204fc4e9080e443a005c00b1d36029470281e31f8605cc4f7809f247a077423d848b0922408c7c68a4d204107760528e0503c63f0c4f781730be6027c12382051e9a05dc77982491ab6220c73680690cf22e348ce409f8382078c7e185f300163a6c0528e050066037c0b98d5b05fe074c0ee8fa506aa40849c683b908f6122c65090290592408c39a873708161ebc3a19285012a40ac25a809e8773002c74d80a51c0a00cc06f89ef21ee148481384e90d410d5606885f30922153447a8a0f21f611bc33e8895209d0bfe0f18fc30be602947028d5b1de605dc7a682a705fe12441aa92791f7a133433c919c86ab0294702800b1d3600cc06f84eb09d2408c81289f10f9d0bfe0f18fc3014a381477981771e9a0814153800b1d3605cc6ad902103f611ec2458ca120520b2481187351e020d5420587af1ba2136c23341fb8be607ea052c1e31f8605cc4f78d5b21c6125c3d085f3257602940fdc1fb1b9a16120fdc5f32266413c28c8717146902962f982470492220c73683b91bfd002e0f18fc30e9a0bfc052800b22023812005c2ff098e409426a84b503c63f0c3a681d51f4a076c779810303be07046ad81771e9a0a9c0fd8557180e0ff4813901f202e137c2c4831701ce002a17fc9b503c63f0c3a681db1de6077c4f78d5b0e5e381401a8c4f20460bfc28d851909d213bc75d9025205640a480b862d19090bfe3978a0705fe0b1a503c1e31f861d340ed8ef30e5e3814627902309224084205902908f605dc7a685571f1a07547d281fb040a00d40428103202e039c5108c2f1f9a0c445ab8dd0936b078c3f2c5f31f851d360f18fc302e627bc3f2872f1c0a017c3d9902103c63f0c0b981ed0406082410382051f4a409c80f8f4d010a05dc77983030b16405c25a84c701ce0c5c812840d09be1d343f9472f82e61cba0fdc1fb0aae409a333c04b0ccd19966b682c886cb042c3a441e3936a38140f18f4d02ea1e8477941e3a05205cc0f1820b136a38144f7804b0ab212542ab902320423e3423e8931092e1edc95d85910f523fdc78086151ba219920f1c9b51c0a05cc50384971de627bc24a821725764d0c06881e320523fdc2ab90210c2a010c2ac90231f1a102c23e893106ca3af224ac495009a3cfc15d8590940f042c0b989b51c0a01244f780d11456158c04049b5842e01bc503855913692ace0688152936b01bc10b89b51f1a408c0bd8ef3140e042c072817301a21d2481092fd00723f1c4984a6b8e7e01d2350c6a1204905560688154949b102c97a84648edf07243b787dc946f4084511c483205127de702902313e3120481449ef81fa2b524dac557140d260e2aa902692b70ef4808491183ea07c481388ed8aae3d32474c983044a244243fcd150e0d0cae2fe832a90d319348644813879242c21c9c39f07251f0e1e984008d3302fc84d439781a22bfa1a6c2a90d3215643248eef14050a4e0db83c515261f0c16f8397052608dc1a647d1814a114426c474f8cae1e3c1c0454386ca258c4fb811d15b1111e1438a271b5a40bc2238daf0b09135e4f8895a887b27bc21e44478cfe0a1c83586df0e0e135c18682cd088e169c817881308a245041a58a15096a0b943a785730a851d3e0b9804b074a23a415a8c8c8a8703441438a2716ce41ac21291410bf20d2c0ac8a6d0fa21d3c2a1481386b6111a3e8ce4d19451d3e9eb874e8ef705dc3eb474f9d0a251a223c70709ae0c3a1a5c34b200623b4086828707010d2e1a58447015216d479c812f1f89111e220860914450d2e2f98c031f8227fc1a58657088d0d2e07d834a888f3ce47e089ff09663f045c781b48697273c223852082b30d2c5cb8023146e1d3c62981591932089406887d11661094e72e83c082b31dec129815919861d3c0118e67146e314c7f18cbb14da1b2c9108bb48fa30dac54e8793879221a22edc7090bb51d9e1668a4c8e9f008c51b834b172e4e7c2b08c988b1b067c1244253804628dc1298c5301a22cc473393491fc5094e1a58b971566094c1a28cbf01a22cc40118a370e9e1634286856714d614ba2c6cab301a22cc41a58b9704a60d1465f858d19562cd433b8de30e9e110c0118a37183a02cc04880010266074410f89b48e9f008c5e08a368b1b03445988023146e1d9c5e0837884a70d2c5cb8023146e0fac112821f193215e44da402380460d2c5cb8253197e2acc1a2858d195603445988aa324fe0f9213ec3c9077d008e0688b310046307413e8cbb097e12e4045849b0e9e31f46298b91022e2e9a2bdc4990971008e0688b3100461f4462940239976163465585fd0696094c0118c99172e20d42ee800d045215ec4da427d8b1a32ac60e8793085e158c5f0414b8b66052c13e458d8046094c43f8c1d1026023c2c682cd0cfe32ec36f834b159631f438f93569597126c98a8b090ce5)))) (q (q (ReplayFast.packedGroup 6 0x48ec10d9218859f012477981e32042010c4f78d5b059e3a6c27484c70be6313c93b851f204611ec24b9029080e40ac1828bc4880f131c27486bb0d7230c49f284ac860b38140059230859f078c02482cf033a13a42f984971f7a49dc17fd37b08dd0b3e04581e32042002c70280df059e1554813812f22161cec27b42cf9c0a078c81080491de6002c81192fd16821cd43d79171126203047c68ddd11d908b66ed87650f7224c210dd375278907c6921807283df062c0af412f80923bcc0058559025d078e24888f709d2130404f92771f8506a66e8902882bf3d34075c1f100923bcc08080610392038401d8089001627bc3ee876f0eba45d488585d50e861d5c3b9888f025604a425a84b70a764084026849308ae29a42049027045a0062056c49700923bcc4f784c706aa3a6c3a287470e86020c07081c90eb245d43ba81ef0a4203ac7d280ad0ab202ba075c0e100923bcc0e481ef092e002c3f0853b22d63d340c5846e815b012477980ad0aae02be3ee8f4c815b408c03280491de6002c4f790271f1a07d48ec8ddd06223d341058f1a813f408c27489ef1ab602b404f8e05092e234c28e851b204e057c74d8047015e089c075409f815a408c0248ef300de03940aa87350e761ebc3ba809f0382072474d888d0f66165481092fd086d027e274800b13de06a481081ef0a3e40a45e2902b0d7e244417f90171e36078c04f41ef801617542f0822f03ea409a0d4c4e9001627bc2098491059e146c81385d510ad05560248e631de502b610b80491de6002c7d28103038607bc0568e05006a03940aa87730ee21ce43b480730352086c97e4155842e02b470280e500923bcc01a8fa503de070c274800b13de08bc2ea851b08f601cc39c8304815b3e94274804913de125c28d85eb02aa3a6c02381e501590d560248ef3096a131c4478e9a860b0124779876b24c90bfe005832d0672405c0f1901e8437161c86f41e381d2487a0afc5d50fca020c271806500923bcc00589ef03ea03840e49249045e0c443b98f1b22ea082c6ee8f4c82ab012477985d5001617cc7e18c1b0ee21da4932413f93de118c81380491de6002c05d84ef1f86306407481f51f4a070c2c4822f19fe3022097cc271e990296068814e813f083480f4049813e01242b6856115650126052902100923a6c0ed8fc303ae3e940f7809f0382175400587a11c0a039409740a580923a6c0ed8fc303ae3e940f7804f0382027c4f784d102be029409f8e04814b17540058d5b01ca08bc3b987750e7202947fb9169202e37c412740a5a32a13446ad8d1905f60c1480b90111f1a3842024c1551f86029470280df0092408402b809f0b5e07042ea800b13de356c2a684910bc217c41279027099e07d40af8455045e408c3098bbf0ee61474814804b0f9a13bc6e8905a82bf121c2758afb10ba14720aac5f3013d0296024902113de078a024c04901be086a024c09f00923d343d081c10baa002c70285f31f8602944de4049813e07042ea800b13de155c81380491c0a17cc7e181f5025f08bc052c64f0ee5012626a85750091027e052800b08f6027c0e0812f096a057c2638e9b02aa408401f81e104371e8470241e199da037c770412fa052057c27489ef0a3e04bc74d809f0382055481080a508f6002c245902308161e847028ced0fbe1cd417287af250a40ac35f901705da0ba47fb8653202104be356809f02be13a40aa9021014a356c027892320b2076c0eb8e1b05ca3f0c3838ebb1f4a07bc81486bb202e021481580e9063239cc3988354813f057c4f7809f098e086a04fc0a5013e04bc702807f156504be052847b1d36002c676873522e20784085810d025d078604f88f301a221320afc15f204905f630a843882bf055481080a500161e842458e0520461374730415589220292024c10b009205f40aa412f82be3d32052c407013e07847e18193025e40844f784d51c0a00e46ad846720460bfc39a87af1262303426d8f8d204a146c05288a085ff002c17f446789d611bc290440793de135423341e193de1354702812f2042288c00581e10e2e01a42dc8573080d16e62dc890c8e2f0784203809f0d4315cc0a944d5832e2d8a0f0c217080e27bc3d08e0501ca1a847d284d503c21c5c39a87bb0e5e43dc28c852118ae409c2759025204612d459e472f8f2a47ca38bc12f20421e84702800b09ed135609790210f42381401c81c100161352350c12f20421e8470280390382002c0eb84d59d36135404a87450c9f1ce427bd1e3205113564f784b5096e220c3c58f1b2049101e0979021013e002c2c290fb032e06047e18e051e9a039401c8407013e16140cb84679c0a04bc51b44379f1a24c2203c07303ef1cd48b88e16825f2d1404f89ef03c604bc22a851910ba101a0f1c197092904be09790230016381426884c11d3640940d5c9f103c504be02b809f1ab6498c21b8fa5025e101c07f810b1e9a06ac3039274835707dc208800b24e213dc812902722d616240d5440781a2055a097c09f00ae498c6ad8407025e187c517412f93de04bc5b182c6880f027c02b840724c510de04f805724c60434203c41108ae19f427d8fb286070c0c8ee89ae8607193c3a5409f801627bc04f854d0606158c90c8a69204e2bb43d092fd0ace25921dccc0d20450d56811848d1c090c0e04f89ef09d2) (q (ReplayFast.packedGroup 6 0x29c6df85a702aa1b140af81ab1e6e0cdc16182c5236613641d2828a835706ec1e3415f8a22169c23183390b3a06ec79b4155814e169c33c92d90b2e16541e240a78cf2169c05381550b2a1c1c371859682ab028405385a70cf2129c0aa8f5305c2174479b41559baa1682053c6790b4e1c1c36b85a70b3229f428085111bd2238433c86c48143057c2d381551502029c09f835f0cf20c2c1df80a10353118c362415583061bec0af85a702aa2a040d480a1105e036a0d4c15f0b4e25620c1c15f0b4e1bec0aa8a8101420b744ac80da82bf029c2ca84a5227a0f041e285111bbd04fe16e8f36814f04fc2d393c30b321b5c29b8155014e38320aac5a7150219e475d8bf11e6d04fe0688596825f06dc89a909481d70b7428540c58d120caa05eca1312c102de9a18b82816b0b741ea83c2815f013c08681d7029d02b649b89410bba08a4056856f129502b6114893d0b0a24e42eb80ad127e16ec4a640ad921608a4056893b0bae16dc1f080af1286251c7c1941f129102be0da874e815b10b493589ed0bae20ec29284990b6e26e449f40ab8db2187c2a7409f805a008414b409ba51e02aa039c0a30615011e04d804700e62a14a0f8c3f013e36bc5b38c430dfa30e47dc8c3c813f011ca0f8c3f074e026c61d8c430d161a6204dcc43008e027c5b2809b0792507c8588c3f077e30ec76d8c3c813f4c44023409b81a22bf4023809b074e0f94386833b0d961ba41b98c3b04d2316a04dc04700e62a1434287f10d5e30fa039c04700924c445b24049987a011ca0f9432808f1f4c6204043a1aa328200cc0cb065a482a005c38d001613ac02180190cca3f0a021c00b00323f0c024848d0be606748708c4f05fe4372005c0191f8601246ad8043008e002c0c190e3092e07ea005d0231c0a27c40248ef3006a027c8129023001649ca023c0191f8617cc00c8fc3008608144f78187048d010e023804300923bcc7a68101013e4094811840f09ba019400c8fc3011201cc60680ad0eba1ef43a18dc30942161c05790270b123e9405a81c103aa3a6c01d809501c6026c392901705ca094416893a7202102d600c8fc3040611ec0df801d252102be811809f204a103c26e8f4d00e611b431580191f8627bc10480af11c21aac1df40afa046027c812840f09ba3d3403981a908d902b604f902520463d34039840f09ba11b40248ef30202002c4f78ddb242e409c80f8463035101ce0248ef300161ed4885927c808f3d34811809f204a0124779800b1c0a00d44fb80ad1819010e0248ef31e9a027c812902309ba002c0239021096e3a6c0398e0525fa010c49880ad8f6a1ee4885873f016a3772039c0190ea23f0a023d02300323f0c0398e9b008e027c812800b035501ce25a80191f86356c3d981df21c212442f9938d0a31011e8708e04803302b40fa809f204a0124779800b02be408402180b7003211ec24b848b1c0a408c07280730e722f1a00cc15f204202b404f902500923bcc00c8e9b096e223c3a2874322ea03ac0979022803302dc0af80ad03ea027c81280491de6006481180bd178e04fc8ba80af25f9006605b809f204a057c810840d00923bcc02180ad09be07d4044800b13de13ac2ac812f1e9a442c0308101018a006441280e5202e38140f1804706ae09ca09fc0b7015a07d404f9025017a272c5e340eb816e027c81280ad09be07d40448065017a4762057c75f015d02f60af9021013e409405684df00923bcc00580e101ca3a6c702875f1e9a40a4080847d045902de05b80491de6057c8108043013e409400580bd1e9a03ac702855920464bf40f840eb892e02f47a680491de603ac0818fa50416086a075c0bd1e9a03ac80b831102be408404f902500923bcc09f902b064a407c10887db20461d7c74d84b72052223c7fc8bc4827f027c81280ad09be01247798f010f8a082c2ea8fa503861712075c9ef062e0c6480f878d205502f605e8311013e40940af9021081a01247798043015a07d4044800b02021f7493d81551c0a03ac74d81e3202e0c4c09f901105860bec32991b283c7094415d8ff704aa404417c82e2827f027c81289ef062e0c4c18c901f202240ac09f84ef0baa3e8a0aad10b0e7605520afc0491de6078c7a687dd22161cec0af8e631c09057e0f1815e843727bc18880db09de40ac192831f12b6407a0f1c1e3271e381481484810ab2408a0f1c1e31f4a086c10582cf271e3812167c09f204a02b40248ef3001627bc02f803501ca01cc39a87af1f560c4406d84eb0771086e0248ef300163d340af88311c09057e248809f204a27bc02690e302be3a6c3d984d10ace48b44ec81ef90ba14620f1c0ad013e40940248ef30b1226a46048e050ed6438c8ba818b015d07863f189db0f2102b605690270aaa408c0f0902108fa40a20f0d02709da07842f089ef0a3602b404f90250aaa408c2688e9b03c607bc24a41e393e23812056d0270aaa408c04f9025009202b477941e18aaa408c04f902500923bcc23d80ad8aae30341828f4c813f027c1aa8982813f086c74d82cf1f86012477981c909d2078c81080430016027c25a80ad1c0a4bf40f04355859e3f0c0fa821b1d36012477984e901c2002c4f7848b0ab204bc7a6875d0ede1d0c2ea83550a35086e263821a860b44343ee421b859e3f0c4f78d5b09d2027c20c848b21e6) (ReplayFast.packedGroup 6 0x486426d90c11262102c3d887770876184c0d54415a16a037407880fb1d963fd404181791f32426c2ab8559070e43148608389214e138c4989043231a39020d5c8830f1642d42c28dab0d5a016c2048e4b00be105407e80f101f641fc7658ff5010605e47cc909b0ab20e1c5d590c1214e06ac861441586ca16142948dab0a36486453484db218224c43db91590abe426c53b8387071217e485390430dee1862204c0f726be3c6c02e90c305462f7a03bc1f509ce01da203c09f0b62391c00d844d1c61016e4b680d1015a016c200c6130045016e200931112e60344056840100b609a41d384070d921ba44b5856b1b5e0aa42b282c712c639449a1907313ea2432203c97306ca101c52f86890e1a49fc64b4407a83e100202dc40100b6507c52f405b8802253c1d3840706ca37f44b58daf21620aa438a83c912ce0dac2b28cb3121a394414280a313ea3dc402d440786ca03440568401124a101c4a7941f14be080c40f890c880f4c44200c2a312e106f61bd81bc84bb37d412e425184a229721ffc5b50fa1005e20a801687df081c72443c7874a21ba003c0f1000d0e861d089e681a700a4069427784ee099a1bbc2a316750cae2698584855b11ec2a042938b5a2cb20abc121124d02ae17692c880470d940ab80ab05261094011844d055a012c8a286f113fa049c5dc42ad93f63e145db429382ae008c228844d08820d2c0ae827b10f50576568881880471b7c0ae82a317de2f9c5d4802316ce05645e58bc30b520a4a011cba90046182c70e940a80472f9c5048819178606945e590cf281e008a0aec42505460572146c6df1d4105760ae8bef14e627ec5d48be727ea12645ef8f85176e2bb429585b725ba375c0ac415d96ce0a8c1f78bee81570d940ae86df01560f1c31240ab82ae1b7c36c85f90c0e182c05587ed051a0a8c9a98bef17ce05645398ba91e2e1ba40d28bcb178628244fd80910656418c5db40ab8c0e077c33b883710ba2fd450a826906f2045c156837f01560ddc8d483ef97ce0f4e940815886ff1bfc550855a855b09a419d82b9055a27a49e9838c82bb0d941b883d30c0e18241bf885d013e2fd454a82511c76057415c82ad07224d3488e415d82ba19f436285010f910dfe1b283d30cfa294c314828d8c0e02fc3f6860902ae0a1c146837f07de41bc1568b45005d0fbe15c82af20fe012c0178bef02b21ba429f870c86ff02fc3f68a5f07de0e7c1bf83d487df426c638804b07ab2d441a28a7287a72bc41b243c7851a25ea0abc56502ae36bc37e83c70c52507c2b5837107aa44841a586a102ae36bc37e83c70c5215aca0f83a71d621fb405f83d522420d2c1b883d287ab0e0428c41579b5e1bf41e386230c52507c1d38eb10fda02fc6f193110ad60dc4047897910320f742b283d51dda055c1c0804d1e2222b4163854321ea0e2c0d143d5811e02fc3f68371021a0f4e78885730a850f1ea0f83a71d621fb44b7931104d20a1c4bc83c906e61b2c3868b53256e29d21bfc04b1c4d0dde54f8bee86cb0d94a0f837e86cb0ddc5a4836526222f621bfc36517b10dde5ed8a5f06ee0efc1668bd523524f5c1e38bd886ef0f245ed8a5f07ce3ffc5e9837f06ee25a21bfc3e106fe2e1a1e3d0b117a50dfe1b2856b17b10d968d48bda86a7251c1b28b1f16461a241bf8b19078e2bbc6f68add06a619642b78b20878f0f541b28b1f07a62c6c1e38b6716321964590865b12e90f565918365163e251c34486b306ca2c7c34483c70d020f4c58d833b16ce2ffc58c43d387a6012c590941f163e19544ba43d387aa0f4c429894687ab4cac59043d3a83e2c7a1e3c2a3164215bc4a38365163e0dfc58c8b230d12293c3688adc86ff0a8c590837f07730e9c758437f85462c841b28b1f128e2c6c34383a70ade02fc56e865521350d96151941f16410d5633b8bec86a737b456e8563118a011a195c70b0b6e2734336431f86a62fc2101c26f176503b61ad932907a60e7c1f7840107fe42b438e81d501da080c4f38246862717cc82743058b6231ba0bfc7eb1b8205fa17fcacf1d950b6667482d19b4611fc6cd42cf81be4ac474542c39266295c0908a8c8577012c8df42738096056212ecfef1fd611fc6fc4255823a14ba128c09f170102b64a5856512964c442b580ac845b1a244a3421ba1c64aec31442118c521884304878e83f707ec26f84e7217507ee85b84e1217d07c61bf89ba83c7034457341df8cee1b7c12741c39fe20f8c85241bd80aa053a050c97d1a66247204fc0a101a2029c00f8819013e16542cb409f814e007c04f80a1180a169c38c81bd011e19e426c86c31e6e46cc028885f105d029e06881bd0142027c38c808f014e05720dec1c3087e113c0688e69227a02840de802f1e6e075e170882e8387070c2d381d7150220bc79b41c3814206f454381df0a12116c20b81c283bf098400f8059009a237a0ebc0d1014d070e04f86fb278d06f601481bc814f027c37d80a10b2e14c42538c171e2d027e05080a7013e06dc88e409f83be075c05380a10b4e19e496c81c3013e305c1e2825d1ea5075e05081c3014e169c33c92d9013e21040eb41df814e02842d3867925b2070c04f85971cd2075e33c8509207a469426c41c38b4e2efa0d5c4dd03c1057e0c0836482ab155c16c40a782aa169c053835715023cda053c0a10cf2))) (q (ReplayFast.packedGroup 6 0x1d0c3d287970d36494c17f9075007e024a0c1c07b009e171429486e1073202942d98567009e1b842b089ff14624cec4e7927882ab029403d8567009e171429486e11c3a441c1cc92550ac2273c56180a5009e171429485b30dc2441c03d83991c3a49544e79031063610742b287a102aa059e0258159060606c43288ba917de2f0c5e58be681f3150c27440a580f6159c02785c50aca14a437080a51c3a441c18d839924aa10742b0816701a2257c723854f01f203dc95d40f984920554006835f01f105567ef8e2b2122425c0aa908882cf02942b386e10a521714027807b0aca0e642b08e1d0636107488392550bf222e40de854f0a5a0af41248269057203e46e9814b9fe637e47f58fef04823f5207cc70506fe0032052c07b00d2159c02785c50a521b8470e839912be14a42a786ff00b901ee0278285055201ec1c180a502961b840b783950d0216c45a283f10ac2013c2948a11250e159438f80f905f6060c90340f9821a0f12052ce1d0dc201ec5088383055205bc1ca86810b622d141f885650ac20b54052820d105e03d679b871e80f714a43709287009e171422c807b0a9e307c2b082a90ace159409b819302de0e541e482a302cd01ee2a585b3009e261402785290dc24a1c154910700f60ae497780a5005d01ee1548b45070501761cf835b0f85013e2b385630a52013c03d805d01ea153c38282a9073e327207ac05d00f60aa41cf8f7080bb01ec2e28565009e158429486e100ba1c14340867b1c3a4a1c2a785f908b2109402982a908e603e415181bf032e17747a0852e80bb01ec294804f04ae159481882a30ac2065c02e82a901920f2407a42578a9201ec02785290dc2095c184830f00a6118415480a484af095c03d85c500a614a4370928709a2116212bc07b0ac21594370870704c60aa4324855904ad098e35e871e837f0a8c30b852e82cf065c07ac3e70bba2e22052c16f126a14d203dc07b009e4dec34085290dc214b42e28e1d0c22474c268830c80f7013c2b085c50aca14a437084f70cf60294818805d054601ec70e88b90b42008420e8883198203d40df9329032e097203dc07b06c902962e286e11c66387203dc05d05462f9c5ef8fe722ad013e02786810cf613da036cff500da3b2a027c5c50a521b8403d80a5003e0084027830f1c3a18440b3863f04af11dc1ca835d0119059e052804f061e0c3416e807b0b9a44f44f140a58b8a14a43708e1d02ce029413189f882fb38647078c9b04ad029603d83951c3a0e440b385610b8a159429486e10a961c1c1f8871f02fa00a48e9830d145a02920bec9b10c21059e70e807b0dc200ac20e854b0e0e059c1c8839507e202941ca83dd0ac215942e6871f042a13b416b41678dc201ec70e841d0b9a4cec2a6856101a213c44e7853f05f20c320aac0e50fed052e29486e11c3a262458e803c80f7153470e814b0ac205c40b785c50aca1b8403d837d1716053c4af804f061e48240aa86ff0b6216941cd82a30962065c7eb8def1f763f7c7468fdb0b2a05f20aac04f061a0c3c2b081710aca1b84383855702aa17bc4cf83c10e3e0e2c34e836282ab148c1de8a0280f738742e285290dc20e241c380c9077e16940aa91d30ab24cec92a807b04a23224324414b8ac2052c0a485570bd60fdc4e781670a820c3a17cc30f1c6a14620b3c0f5015e0f141e082f902cd0fde1fb816f0b8a14a4370830d1c3a262416f92548bd7052406745c58cfe0a1c2e2816f118e18a22e2caf30ac217ac9228bfb118e14d42e283bd18ee14622e2c5c51c3a182c1438bfb073e114c2b08609213e457c54787b28bd72bcc2b0867f050e17142b2937f0c511716579867f165e19fc14385610ace03d42e2835f144e14622e2c287059516e601e814e8b43184418d801f11251656354878b1c25150e00682ac8a830d7c28c453f813a29a2297cb931926452c42545258ac6146227bc5610a3113a60068e3c89c30a8c53644d58d76146207ad34301ea0202269c61506c9133e48f91a9032f1e0c391403d807a15345594193873e38fa099c6ed00b500f6014802b026615c470a8495007a05cc086816f074a3d0c7d08193032e3eec6fd80e5250600cc3d98e96892b0074014848c807b0e940b78029005604cc0b9810d01fe15c40c98197224212d424a8dd91bde37940b0875d0e8600f43d98db8892b12d4086816f01fe00dc3d98cb700e21cd439b91710e8605847998f29007a39d2246c6df0c3e3b1a211c609084511be509837888db32b404744679a1a1c1a22bc0cb23b5114622a845b00a61982031c0631d2510fe326865114bd10e60688376860706dc0f383c505f6447215dc30301a2026c09082bb0ac60032181c303136626ac21bc65902b1105e79a8df302ee3b9a20ac8e912a110260688ac083ef4aa42cb85a91209076e0688b008363305463a8cb1179632e2036c56100da038485a803f26be392c23f90c10ab23e640d5c17903ee01c2036d0b50b0a14ec02d81ab096a4dec9af8e4b007206c4860806d08121eb406e8a6a836316149bd935f1c9614a42ac85551f3205e47fa8c650cf201ac38d9185049206c40ed91171bcd102601c84b500da1e9c3d587af0e8a24c460680b909c6430c86284c70aae3b2c7cc809502f2070491e8ff4835742d42c2853b00b61e2c28c88830812392c01c84150a36) (q (ReplayFast.packedGroup 6 0x26bc120891d040624cc4dd81830d02097c4c68a131f922e9c30a8fb884bf060c0df80d1015a07644d789bf04822474101893307c2284412bc5610e3d060e0ec818284a33e248ab424183b226bc0df89bb149617f478a8dbe83b306fc1f081d904821c7c63f808e84830ebc0ecc1d9137608c694081f796ce05620ecc1bf137e24cc1a283e50792076405091c905e107660df89bf12660344056891d03b21584419898c83b30f840cb8dbc837f03441f0809f12fa06240ef89a7037e24cc571891d0142065c52881d1034a284c2d2852b15ea167a0dfc09f031228545498e368313027c0c1c0d102ce02b20bec95d032e0f9a0b3c97d135e059c4c68ed7086624745d3811709723bac0f8808b1721059e4d789bb12fa0dc42fe80091f6a186c217856312e105560458eea82972bdc4f2809114ad033e508815301522b22063c10d0e9102264f08250810f0a1c07640838546020a042c09d0119020e0688083010a1594067408381060224063814b206e2082041c083010e4194067814b031240dc063414b8ad6033a063c0c70296200c0448801019e507c9268810810b031c0a580850106200c4169063108902260aa80850112060c0b3815502fa06c48d888a882fb033c0aa80850112021c0df920302fa077c45a8577202a22620dfc085011222c480a8009112d05f60428089208222ac80a85771121059e0aa80c7010a02240b38817236e201a0b3c155010a02240c1903702aa052c0428089236e211a0aac155037e07640aa80cf029621640b38715206e23620b3c155029621640ec8371010a059c46c822502fa2a74451416786e2033c411816683b3031c0aa8816837f034441f41678b464d120aac0cf018e07640fb81bf0462055446585a302ce4d12118d049206e20120dfc1f7019e031c118880f11f24aa42d181be846314c406786dd0112021c12f41f783b2052c04480830976210a0ecc0cf0296022404385a7138e0764427920310a107662d380cf138e1a049a281d9018e2e620ecc5a7019e031c340934502aa203c0dfd0371195055604480872405033e0a58855018e20540428083039a40dc10f88d50ffa15e444e906302a9031e06380cf104e06fc0a588550106021c832890103be23949338154819f06fc06380850106021c0ec81b7120e23f40678e8119e21f2c113890119121a2474340cf83b206fc051809d019e17242e580db05ba20ba0ecc0c71176031c0fb41bf818e076445d81bf104e07de0428089202a002444e41d9818e48041e48907037e209c0a5885501a220f446a8271225a045c3fe813b2026033a0dfc2e5011d031e0a5856b018e023a0c9c4c724ad0626a0f88ce830700240df40c78306031c0c483a903261b74260933b02a1064e1a580890106021c75287cb05ba06bc1de92150a163adc76490f11d8a1c240c941898312060c0418089074e3ab20c4c3bb018f060c0428083010e16a40db8b910f96079c74082df05ba031c549818913fe00240db87cb010a021c0418e8105be0b7406380d1172206dc3e585a903ce021404380831d020b7c16e8a930312208c3f5858f03b10626118813b09524422063c5a9036e079c5c88189094a129c11880c70012333c0ecc5a9036e079c5c881b525660c3c6b683c08327022404388eb203623fa0c1c1830152021404481930e2619ec5e884f303b207dc1208877236e21ca120c257048107de3898bd10cf6028c05480850112021c14881f71f520bec59b849126a5095e042808904ae22a480a804684af022404191c724a2222a120c085118622ac96b889083b3021404481bf917e405445141938152064c0df81d90152022404382412406232a120c089209221cc710887c83b3021404488cf120646dc45a41bf830616a462b87c083274124444418383061c4c0c941b18012011a0c9c0a92092022404388388307076436e81670e0d052e0a5856b11fa052c82088e503be240404480872406241a0a5c18302964c4445d91c7120d060e0a588d5115215948d8804682974c440a5417d904644420b3c0d11045052e0a5892f1029052e0a5815581a220f20a5c085010605544139063113a073c0a58b2882ab468c44e89070112021c3778901240623f20a5c4250112020c043926711ca4fd4226888481f31b842c240af85460562052c02315cd01ee5028b5f044a302a036c92d016a0a02027c0a907b500fe8be802e8013158c2b3804f0b8a159429486e100f60294004831b0732106c818839f01f21c6c5e8400980f6013c2e285290dc20e6405286e10b6615942e2804f00f6060c518933b139e059c05286e10b661714027856702aa060c0688a312676273c2b0851917a213543568e1d0bf2106c2949031055e0ae415e826905ca052c0d884db09da17341c3803f05f602bc0be819300be3e9c0df898f192a078400490750fee41e201fc04f0ace055415e85650b8a029415c86e10b66060c518933b0836052c0df81b109da17341c389cf0ac214645e884d50d5a38742fc852920620abc0e0826905ca00fc03641bf81ca380a0d8c6e1014a16cc2b285c5009e159c0aa818314624cec15c82bd0836052c4e785610a322f4426a867b0d5a38742fc852920620abc0e0826905ca146c06e809d07660c2c03688d7077a177c01fc03f032718641b2403f931e2ccc8fd83250e12139c3ce87a30f3e) (ReplayFast.packedGroup 6 0x724731873522e20fb401d91d505ca449c0bf82e504c105fe4878d5914ed05f680c83891ed101de04181f50392398c01d91d50e72017c273807702fe298a0b3c1f503920fb401d91d502ce0cf40be817f864a0f920bec2e5067a05f41f28321063a002c130904482fb0cf41f082e500220f94190831d001609848284167810607d40708e630e6e1d0c447873522e200ec02f8217022e479c7d584e709c61f74037817d0ab2423425a816682fb068c7ba848b00b5059e2ac85531b06424c99a86da82cb032c171815584ca29da077c229008d033627687ee81933ecc07b829e817b077c0128c4b182a31d493683648163028403580bd0a4a02c2035c0bd12fa02844d389bb00d626bc2fe89c10192266c0f8897f0ce6436416686c9236e509455540c9831201ae05883550012247449980bd12fa26ec03585ff02b22b34767406b817a26ec33b806b12ba1c6c058911103e228e433640bd816201ac4ae8675137e292c35880c9017a02c2064c9bf014203241a5808e819326ec05880d1015a006c08b856300b60de41e78269173a056205ec563026502c606880b1123a26349ea80ac816302c4050808e816302f406880a90b6a02c424c873318a2085c05085dd134d02f6058849908ea07c2058c0bd059a02c44dd80c9137e033450a80ee819b02c406489bf017a0b344c689bb01de01ac4ae871b18fe0d2c4cd897d24da25c428a89210a0622ca064c0bd059a02c44dd901b27ae07dc4d740bd80d62574058898d017a09a406489af06b6496c183815512f90326035895d158a02c205ec0b1017a01ac562895c817b01ac4ae80b1135e0d6c4dd898d01a202b43fc897d06f24c0450940b18142034405689330162032417580bc819326ec068898d019a03247da86730d9a17fc0ac939b1d1103be80d89ae816302c4066c2690193034405680a1017b023c23740b18142023c49980d11426054c05e80ef019202c40598ef9019a00842568ef105ce3c0a064c0d11426059426480c920d63ed2077c0d1017a24cc07781650996132417989bb01a23f3c7da416581a2054c50980a11de23ed448b858481df03440a98a13016202cc06580cd003e008417184ad1df90286068816702fa05fc0b281f1030624cc05085611426054c05880bd0196033405980ef095e007c7818ef105c60b9c77e418382ce01ac076895c82cb05fc0be806b12ba03442d18165137e077c0c18fb50dde2c142898a1302a611541f48d0e830705944df81df135e03440be897d13761fe44c685c71cd105964e085a3137601ac4ae871d0d12059458b8251135d0596569817f02fa0284499897d123a03440569063039e263408b852b159a05920bfc17d02ce01ac4ae85af047e05fc0c18a93032e14ac0db8cbc832f034444d418382fe077c4df817d02ce26ec0f88183260a3a240ac418382fa07c4120897c82ff15840c18117135e05f44be898d0866065c0be80d102fe060a0cbd2c11335060e12f806b12ba16bc11f81e5034a05f44be89bb26b6266ca0a81d882fb059c035895d02fa1ffc12f806b12ba05f438e926e82fb059c035895d01da01ac4ae907d050203440568fb506f1059e035895d0306059c08b819702fa02a4585417d81a201ac4ae871d0306065c86b8167022e26ec0be89af04d2284c5d281c6832f05f44d789bb04d225f43fc85611319060e13480d1015a0de4068817d135e00940cb417d82fa01ac89b895c82fb059c36f806b12ba034433f88a71db2284a0b3c269019303441bc80ac80d703440568183137603244df822b0cf6098c035817d134e059c2da80a91eb20f244e0897f1bae056418f83c1037e06bc134850b136105f606489bf02fa14344be417d9376098c4d7822b0306266c24d800927ba2632035c263135e08ac06880ad123a01ac4be8ed703b101ae06489bf02fa1c640c1899b0502470c035898c850303440cbc561142505f6115800907c203440568263123a05f40cb83eb062e059c25a89a7019226345098fc91caa4b22131c22b019226fc0ef826312fa29146d6858484c7060c4cd80c9137e077c4d3822b0cf626ec24d826317da26344bf8fac84c708ac0648a15137d08ae0c1822b12fa07c413180a10975098e06489bf011e077c12fc025135d08ae06489bf0cf208ac4d786df15ae034405680c9137e08ac4d78679123a20cc203898c845726ec49980d1015a17f41378025123a50b41bc861b131a045c62240c981a202b411589af04be03244998203004a247212fc22b135e1ab44dd818303e2292c8ab40c9819203444dd8681045626bc356825f1426158c0998fb91381097e11589af01a202b44dd86810fea056413b80c9022e17f435688351eb2286c09983c9050a0cfc55840c9845626bc0c180d1015a26ec340837906ea09a436587f502b20aa412f80c9078216d40548a1b03660024626425f879220344e0422b81a202b4115825f1376098c1ba86cb0d9e2704138d09924fe2032131c34b022e0c14509425f845626ec0c181f1260a07da115c933068a1ab41f0822b12fa097c55689ac84bf19f44dd8269275a245c0ac805b0d0e1954864422b926626ec0c1899b09364c140ac822b04d23a24120c425097108ae35683e1135a49fc86341d9801226320dfc1831336034405683e1134e25fc1bc811704564ea20c1c9c101a202b40df89bf03b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e426d85b7000e3ddc74e82e5091600d47b58f93002a0ccc19b8f5f1ea20ba473d91951e450056172848b006a3dac02a8f93209a3d7c1748e7b232a00547c086ad23ca3cac3528f510e6a18ac94a405589160b947a382ed05ce39ec7af919502cd00d669280110d7e03f41fc832905723a546a9863d0259001e27182e5000e348c7ba80351ed2004478086bf07f20ae445093351c120264248824f0c4a1a0a01ac2e5020d001e8c784db0b6e122c2a880070be603ec7de8aeb0d3e445c619859a800f0b9401d85b700aa190431580c1006a001c79d4035806a00ec06082e5000e345c796818900ee3cba0c4c0b905ca46643df873500ea120c79a91951cd647141748f30800f05ec01a8e630026475439a81c10f7e001c6778e6f233201dc73840558c7a106417280551a3e3b5451790590aa2307c03b855c81871afc90a40558832122c02a8d05031217c45c2923b0002030c7698f01114238220c4c7c51da6030c00080f1098e4862061c2e505d20bb47688bf71d99015624585510c7a1064172905900aa1b842b08a2f183e1f1447380778666462a02ac2e520b20664245841900ee4eac26184c515e205fc06183331d06445c02a82e282ff21c41bd83b481870b9447380111b8e270c68e407789822d6a02ac1b7117900ee01d805507c2138c27380b901860a9c03b847b0916124484990af007201d439a87bf070e070c83d82b3207642ac0bec2b9201504ae27185b703f6139c00e810b03263c740098ec280ef138c2db8077025315640fd407789c6139c172855900ee003c761407789ce138c2ac909307c20a9c7f880131e3a0e1c03b81c3057241ea03bc2e520160bb4175907b20c203f4193836d01a21b040af90af20164304314812a80ab00ec26f84e309ce3e547c7848b24e201546dd8f991e923e1c744812a80ab138c2738f8f09be3e542458551083249c47bd805500c70ae47b740559f320b940708e7f07c20d141748f6300aa42743038be480ab3dec02c80551f0e3b74241801314be3cf432985f30b1900ee26f84e30b6e00ec03180b905ca01dc7b58f69091649c431586411eda3d2c0948bf71eae46643df873502fa3d9c01c8ef682fb3dac260819682533da47b592710c8201bc162407789b60b941a280771d3a122c0948e7b232a00547a382e71ebe059e893812d9e8e3e043128f930257120c2694015a32a3e0424590e71f26005423c802d0cae03446f5412985ca0bb41748f4717ee3d7a03bc2e500ee041e0838f5d17ee003c7a282ed1cf1041e17282e905ce39e40708f4480ef122c20c8fb30c820d1403782e5001e36ec1628bf700ee00547b082e91cf901de73b82e91eb5018e01d806f09be138c03b818905ca018c5fb82610581018e03185591f35018e1f082a701e21e342ac80631fb103860288192802705ec009407780760f8426f84e3054e01dc2ac80e10209010e2418042820b0b948938fcb1fda3f441749335098e3a3a070c55905ca449c07093350982131c1c38063208e41c4753817d0086120c83c40e1a0ee0e1c031407780ee15641f082a709c6350453b406387c6018c85040778ab20e1c26f84e300ee41dc1f190a080ef0e1c27180631aee29da031c3e305ca018c0078eb480c70b9417682e9200a2fdc82940159e56120c39e8a5f0f52005201dc3e105ca004200ac6ad0c56199a009c0150106004c23d817f00ee07d40e480e11cc61cec3ba822f0baa1cdc3a1888f096a0fb401d91d50e6a298c19e83e51a6a018c082906f04f213ac84d8481212504162ea81bf08f609e427582b32076120482140159cc61cdc3a181f50392038439d8775045e223c1f6803b23aa004c3ab87350f36017c06185bd09be27b409681a307a20f92009c08300ee07d40e480e11cc61cec3ba822f0e6e1d0c447873d0f521cac3ab873507da00ec8ea8739025604a409680150026041c082853d143232bc25b8275038e0f94174833d0ce2479c27185bd0f7e0a640b341c783ea1e6c02f824503b20bba0b3c167038e1bcc334863a838f1b1c37386690c71059e33186050dea1bac369412b83ea07240708e630e761dd4117816702fe01dc39b8743111e1d5c3bb87350f360fb401d91d50e72017c0d183e51a6a071c09581d9863a4ee42de83d082572a8c177826b0255071e25c8fab064206fc7aa818d0712016c2489034837f3dbc1c4901c825704ac00a811b087504ae04181bf0255068e04180e1039200ec176833d03460dcc7d5811b06de12e40dfc4290e4105fe04181f503920384731873b0eea08bc39b8743111e12d43ab873507da00ec8ea805f02fe0bb419e91e71f5616f40d189ed097210a40df812914420dbc1b941bf8a76175407f811b037e03442b880ac837f109428c8a3b0d7208420d1c12b025a04141b9417f83ea07241f6803b23aa0f8417283e5079234d40bf816700223a44836848103131564834417f807607240fa91d507ca05fc0e483ed05ca07d401d91d507c200420c1c2a3016105fe0fa80e11cc61cdc3a1888f096a1cd48b8873902fe060c27184df0fba065c0c493350ab241da0cbcf6b27563da20c1c08322e2017c03193b9201e309c1c48f5682ff020c0e483ed05ca449c73187370e86223c25a81f501c21cd402f817f0642018c7058fab09c6060c0c4ca770ab235da0c1cf6b1ed2106427a417f83ea) (ReplayFast.packedGroup 6 0x4a8472c895f2165070e9ea8046831302640e180fd038e06245d841c7855202641c8941f069a14620e1c099283e034407e8ae113aa0aa4298839125420d3463940fd8386071c52f80fd004610fc5ae41c381a203f4940894681fb0344574802317d203f40e18099283e1fd452f4189a5c200b207ec1e301fa0264a0f839d14bd03f607e861301a2008c52340fd86ca02640f880fd03ca29d207ec36503ee20740f18099283e297c21f81e10d161acc7ff868d069206241e6915901f907de1b281f103ca02620f8c1e301a22ba452381c714be10fc66341e3825e026452d81e306ca034456081e591ba507c21f41e3880210220f0c5fb0d161ba431a84e326cd071ea0f8098838736c404c41638ad60262097d3110131029608e837881330a8c0f181c714be029404c81e517de0d945f38bdf2611026604c89fb03ca2fbc1b281c714be04bc5f340a586e2058c0e380a516a2297c04c89fb06ca070c53983d504de36f41bc82f5042e045c045854683872fbc1b281c714be02644fd80a516a23d641e481e08133071c52f8bef01321a245f3409997ce071c0528b5103ca0d945f781c314be21ac64b9157059a0efc1e480990e221c341f3834909be1b2c10c82d304da0dca0f0c3bf1cbe2f9a0e1c0a516a2071c52f820303c102960e180690149070e0348ae7038e297c0e18a7303e2206a0e1cbe717de070c0348ae7038e297c0e4c68911de00241d082cd14262ed20e1c1c714be0f5c0e1836517de2f9c04781c9018a07c64aa878683930f5c0478be717de2f3c0e38a5f17524c1c0f88bc283872f9c1eb808f069607241eb808f038e297c0e18dbf1b8a1d9c5f741f1838637da0e4c3d7179e2ea40e38a5f17864c1c5f741c7906e071c0ef836501a22b9c0e48a7304de15845db83790ada395a0e4c1c703be0d940e48bc316c22edc293850d14322ea20e3cb51179e071c4fd81c91786491c5f741c7811e19ec0e48bc3179e03445a88ae717de16ec0e38bdf1eb202a41e4831f03b3151479b41c783922f0c7d681c68393078c0e484bd03b2079630981e186e202920ecc9fb039229cc1b2942d1f222eda0e4c1e317ce014c1b28a8300a60d9404f8ba913f63b5c0e3c009176d070e2db8bef2382297c9b381bf92aa0562065c1ff019506f681e845083474a2433540ab81560de2029c0530cfe44f471d8c7706be0a1c16e830f09da0b5c3d940538dbe274c33f8ea10c0e182471d835f050e0c3c0298e0d24d212247d94197884a3e120c9c5db0d6105f650580a783262da40be83a7055242c41c880a70ab21e34324419382fa2db40c9868b16e1064e9f58b6f02fa18ac5b683a70d32195491141898dd21a2c32685fb1bfa2e5431b417d96e2507c3ea41678ad6011a0b2cf2504fe099a0b1c6130149020e04181e082ab020c0b141418106479a096c0830f8d04ae04187268253020c617411381061c92083c0830ea90416041919081fb020c3a940e181064682065c0830e510306041914e8173020c0a040a78ab20b6c324409987ca2d4203bc8f1011d018e37c86fd2759015653085d9152101460288221043e2dca028c953044a2642021c431174d00ee63589c516f900b62b9805a8043002461a401d8ac630d200ac0150546007200ac015133a4c442b58b7f229631b200ec573191500561518c8a801f003c17582ed1acd003e6a482e91a95001e26f84e309b616dc01d8007002a003c00e878901fa0b9419680d10022156478d83f30f1a082c7ec84031f62381c784818120b2079c27881530a4612ca00ec2e5073e0042007c4e309be00742ac80210712136c27184df003a1564172802d001e014453b84e309b6137c00e855905ca00b40078e651b7602e40318055208e41e4021907080c73b047518f1f1d7101562db84db09c6137c00e8e390416044499a84b508421b642ac802105ca00b400780511b76063405c803305da0ba47fd905f20ae307c7958efb0e6e004c02a8743020a025407d81c1048d015627184db09be00742ac92b9266a1b64172802d001e0a4c028ccfd1ad60ba46bb402d8ab2449c19982e304c2007c01684b309ea029c32388da80430b94834802117ee003c3bc9000804341a4172904b1f360b9c0709000803b156483b8021003a03fc08981111f6e367c17286db224e41741748ebf01e24654909878d215207048508e0121721dac39c8f2a8043156483b80210ab241dc6cf82e50aa6015482e82e905ce3afc8038051191d01562ac8d9f00a900862ac8d9f05ca154c010905d00ab449c53b40218042367c17282e905ce3afc8039195084629ba01ac2051dd100560038559000e005417285b709ce138c094800f21263b0c83082e905d605f483d40158b6e139c2718129006a136c00a80630966027c25640158b6e136c27384e302520054172855902ca018c2568055098a0a6a031c42114ed015627384e3001e3b0c01980b908f601d439b8743212606340b284db096612b425a8507012a07040c28ff10256004c78e81bd278e0e040aa9254802b005401ac5591b4900561728261006a12cc29882e504c200d48e98014806b1064210864a802b0b9417180cb04c212b42628f4f0535001e26f84e309ce136c17280071f2a3dec6958f8f0916154400791172756131404f801523a60b8c127821c802b39fc7b18c5f05d2018c7a4400789be)) (q (ReplayFast.packedGroup 6 0x16e01a800500b614641b0847b1a26035202dc00500221c0402d830f01e2134406180230a4213ac16c40c3806a02fc00280d680b712d401a800500b60efc46080c301af11ec06ac01119d235f46ab8d931b5236ac0738037062e08042738128818700d400280110a4203740788ce91afa355c6c98da91a0636ac02f8037062e08041768f208127004407380df19ed01e600882c480b712d401a80050022136c27584fd004603546748d7d1aae364c6d4803301c60bb402f83170402462201ac4ed000a004401a80411b3633a46be8d5701ce016c07d90f90bce147c23d84b500ea1cdc3a18bf31a06315c6d3848b0fee368a02dcce9000a355c6c98035008235142aa805983e600446be831701ce368c06c807502521cf427284dd0f3236ac6d38bd711b635ba020c0d719c2011466a4035a1da00140088ce91afa355c6c98da301ce00dc00c90f9199e179c23d836100ea12d426887371a061d0c5f9401999d200dc0088d7d062e1c0c36f86fb0dc21c046a281f3003213746d38d6508261304681845d008221fa00ccce9002235f4073805b0281001603c8005055e1b5402c812f0c8e1b741518159017e357c9174005800a0e9403c400580f21b5400c8f7d00f2001400c80c30dba1b84157804b02b2024c438810b0069030e36f86dd01860aea067c63102b1024e68886311a1100d602586d50dba0abc323839502b24c4c6af401989160062002c0190916006423d80790e061bec3808ce91b36368c01c840b012621fc0028d29031a0abc0088d7d01ce368c6b183231b5600d492c8d6e806b1b7401a82a31a8a05ec0584093802235f407386df0dc21b8c157819902fe054c6b1887105ca070443180ff0e6e372c3a18d6f01260bec68140059b46030c00282af1ac500160bb80111afa039c545873513be36a48b88101000a07e46d5875b1b25030e36a8f7c8033008c06180790226006467482af1ac600e40088d7d0dba1b842ac8d29019e16142f987d91a89033e0088d7d01ce1c0c37d870102e62be40cf807110fe20246a2401989d601e42ac83a5004601e438186df0df61b7437086e30dda16142f9801910e205fc0a980cf021a0ecc28e411380f2008c36f86dd0dc233846cd81130ab20edc69086ed0b0a05e42f98d3e8227008c36f86dd1b360034157862b0ab2348408986ed062605e469f4113802235d46ae831501ce05cc57c819f1746343c69f910b0fb901e60898cdd1b02016408d8d89025e360c03c862b0c5a362c0b1c4ef066e1a9203ccd8100b204bc6c18481002235c407387030dbe1bec37087010dc6058c8f684131b0a3f4c72184670f721fac39f817300f1058e0088d7101ce360426080fd25be3612097c6df0dc2121c931411b80220b22089c113002235c466e8d8b1b123cac241873500461ebc5e2848b1b05044e00882c9022613bc19b811b02c604bc3524163a47615a462b411b84b6044c21280110e061b7c37d86e10e021b8c08d8163052e2fdc6bc80311ae2337467c8d6908ce03641748023059e0704484418980221bec6f0416380221c04644830a825f18ac6c480111ae233746c18d850072321208dc4250e061c0426c86df0dba0aa46c48cf91b0a12dc609411380221b7c36e82c90c823624245800c81fb36042688cf881b301bc04c82d081af00e401b8d4e81ab019c8ca80c385b2026604c842719c5026623e848119c1019e6818cfd0902333202dc7030df61c043718ce91a8a05ec0bc887f02be34a2016c7b9020d006600c84830059006620b8ce102f6343a008c01901aa004436a82a90186191200cc0110daa016c06c801880b7004415486d51e023e7a008c2a30022016c36e80bf14da36aa02dc6dd0dbe0044006857118921b8c36f86dd01360aec77f401180ce00441ab86a309da1f6c3f440118022016c36e82bf0ab236246c1800b0c6209ca033c01100b60afc54b401180b61b7403383670546056403580991ac633a400880d702e234a41ca81791ada3512008c35706be1f6c6d18633002236aa04cc36700ce016c36e82a302b201ac1ab809919ae03f43ed80d702e20e5468d8d6d02f234e207ec35f0022357a04cc3670dba0a8c0ac835f0c6218bc04c85590022369204cc6dd05460564317863100b60d9c1b4835f072a03f404c801119d503f66d284630fd102661b3835f01320044695409980b6019c36e82a300d60e541ab81790132351c10387da81330d9c1af801080cf2ad402dc2b50566016c2b8802319ba362424184811b0243b46c1405b85660d7c15a86dd06ce33746c482a10096056402d85591b0618b40088d8a80b71b746c4804b00d61c0c37d86e10e021b8c68f817702f2119c69e815303a62062016ccd100ce334a011c1630046159404c402381a2008c0978365005a016c43083531776011c07e8099074e0aa400582591076470c14e84350856046c089877c80b7034402d8ae9038e2ee202dc023013206245d685bb2622016c0be4189838e008c0688adb0312034404c9311158106262dd805b986e062402d402d813200b407e8be300462ef45e4809921fa08a49888b4a825f034407e812f15c22ec40e3c18925c2016a0c4c573013104be1dc8098804702641d38099025e0ee4097861301a203f40118ae0825f034407e80990312070409781c717922b845d88b4b024e08941f383c90a62) (q (ReplayFast.packedGroup 6 0x1b84380802d1b0611f46c087a121c2062c4ec84671a7a347c25a8bdd01f900b600386dd01f200446b880050e061bec38084f9005a36043d08555033a062c07b90dd08ce361c69e8d1f0a361ab407481f500c21f7425a875d0ec645d43de87430f32223c67c84c71b0a1f8c20684df1afe1fcc5388d2f077a35a2016c0050dbe1b848fc4007800a125c36f87010e06001407b84ef000e147425a85d50daa1bec36e8d89001a00b46c080fd009a438c09781730c8e0cdc06d87a100b207b423380971a7900b636e80070dbe3624006800501ee008c008847d1b0619042b68590800f1b7c36e86e10a2614340118d8908aa3604025880a800b01040168007000a004437d87010a2a06a2020c041243a001a020c067005a11ec003800509da1454289804119c6016c10780cd076230442e9833719ca33642c38ceb0946303202dc02d000a145400886fb0e02016c03284690d89019689e800680b7019c0208ce30022336c002802d0a26001c276847b0e0633948e584dd081e07b410a820908ca337c669918d062e03a45e34041800a00b428a800709da004437d8701054a1b1402d80db04262d0c0038209041e084c0028011005a142428985b70ba212440208065009635f46948d3725363512032c5d70dbe1b74370804719260514605405b867214ca016c02d00ce008c04c802d0dc21b7c380845500ce338c032801119b6001c00286ad0df61b14260851119ca118c26e8cdf0106337402d8cd2805b00b4033c555000d00b601680230dbe1b8422a80d8805b008c06c84b5000e004436f86dd0dc21b8c0168d770bc213442c28cfd02e61f5c17282ed15523542016c0050a1a1b743708701004612042c28173000e155c00280110df6144426084d101261b146be80671a52369c231803309ba364c18b81fd0281001e00386e10dbe00b406e86d70dba001422a850d0656104426884c124c6007c00881bd1c2a1c0c2cc805b26fe07ac81c402d81ba001c01680b9000a01d406786e10dbe1b74011850d0546202a067c007004602e400280dd005a01d4241805b1a8a037400386dd0dc216140cc802301720014016807509061c0c37d870110fe00b40fa80070dba1b842c2817301ba1b5c1958559004602e400280750906398c39a917123fd01d602d80110dba1b8436b8d751a7e039c03a850d065616142ac8173033234849c38d0e80eb016c69f86dd0dc21b5c03a832b0b0a48640cc80f11a1e004c67d407580ea033c26f93ab1b2d033e02d8d3f00ea156469081790a0a145c0088d750046017c35687030dbe1b7436b80cf1b3a366c0418d8d0672036c106859b1a622a946cb85891622343c0cc80b10cba264a067c0110df61c047ee407581b2008a016c0070046037405c80050dbe1b7437086d7005a349c2ac832b019e3682016cda9002235ec01186df0dc212042418da11b32016c506841108aa350c680903d096a05e406b400781ba02e400286ad00221bec38085150916124436280071af636646d480e71e561cf43cc87e9002235ec3c68d91062e1f8c1a78d4307c20a9a003c0110e021bec362849109161424289851508f61ab43f4815b0f1a001c6ba8d771ae600e420584e3040211943d887b90ed21cfc03a80e5012634ec0c2858b038207546858d2d0206069a003c05f01ce001c27180df1b36364c4988201062e00b206fc4e301be3634498921b1e55037e27180e704020c5c0aa400781ce017c6ca8da31b1e3cac10083170e7239cc003810481bb02e400280dd1b0e037c69e80e30a2a00446b8805f0d5a1bec380848b0d8a360c271878d010635fa071c0df1a7a361c06e80b9000a1b7c370802301c6143422a8d8108fe15646c140e3804607d40088d7101ce017c38186df0df61b74370870101f206042ac816908ce360c23f8d8108aa130425a80fd1e6e3614447831125861d0206fc00501ba0a9c00886fb0e02062436240dd8fd2122c01180b901ba120c6c440dd8fd2122c05c80110e061b7c37d86e10e02347c6b88d81141a104422a903d19f2358425a8d4d08ce0bb43bd40d783ba3552067c47f0a1a11546cc40b98172001436f86dd0dc21fa424580cf0a1a115467080d585460fa2067c48b0dba1b842c283a519b902e6673801119b6001437d86dd0dc21c0405c855919c6019427180d50b0a11ec28a850309221b146748ce112621e343dc8cdf062e080408380e919a60a9c1028b5706b20cdc02580cf19ad035600286df0dc2144c286802308aa026604c8ce88173063466e407985462e7a00cc64d086d001600c800500221b7c36e807901720032061c6df0dba0aa4006400f8022003c67b8cf305ce33d203cc005091601e400882cb01861b5c1c4855e818701e400280110e020b2c061832f066a0c244ee40c3870a27740088701061e03c406683c080f3001403c401980320014008849e80b31b7437085f300b2061c2c2405b8dba1b8402d40198032001400880b985520b1202dc5f32205016607d90f90be6148427587e8806b1b7437085850bc21fa200cc03500b6364c6d480590a0e00446be8ce9000a355c18b85f31a8a006493885591b4e34a426f80b88033351467480051aae00dc00c4059800a1bec02d8ce91aae00dc6c980111afa17cc2028d4507c6030c00ccda300320162061c6e102fa1b7c876848b1b36008c2168b5516b1) (ReplayFast.packedGroup 6 0x441d3913316f6003c5bb865501a22b1c2b9856512a6029c0908f0f003a4d7c189815f0485007606880231e1e1fac7d982ac801f0054008800f07722dd2007c0150022003ca0f8b7a801f0054008800f0ad62dca007c04b00461754356861301a200545638011001e0e9c2b982a912a6159430685190626029c72885830862048478340158022507c0688049002a00745868b1300220e9c1dc8b0f017e1a1c84d804b0041012600e8342802b034400e8011002a507c589822d003a0044a0f8b13009637b4011401d80b2016c00e40218caa008a00ec021003a01541378051257a01242b2801080ab004400e805b110e014400e8055001e0024010805b008e04849b683790c2a10cc134891b17f9016e8a5805080ab00741f0805480a301440078025004101464cb8011001e0b9402889770b6a005495489990696264c062864d132a204c7ac4051925612d44cb800912ee00540088051042e0f9c1e4928121622652028c981001e0dc4008802125021fe44ca83a71b5e0aa42b78269058e1bfc05b4021802215ac02880210022507c02d914b1579016e6348a9100a6318a028c02100a2016c007834b0d5a012c28c405b87c2016402ac0550bba2a4202cc573002101460088573002215944c992e11859012e2b7801080430074172808f001d00762b580118546012c63a805100b61854134801d0042321c33d835f061e022c00884bf1801008601080152822320a010c05100b2012c63a80d1162a008c134801d0c2a00641e380b126da008202dc01d002230040258c7500b610cc010405b8096016c63a405980b2012c63a8c870cb60044600842f00b74c846414059802230040258c75085e09a400e867b06be4e4418740519906012c63a801d002230043fc8020803b034458a80111802012c63a8a9b04de0dcc367861b085e10cc00e80228097005402582311905012e00784ff0096321c00a8c830d122a6c6578b7c80970014007867715ad0046007804b190e300c63a80111906014401286c30bc63d92028c005001e012c6438c0318ea00940088509004619440ac878104ee0d7c980810f250e054408a845a8097003c0258c75069619f49fe80510882378c0ae4051801e012c63a93fd06960144304860b02b901460258af118e9012e0258025001d012e0258019001e02a4340805106161fec19d835b05722df488c83e480a30054166909519050136119939c8097003c0128015001e03146414011800a003c436926f18e9003e007856d002101060cb8bfa801f003c15180110ad6028201dc431004500d699b879325f500b63c981ca801f00ec004802d0082003c63a8035009604749c08a9a801f00d4025811d1fca003c01680410022077c643803516fa087c025811d007603440b9804d180207440458091153619fc641830d06ea005416686cf213101362d58e47089a19f41a38e310be2111a025c0d1005a2c54020c867002100ee01680d1105605cc01a80d108d600b41518eff186900d601680110baa287c37286f2805b15ac008401b81d20302008c01b283e004200dc00f006a00b400880410cee0a8c50f80d1162a003c0298a9b007602ac08b8127023a378c61a806b0886006c59a8c01128a00bc52881a5246d01061518c751906287c1b583c90bfa08941df82cd0cde176c00a401b80a6022433b8407089a006c0a18dce806b0a8c5be402d854631aa008c2a3005a00d40088bae806b00b450b800f13d60a8c50f83c907ce08a42b98912805b00b400a800f054600d4025804d16fa298402083c916f2003c344870d0d963f8c004817c809b0a8c0268c6b008200b402680150792319c452868907ce45541f2822304320d0438884df0259013602582a3005a0054007822506d60f241e683cb07820efc0d282cd008222dc64186890cde072c01d86c70c02180c091811906921a3c095404b801e0344563835305462c541b583c900830f049a683a7071d00d600780d1006a0d4c77a8ac6806b003c01a8b7d1dea31aa01ac00f006a010477a81c28083003c9ea80a6806b15f40288dbd16e63e5c4a9402d8546321c016856f004500b60078b7b18d2287411282a3190e0e9c0169055140500b61518c87074e11ec0078b7b18d22874112801518f6320405f869104963f82008c3a7143d003e98882a3002a003c64180d1162a20dc0e48c86801f003c41b8c86801f005454d86ad01a22c540078c7519060e4c1e9400f84de37f40df400d919a1824305845302b9001e32a865f02b1001600380110df61c04362802d001e001c00287030dbe1bec36e86e10e021b8c0c593430ab216040068dab0f42016443f81eb1f15003e00380050daa01040078497006a0adc32280c8801f003c020c005008201fc00380110e021bec36286df0daa1b746c4800d01861912020c00700221c0437d86c5000a1c0c36f86dd1b12347c24b87a100b204cc23381751a79001e003802d892e0012007c1a10009001e00383a5001e0a8c003800500221c0c36e86e10dc60af49a180b7142600b415b828b0081003e1518007000a004436e86e10e021b8c079819b057a063c0409343003e013418780410586449400740418e02004418787030dbe1bec36e887f1a0e342c68780010c2a0bb4557402d800a1b84371819502a5001e00284971b12001c36e80f90046001438186df0df6)))) (q (q (ReplayFast.packedGroup 6 0x1dc103883701f609340ce83ab040e01dc07d883700a602ec09c8f37169e036c26d800901aa1154833908b210e388c18c82a721f6039c7b98f070202032a03bc7190cf602ec36240618e3217b4030406b86aa2852003c007001201aa003c0a5027a046c03b8133020e4efc003801f04060d0a003c107277e046c052813d00ee04cc03580071dea15d45124007820e4efc07581690236029409e807702660d140118a3f26161adc13484251d12001a083c11b014a04f403b8133068a0f940838025003d041e1e483c1036601ac43a8e1c81d703ac9df806b0ac6008c08d80a5027a01dc099834524ba053400f407780ee4efc075c0a5027a046c03580eb144a0894068894700da03b608e8567030503ae2b0806a80ef01ac1aa8077003d038e2b6818280d7295403580d1128e063c77f406b80d6038c007808f24020f240ab834280d7038c00792010792029409e80d1128e3d6403540e381d6161c07140eb8686041c075801f01da029409e8a55020e046c0ab81df026636f41e483c1034a44bc38486b481d703ac08d4157814a04f408d92b70266077c00f80eb84de0094075412f96ce02ba083c0a514aa04f4068894701da069c0538133020e3d647ff8169015e2d9c2b6801f02ae060a083c0a5027a251c17280ed025e0f241e683cb078206940d9912f202a170438486b507d60d24083877f036a103474f84a11dd610b400f8921004506d69b681a99cb2060a0d3ca55257e4efa0d1c2a32421007e151801e82970a8c0a5407b854601ea0d0c2a30585067e15183d883370a8c7174199854639120cbc2a3047106561518956831f0a8c742418d854640220c4c2a32515061e1518300830b0a8c5094181854624a20bfc2a311a105e61518b8882ef0a8c5fc4175854629fa0b9c2a315ed05a61518c2082cb0a8c5af415d854630920adc2a318150566151888082ab0a8c5024151854628a20a2c2a31481050e15189d082830a8c583413d85462e6a099c2a3198904be15188fa825b0a8c546412b85462aea094c2a3154d048e1518a6482370a8c55b411985462afa08ac2a31945044e1518ba0821f0a8c665410d854630a2085c2a3194d04261518c6081fb0a8c59f40f9854627ca07ac2a3148503ce1518a5681db0a8c66440b185462792052c2a3074202c40688947014a003c89b800925c63162052d13701da02942b380f2814b0a8c4978a3d01a2251c13480a5016103ce4978269068603ae1518c591f9228f2071c2a3193e332492f85d681bf194401140dd969a036a06cc2a3167e08b41bb40d7836a003a035cc7300d5025e477882f264e064407a40698b6a06cc0db8c4c80b306bc0759300805b1664007401f803e0344034401f803e2e4c01680b101a22cac04b8a3300b203cc6494059801e007c5c980d700b23054994800919620694a0a8c4a81af007c89b8b92812f007c084808f01a22cac01680df016100b606c801f81ae00b400780971896149c00f90731465025e04b8aaf003e28cc1f080dd19260a0c6db806c81bb025c00f8a33155e02f42bc89ae817b087c12a4097805a003c00f80dd1465007e65c83e101c616bc05e80f9003e400c2fb8096817b32e407180bd196a2abca188cb081bf003c971810c80db2dac964406980da01a4649802d172628cc59580df016203ce08e8b271491037e01680d987422e4a034c561189600b45c9806d146615b4058856900d2393c595402d80da28cc06f802d043e03f2016c0d701be01b451980d9005a0f9a06cc06d01b1037e06f83c901a22cac0798c4b25c239644d740f399260344595806d07c228cc0048aaf01e632d404f8c150122299c42540df80da324c1b58a3280db32e40368b93075e038a036c06d0216023a036c06d1972042c06f8c9280db16a429881b723c22194036858e821b0024625410b87c204265c9885b09fe2e4a071c10b011e0f9c6498229135e04f4595821701c6042c0868109200504366588c150e1e3c64364811721b24d6c007410b9926038c0858567186e26ba085c3c907820694900800f1926038c8978c4a8213324c0d28103020b06dc00741038b7622bc55540fd8ada26ba07cc103172606bc0688b2b1eb20f241df82dd032102f62d7809301720ebc2b485610179007e60a85af01fa03e465a867b0ac20f1440c80d104c2007c0148ab5109103e665c83af001e0f041e480f881fb0ebc0078cb902064fdc07e4103982a0ebc65881030ac2312a081c1a5282a003a07ec067196a305407cd033196103ce77a8b9281c717542db8df71e4d037e2ea80991fd2003c0db900307ea480206ec009257e312a06cca33023a049c4d785791895035e0688b2a819f0a8c62e40cd82ca4b72064d2d702f9016634085ad00b102ae84390850b123eba00bc473058a005c0554005800a068a062c005139101de0028076818700149e240c1800a4cea05fc0051c3d02e60028108816f001445340ab800a29ba053c005044d02860028ec68133001451a4097800a2d1a049c0050f09022e0028988811300147894083800a436a040c00515ad01fe002927480eb0014155406b800a4f1a033c00514b101960028f1680c30014714405b800a4a1a02cc00526490156002841a80a300141fe404b800a1792024c0050e0d007600286da802b169c0074011800a275c537400f80224c440258023002a) (q (ReplayFast.packedGroup 6 0x26404d80db0e3d013e0278059000e1a2406f801f08960f1202cc1a501d601a40ad8059000d01a603480eb06b6013c05a811501be007c9808e5f000d01a607580b50e3e020c0ad81a500d103ae7f4804e816b0694027809b00d2056c2dd8009225e05da034c04f000e126c8db8059a82a06c2027c04f021a037c00f805900d2041c07d80090312066c2bd4089816a24b407d80eb001d01a60278007021a126c06f801f021a12e4004819a80b304140d2804f000e0024028c10d282a0422027c0a90132026c38f80d101b6013c2a3800901521a041d08068809f026c04c871f01b606cc2da868107ea08ec028846d1eca0164044804e81b7026480183f5078101362da80a9009a041480180b5125a333c06d816901b1046697081a881bf2d9c06f8053000e0d2c05784e125ce17fc33782cd04fa03b68a4810c81bf014c0438105020e037c58b871f027a05342f481e7013a036c16e83c481d704cc09c80da81bf041c08280d901ae003c36c841f0cfe00fc85182370c4d03660828107031d026e04180a90e26010c06c81d880bb44dc38e805c80f715ac03d408b81fa049c07a407b87ae1584068806b8ada061202bc173023a055200cc15d0d12043200bc0fd023a03d2008c5650ac20042000c00106f2052a008c0110922146429481bb003e067406883770b620024069812a802300442b180d1003214a4154806b00f611342808009156a438c02b808b002e14d40dc86a280f70aa43068459223e12543c7406b8552113c239809b00f5004600c8011089e0aa4035847301371584615407b8c921afc239401180320aa429483550b66158c00c806b09d62bec00485670a1a438c00882c50f8a1a8c32288e30c1e2c740b681ad051d01ae00c86490d761ae439640198aca02bc2b0842501a200640dd809b003e3aa40cf401981a200642b280fd015e1094035835500f6007a035c0190aca02bc212806b003e034406f406b81ea1094226806b021a4c2c08c40df81fa01ee0048ea9023100662b2856100f6006406f844d037601ac06f878b084a065c07580ed0245065e06f878b02ca03b68a18ca481d7217405786e9261603e438d8ca506ce1a140758f050e19006603d8565084a124c2248009015e007c2fd801901a203b40cb861a81db034400f85fb01da16fc091817584de186a076c01f0bf60d9c30d8269073e0b2a03dc49101a20f842b2856101be11340dd885d00d606fc0aa817302ea03b403d41bf8aca037c2b081bb08a619dc6f18945015e1ba40038dbb17961a44081870b0b6e00b20ddc4491921067e004819e81bf02bc06f801e802b019c079801506ee4adc03380f3002a0ddc1a281bb029649fc178401580ce06ec0a580b1002a07343c983e6802b019c00a81df003e06ec0a581730162087c056857f00ee12fa0ddc01503760ddc0df80b1043e15b405641bf80ce36f407941bb8a1a00560588353044a06ec0df81c3087203f487e80150b2e071e07d802c83870d4c05880671dea03ca0dfc0b106a6019c0798a5102e506ee0d281ba837b03ec00741bb86a6094c0584023890a008a0dbc47f004506d62408022834f11f401141a38906008a0cec65b0045003e2cd800e831f167400741898b3e003a0b4c4a5001d055e0dd800e829b1724007413d8b96003a09cc5cf001d04ce2e8800e824b171c007411f8a6e003a08dc539001d041e2d4800e8207169400741018b46003a07dc531001d03ae3c585f480af015c2dc40d98cf60c7a04bc67d07fd019e04b806706ed025e08080fb0d5a0364075801f000e325c16681010d02169c04b80488203001c07e80eb02020d4c007801f0d12455c24d81730d023ee432d8569004504060078fe901f903ee00486ad01b205cc075801f0282062400380fb0e0a03ac00f8c9722ae1fe4166849904d22a044ac835127220c1a07dc1730282001c075801f03121ab406c8c970ff229e425f40eb96ce03f400380c3a50202ba033c007106e014c07e85bf003e17f403380b101d60b34061800f25ca05cc049924706a5030e41b8067016216fc33d80c3273e0d4a075c043077d019e0219201001e19ec033800902820d4c07e8c0f0781039e7bf879306d501ee0b9815b02aa059403d806c81ab045c08f931d0305034e44f801e817f0e840c140bb81a205ca055c0d101f9029607b821a80ef10bc0114073992e007a030c25d0045010e00480610cf64fa403b883704d2010c03083c9000e014c0558073015e0f140d281b7001e02fca0a815b021a1a447ce4073906e0f2403b804304d2001c02980ab00c236fc0308837079201dc0218269000e014c0558ca90cf6003c05d81a5014a01cc19d80bf282a032e1f28164817f011c0818108817701841e240ab803e02ec3fc809e814b0fec06980be808703440308a7b0a12008c03b83c9008501861af8060813f032c0234061800e0ef41668053003e01840078c9720361a1424c855b0f81018603080d100a6007c03b80a50046001c1de8587024a002406a84552642194405782a9013e0cc40558c2305ed027e1d2858480c301dc0528023077a01841e4900301a2010e04f800f106e014c004801f01ce0d4c02381a30085039e00f88c9019705f41b593ec817701ec1f38164814b0f7c198813880ef0f7c33d806701720a24321406186be081c41b806100ee03ec1264077874a) (ReplayFast.packedGroup 6 0x19fc06680af27ae0b341df93df0792042c1f38579043e060a001c00d09fe003404780030e0a003c00880150156009400180070cfa00a405d8527219e069400c4029804a000c33b84388033126c81991cf24050056008800101a20502008c00d004a000c33b867d000e00640008011019e05f40bb834500a100460068011011e0054071400f81f60494082800e802b0484003802526da0de4212826925023a24057401180020034047856d03064b84084400d80220dc4000800d030a05ac1d29205002e43441e4804c801b0004008913700b2005400880290056077c006402b828a01e42b68a89030500a6014816b074a0e3c1e48ab5055202bc015816b074a0e3c1e48ab5055202bc016804901e900b60b583a5071e0f2455a82a9015e001c969836b022500ae024810a8053060c0148179017a0542014c00100523bfc0be4029899e060c03692e127d9005689b80150d5a00441b8800700524e0400f802b0d0a4bdc270402b86f20dd43658bb5059a0b9c1df83c9101a0f940894029800206140c0816b074a2a6495b401d82ee049c0aa40178116042200ac0010022065402c401181a2005400880b1002e0d4c11080be802f01740084015802202c400a807b164e072a00ac5dd06a5004600085bf002a16dc0a080b101e600441bb8ef5068a4adc6de83530792049489781a5038a051c1e140118162004400b82250ada0d4a00bc3e707923962008c001002a16dc0588183030a087c61b81d106a614340a5400da702007a000c5650002002489b4001805a002400085610ace00340a484cf166a012a006c02d000215849228563166a1462000c02d0ac600342b0924503de00b463c802d001a159c2b082490ac600a40b780a100021874052818300222692000c567005a0344014800d0142181c05792450012001c0b780b30ac2133c12485290a9e1c14314818304d221e400084171b66015c00b84b70b2500360068137003a159c01e8561005a045c2b180d10a32060c5fa826906f200fa00ec00d026e00f401685670306158c004867d1b9e280424c80070ac200ac0578fb324d216dc2c980f5227e042a006c567005a03440a780090a52003400e403f8b7e452c1a9402d81a21594016801f0ace060c00485ab007e013c7cb8128809f00fc2d98567030616c4027817300ae4e0201fc5b3001216c4058814302aa09bc01f404f8122013c25f403f809e117a016c5650ac20094294801d007e00b42b3895f004a255400484cf009717740418128805b0094294804b0ace00b40c1404b801200940258064807f14a42b085650ace153c01f801f0306109403a8077003a17e40ba802d86a602c407e913f0b6e16ec2cb802c80ef159401240758aca00642b280090ac20196094856703321772027c56300ed00fe294854f084a158c00f803f033a1db400e404b8a52034a01fc009003e14a4095803f001204ac2d981030b6205140ae80910976126c003403f81a20192017c3c70305000e025800307820f2400c8025000a4ca401792b7021e00fc00183c10792009403f807509f601360578049a5a6001a017c11300f23ffc0264003800601d40174003836606940428049000600947768295009e405424c8096805f06cc0d781a5010a01240018005004a02049378c0309fe1c7c80a8499012e00bc0eb819081030694068804f800a020404780b7000e000c04280490a4e0064867816502e6013c0ae4085800a021405b808e810b1cb4012835504ad020e0bc8dbd0229019644f8376804b007c00280248033001400c80d101e615b42b081a100b33bfc096405187ca0f241e083bf034a04141668dc8809f0d1495b83c9077e0b34551801f009e02bc9eb8006809f4fcc8634049800a04b406881410096033c00c80b702fa0d14024801f04de2ab400292b702590126024804d815e181c9d6827b05190126002812d0096033c08486e90d16012405b817d0e1a21a41e4801f078206cc3b080212191012e00280808093011c00181090b764d92001c105000a000c01fc6d900c9000e00c8003024a0362001c019007e041c02480050006003c28785e903ce0f146da91291bbe0f02001c019007e041c002811f078a447440c84ad05c212ac8948235003e079c0018626807f041c0a681bc8033023c002c007007e006402683bd036604140d280a700120014025815d282a033a002c5af0d0202a43fd80051ca5012e0048019079200fc08281a500a240cc026885b007e00641de83c9020a06cc05380cb00960cec59282771f7e3b8a00cc009077e0b3416e80df003e0134053803f020a013c00381af034a433c64b81910031013e003852702124254067404b800e02bc27092e701d900fe026803f0d02012c801403f809a037c01f80a7003e0f1400382cd0bfa19bc9728018807f01342d781bd009a16bc01f81e7078208f4027403f809a16bc051809d007e053402c813d01b9016602685af014600fc0a68084807f035c007811f007d013e0a6808c809b013c02c80990136013438f4059809e0414034804f020e0414044804f020e041438f80490782013c083810500b20b7c17e81e703d2081c05a80d90312472c08f811b010502d6060858f095a035c041c9ff0276442202cc1050789013e02c804f00d3010c1e0404f81be007c00385fd00d2013c02c815d093611141e2406980b2))) (q (ReplayFast.packedGroup 5 0x3c1254035801e27d2017d133000500b600789148057003c8c240298ae6000a012c00f0491007e37c8002803b003c238401b8c920e8c35340198ad6000a00bc56f00050046001800f002205f40688017072e0e9c2b58047044a15cc0078153266242ca00bc00f000615cc2b580050492005c1d3800f000615cc2b58249000a03440a9941f001a15bc7ef8ee5004204741dc81da802f000c2b98017074e0ee42b78fdf0042261a00bc003283e000c2b9898a8023000c0088166802b0e9c0014011801e000c008817d044a17542b9800f0006034412481531232396a008c0d10022003c0be82250baa005400b400d801e003200bc003001e05f41f383c9074e4814006c48f00190056007800302fa08941f3856f033a064a008d41f0005003e9888002801b034412484d702a63b92005c9b70b762682003c3ad000500160be80ef0829000e00188370009000e0038002800b00140014007800e003a004c62d0c6238b40b1800a800f2554988883711de138400382cd010e01ca002c0d1001a007c002800f001200440338001008600540a8804707823b5c1df8157027e056a00ac00500ce010c00a811927d900560028067273e05f40c08efe8023040405c4009801e001400881a5002a024c004801901ea044c08581091efe035400b4019802a003c0028011034a024c00c801b27da491c023401b802a003c02183bf059a003400f8007002206940498c970d2e17f4339849d0d5a0b9489792d70b861c240bf83e500360f9a00cc0c902f100560078043077e0b3400881a5001a007c003800505ca37240868165192e1a5434b80d100ce00240ac8155003a05dc96081cb039e0de4022821904464622008c069001f00040088007000a003c00a801901ea044c08580d1002e039a00cc00d003e001431585fd0d1242641389157059a1b2c1e283bf034a0f24388809f09be00641f383e5068207d426780e9055203841d2800a803303e40bc8fe3164a019c09880d51492060a00ac011001a001c00a801e801f00440068007003e003c00ac0af258e1fd494086810335003e008800d003e001c2fe8005002a03e40be811304e21b2c7f1800e802b0044006801f000e17f4002801501ea09c436580d10ada019c0c28374802b004400380d1001a007c00285fd00ce00540848017174e3f2401a803b04d200ba00ac067000a09c4365806b06e90046006801f000a051403c80d100ce00040c680cf01ce2e9c08a803b0a0e061a006c00d001f0344033400d802214ec0078053001900460028007002a004407a40158082001c0848011a50204ba007c007019a030a006c109021e001c00280f50226) (q (ReplayFast.packedGroup 4 0x3c4d18034801f00bc0148017000203440a98025001a00847878f8b0d31001e003800b802e01547d94007800e00bc0198039006e00c401480170002034428c800b09a22b7c74b8b03091a23d2005c06f002e003a003c06f002e004c0db81b5001600440bd800f0056005c068800709a2130426681350aae05c40b7815f0082071c7858f0d1d323b7a020c0d102be009c04c401180563f7a005c017002600ac0da806f00520004068802f0a32115c25a8d13008a01c439a873722e21d0c0218f79001601847f084d102be3a34772809503823e2a005c017002606dc037800f002e004c0db81b5005600a40178519008a01c439b87430e6a45c40218f790aae12d406880ad00be0004005809503823e14008400b802e146426684c1038e13443dd84571a2612d40148eaf1d5a010475981f50016103c3498ffc808b01bc65b80e509a20182021c06f0052005c00080d124fa385c0b080611dca03fc55c40138026155c7ba802b1fb203940d54013802649a400b874f000d004e8478017008600ac7ec8029002e000406888f508aa134478480131d5500ae01483ef0055010e84181a32121010626d902d0a4203c47594025804a0344414803f1dc90036068800100520032007d089210606d47114005801e001201fc00f0879000e0318002807b) (ReplayFast.packedGroup 3 0x2a006400390d1000e0aa40018001058e4ccc017838d00b61f9c08885591ca6007400d40038aa60e42000c007000600040c590d08003000400b9343003e394401a4003802e001c01780030f4203dc01e852109de0004002800b001200b2005c0d11dca00a49974005800e00bc07b85210002002c277806f033a003402385dd00120012006c03b0045002e017800c8007181c00182b101890026154807d1672238a003c02f000e00a400b80d10016003c712801f1c561bfc0d3802b0a3200247118def007e134401380c703cd003e014801726860004068801f0dfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38266 : (runProg 6 (evenMask 217) (s38266,get4 s38266 0) p38266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38266 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4055,(R Z7524 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z5007,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u94 94),Z5730,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2524 57),Z6800,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z189,Z4545,(R Z7740 u28 28),Z189⟩,⟨Z899,(R Z5267 u127 127),Z899,Z899⟩,⟨Z1828,(R Z5832 u117 117),Z1828,Z1828⟩,⟨(R u126 Z2818 126),Z6920,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4723,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1115,Z5377,Z1115,Z1115⟩,⟨(R u104 Z2059 104),Z6090,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 Z3204 126),Z7121,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4860,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1338 u89 89),Z5632,(R Z1338 u89 89),(R Z1338 u89 89)⟩,⟨(R u108 Z2287 108),(R Z6538 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3503,Z7266,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4227,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨Z771,Z5036,Z771,Z771⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),(R Z6837 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z289,(R Z4586 u127 127),Z7776,Z289⟩,⟨(R u91 (R u84 Z945 84) 91),Z5293,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1894,(R (R Z5849 u117 117) u127 127),Z1894,Z1894⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6969 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z456,Z4768,Z456,Z456⟩,⟨(R u7 Z1146 7),Z5401,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2081 104),Z6202,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3317,(R Z7161 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z592 108),Z4884,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u91 Z1426 91),(R Z5652 u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2347 u125 125),Z6642,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3611,(R Z7310 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4422,Z7622,(R u1 Z43 1)⟩,⟨Z803,Z5054,Z803,Z803⟩,⟨Z1744,Z5772,Z1744,Z1744⟩,⟨Z2658,Z6866,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z4650,(R Z7832 u116 116),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),Z5340,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1951 104),(R Z5867 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2920 104),(R Z7020 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z480,Z4792,Z480,Z480⟩,⟨Z1191,Z5587,Z1191,Z1191⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6322,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3372,Z7204,Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4903 u127 127),Z652,Z652⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5684,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2415,Z6728,Z2415,Z2415⟩,⟨Z3670,(R Z7409 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4485,Z7672,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),Z5239,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z5788 u127 127),Z1768,Z1768⟩,⟨(R Z2688 u20 20),Z6894,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4683,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1060 93),Z5358,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1993 7),Z5998,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7062,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4838,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1223,(R Z5607 u127 127),Z1223,Z1223⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6426,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3427,(R Z7236 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z4948 u117 117),Z696,Z696⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6762 u116 116),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3866,(R Z7452 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4098,Z7549,(R u1 Z10 1)⟩,⟨(R u71 Z740 71),Z5013,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5734 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6810,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4551 u127 127),(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z904 84),Z5272,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1846 108),(R Z5836 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2827,Z6932,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z398 1),Z4734,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1124 u94 94),(R Z5381 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2068 104),Z6118,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3231,(R Z7130 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z580,(R Z4864 u117 117),Z580,Z580⟩,⟨(R u91 Z1375 91),Z5636,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2310,(R (R Z6562 u28 28) u116 116),Z2310,Z2310⟩,⟨Z3519,Z7272,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4249 u127 127),(R (R Z7595 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z777,Z5040,Z777,Z777⟩,⟨Z1717,(R Z5752 u127 127),Z1717,Z1717⟩,⟨(R Z2612 u116 116),(R Z6845 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z293,Z4623,Z7797,Z293⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5297 u127 127),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1908,Z5854,Z1908,Z1908⟩,⟨(R Z2876 u127 127),Z6986,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z461,Z4774,Z461,Z461⟩,⟨(R u71 Z1161 71),Z5405,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6226 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3322,(R Z7178 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z621,(R Z4888 u127 127),Z621,Z621⟩,⟨(R u91 Z1430 91),Z5661,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2384 126),(R Z6702 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3633,Z7337,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4442,Z7637,(R u65 Z63 65)⟩,⟨Z807,Z5197,Z807,Z807⟩,⟨Z1752,Z5776,Z1752,Z1752⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6881 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4658 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5345,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1957,(R (R Z5871 u117 117) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7026,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,Z4796,Z484,Z484⟩,⟨Z1202,Z5592,Z1202,Z1202⟩,⟨(R u108 Z2173 108),Z6354,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3378,Z7214,Z3378,Z3378⟩⟩,⟨⟨Z663,Z4927,Z663,Z663⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨Z2429,(R Z6738 u28 28),Z2429,Z2429⟩,⟨Z3765,(R Z7421 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4498 u117 117),(R Z7690 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,Z5247,Z864,Z864⟩,⟨(R Z1789 u43 43),Z5820,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2692 u20 20),Z6900,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4690 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,(R Z5362 u127 127),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6022 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3029 57),Z7075,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4843,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1227 84),Z5612,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6454 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3443,Z7241,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u94 94),Z4979,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5704 u117 117) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2490,Z6780,Z2490,Z2490⟩,⟨Z3935,Z7465,Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4111,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),Z5018,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5739 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6818,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z267,Z4567,(R (R Z7752 u28 28) u116 116),Z267⟩,⟨Z908,Z5285,Z908,Z908⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5840,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2836,Z6940,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),Z4741,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,(R Z5393 u117 117),Z1129,Z1129⟩,⟨(R u104 Z2072 104),Z6142,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7136 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z584,Z4876,Z584,Z584⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z5640,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6590,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3545,Z7280,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z4286,Z7606,Z35⟩,⟨Z785,Z5044,Z785,Z785⟩,⟨Z1726,(R Z5764 u117 117),Z1726,Z1726⟩,⟨Z2623,Z6849,Z2623,Z2623⟩⟩,⟨⟨(R Z297 u69 69),(R Z4635 u117 117),(R Z7806 u116 116),(R Z297 u69 69)⟩,⟨(R u84 Z999 84),(R Z5302 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5858 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z6999 u28 28) u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z469,Z4781,Z469,Z469⟩,⟨(R u71 Z1169 71),Z5410,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6262,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3326,Z7191,Z3326,Z3326⟩⟩,⟨⟨Z629,(R Z4893 u127 127),Z629,Z629⟩,⟨(R u84 Z1434 84),Z5667,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2391 126),Z6715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,(R Z7355 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4459,(R Z7651 u28 28),(R u65 Z67 65)⟩,⟨Z811,Z5202,Z811,Z811⟩,⟨Z1757,Z5780,Z1757,Z1757⟩,⟨Z2669,Z6886,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z328 71),Z4665,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1030,Z5349,Z1030,Z1030⟩,⟨(R u104 Z1963 104),Z5962,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2947 57),Z7041,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z488,Z4828,Z488,Z488⟩,⟨(R u84 Z1209 84),Z5596,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6374,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3386,Z7221,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4935,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z5692 u127 127),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R u107 Z2440 107),Z6745,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3800,Z7437,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4514,Z7705,(R Z162 u20 20)⟩,⟨(R Z885 u20 20),Z5253,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1797,(R Z5824 u117 117),Z1797,Z1797⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6905,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4702,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5367,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z6038,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7089,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4847,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1288,(R Z5616 u127 127),Z1288,Z1288⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6494 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3470,(R Z7248 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),Z4988,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,Z5710,Z1639,Z1639⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6784,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z4022,Z7473,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4189,Z7581,(R u1 Z18 1)⟩,⟨Z761,Z5030,Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z5743 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6827 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z271,Z4579,(R Z7758 u28 28),Z271⟩,⟨(R (R Z938 u20 20) u27 27),Z5289,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1871,Z5845,Z1871,Z1871⟩,⟨Z2848,Z6953,Z2848,Z2848⟩⟩,⟨⟨Z446,(R Z4747 u117 117),Z446,Z446⟩,⟨(R u7 Z1139 7),Z5397,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2077 104),Z6178,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u126 Z3304 126),Z7155,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4880,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5646 u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2342 u125 125),Z6618,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3550,(R Z7292 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4299 u117 117),(R Z7616 u116 116),(R u1 Z39 1)⟩,⟨Z796,(R Z5050 u127 127),Z796,Z796⟩,⟨Z1735,Z5768,Z1735,Z1735⟩,⟨(R Z2636 u179 179),Z6860,(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨(R u7 Z306 7),Z4642,(R Z7821 u116 116),(R u7 Z306 7)⟩,⟨(R u84 Z1007 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5862 u127 127),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u104 Z2907 104),Z7009,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z476,Z4787,Z476,Z476⟩,⟨(R u71 Z1175 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6298,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,Z7196,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z637 93),(R Z4898 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1438 84),(R Z5671 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2403,(R Z6721 u28 28),Z2403,Z2403⟩,⟨Z3651,(R Z7386 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4467 u127 127),Z7661,(R u65 Z71 65)⟩,⟨(R u1 Z825 1),(R Z5207 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,(R Z5784 u117 117),Z1761,Z1761⟩,⟨Z2677,Z6890,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z332 71),(R Z4671 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1048 u29 29),Z5353,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨(R u121 Z2961 121),Z7047,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z492,(R Z4834 u117 117),Z492,Z492⟩,⟨Z1217,Z5602,Z1217,Z1217⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6406,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3415,(R Z7228 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z687,Z4944,Z687,Z687⟩,⟨(R u91 Z1584 91),Z5696,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z6754 u28 28),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3824,(R Z7446 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4530,(R Z7716 u116 116),(R Z166 u20 20)⟩,⟨(R u84 Z892 84),Z5262,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1814,(R Z5828 u117 117),Z1814,Z1814⟩,⟨(R u126 Z2812 126),Z6910,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4711 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,(R Z5372 u127 127),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z6062 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7105 u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z551,Z4852,Z551,Z551⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5628 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2281 108),Z6510,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3491,(R (R Z7255 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),(R Z4998 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,Z5715,Z1650,Z1650⟩,⟨Z2507,(R Z6791 u116 116),Z2507,Z2507⟩,⟨Z4038,Z7495,Z4038,Z4038⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R Z7525 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R Z5008 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u94 94),(R Z5731 u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2525 57),(R Z6804 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4546,(R Z7741 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z901 84),Z5269,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R Z5833 u117 117),Z1834,Z1834⟩,⟨(R Z2821 u117 117),Z6925,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4727 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1118,(R Z5378 u117 117),Z1118,Z1118⟩,⟨(R u104 Z2062 104),(R Z6094 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 Z3205 126),Z7122,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z577,Z4861,Z577,Z577⟩,⟨(R (R Z1339 u89 89) u94 94),Z5633,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨(R u108 Z2288 108),(R Z6542 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3505,Z7269,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4239 u117 117),(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨Z772,Z5037,Z772,Z772⟩,⟨Z1706,(R (R Z5749 u117 117) u127 127),Z1706,Z1706⟩,⟨(R Z2608 u116 116),(R Z6840 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z290,(R Z4587 u127 127),(R Z7780 u116 116),Z290⟩,⟨(R u84 Z947 84),(R Z5294 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,Z5850,Z1897,Z1897⟩,⟨(R (R Z2873 u117 117) u127 127),Z6975,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z457,Z4771,Z457,Z457⟩,⟨(R u7 Z1148 7),(R Z5402 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2082 104),Z6206,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3318,Z7162,Z3318,Z3318⟩⟩,⟨⟨Z593,(R Z4885 u117 117),Z593,Z593⟩,⟨(R u91 Z1427 91),Z5656,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2377 126),(R Z6646 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3612,Z7314,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4427,(R Z7632 u116 116),(R u1 Z44 1)⟩,⟨Z804,(R Z5056 u127 127),Z804,Z804⟩,⟨Z1746,(R Z5773 u127 127),Z1746,Z1746⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6867 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z4651,(R Z7842 u116 116),(R u7 Z316 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5341,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1952 104),(R Z5868 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u104 Z2924 104),Z7021,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z481,Z4793,Z481,Z481⟩,⟨Z1196,Z5588,Z1196,Z1196⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6338,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3373,(R Z7205 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z653,Z4921,Z653,Z653⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5685,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2417,(R Z6729 u116 116),Z2417,Z2417⟩,⟨Z3752,(R Z7413 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4486,Z7675,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),Z5241,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,Z5817,Z1771,Z1771⟩,⟨(R Z2689 u20 20),Z6895,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5359 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z6002,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7069,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4839,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1224,Z5609,Z1224,Z1224⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6442 u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3428,Z7237,Z3428,Z3428⟩⟩,⟨⟨(R Z699 u94 94),Z4949,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,(R Z5701 u127 127),Z1614,Z1614⟩,⟨(R u108 Z2487 108),Z6764,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3868,Z7454,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4102,Z7551,(R u1 Z11 1)⟩,⟨(R u71 Z742 71),Z5015,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5736,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6811,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,Z4559,(R Z7747 u28 28),Z247⟩,⟨(R u84 Z905 84),(R Z5273 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5837 u127 127),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2830,Z6935,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z415 65),Z4735,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1126 u94 94),Z5390,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2069 104),Z6126,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7131 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z581 108),Z4865,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u91 Z1384 91),(R Z5637 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6566 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3521,Z7275,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4262,(R Z7596 u28 28),(R u65 Z32 65)⟩,⟨Z778,(R Z5041 u127 127),Z778,Z778⟩,⟨Z1720,Z5761,Z1720,Z1720⟩,⟨Z2613,(R (R Z6846 u28 28) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R Z294 u69 69),Z4627,Z7800,(R Z294 u69 69)⟩,⟨(R u91 Z958 91),Z5298,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1919 u69 69),Z5855,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6994 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z462,Z4776,Z462,Z462⟩,⟨(R u71 Z1163 71),Z5406,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z6230,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,Z7182,Z3323,Z3323⟩⟩,⟨⟨(R Z625 u29 29),Z4889,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1431 84),(R Z5662 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),(R Z6710 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3635,(R Z7341 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4446,(R Z7645 u28 28),(R u65 Z64 65)⟩,⟨Z808,Z5198,Z808,Z808⟩,⟨Z1754,Z5777,Z1754,Z1754⟩,⟨(R Z2665 u123 123),(R Z6883 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4659 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5346,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1960,(R Z5872 u127 127),Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R Z7036 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z485,Z4797,Z485,Z485⟩,⟨(R Z1203 u20 20),Z5593,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2175 108),Z6358,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3382,Z7216,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4931,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1562,(R Z5689 u117 117),Z1562,Z1562⟩,⟨Z2431,Z6740,Z2431,Z2431⟩,⟨Z3794,Z7427,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4505,(R Z7691 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,Z5248,Z869,Z869⟩,⟨(R Z1790 u43 43),Z5821,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,Z6902,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),(R Z4691 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,Z5363,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6026,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3043 u27 27) u43 43),Z7076,(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4844,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1228,(R Z5613 u117 117),Z1228,Z1228⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6466,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3445,Z7242,Z3445,Z3445⟩⟩,⟨⟨(R Z704 u94 94),Z4983,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5705,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6781,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3955,(R Z7466 u116 116),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4114,Z7571,(R u1 Z15 1)⟩,⟨(R u71 Z749 71),Z5019,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6821,Z2560,Z2560⟩⟩,⟨⟨Z268,Z4570,(R Z7753 u28 28),Z268⟩,⟨Z909,Z5286,Z909,Z909⟩,⟨(R u104 Z1857 104),Z5841,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2838,Z6943,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),Z4743,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),Z5394,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2073 104),Z6146,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 Z3301 126),Z7145,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4877,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5641,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2330,(R Z6594 u116 116),Z2330,Z2330⟩,⟨Z3546,(R Z7281 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4290,(R Z7610 u116 116),(R u1 Z36 1)⟩,⟨Z787,Z5045,Z787,Z787⟩,⟨Z1729,Z5765,Z1729,Z1729⟩,⟨Z2632,(R Z6854 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R Z298 u69 69),Z4638,(R Z7815 u116 116),(R Z298 u69 69)⟩,⟨(R u84 Z1001 84),Z5305,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z5859 u117 117) u127 127),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7000 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z470,Z4782,Z470,Z470⟩,⟨(R u71 Z1171 71),(R Z5411 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6266,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3328,(R Z7192 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z631 93),Z4895,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1435 84),(R Z5668 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2393 126),Z6716,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3645,(R Z7356 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,Z7653,(R u65 Z68 65)⟩,⟨(R u1 Z814 1),Z5203,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z5781,Z1758,Z1758⟩,⟨Z2671,Z6887,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z329 71),Z4666,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1044 u29 29),Z5350,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z1965 104),Z5970,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7042,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z489,Z4830,Z489,Z489⟩,⟨Z1212,(R Z5597 u127 127),Z1212,Z1212⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6378,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3388,(R Z7225 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z679,(R Z4936 u127 127),Z679,Z679⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5693,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2451 u127 127),(R Z6746 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3820,Z7438,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z163,Z4523,Z7706,Z163⟩,⟨(R Z887 u20 20),Z5256,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1799 107),Z5825,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6906,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z365 71),Z4703,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5368,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),Z6046,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7097 u28 28),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z546,(R Z4848 u127 127),Z546,Z546⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5625,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6498,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3471,(R Z7249 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),Z4989,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5712,Z1640,Z1640⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6785,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z4026,(R Z7477 u116 116),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4190,Z7582,(R u65 Z19 65)⟩,⟨Z762,(R Z5032 u117 117),Z762,Z762⟩,⟨(R u65 Z1700 65),Z5744,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6831,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z272,Z4582,(R (R Z7768 u28 28) u116 116),Z272⟩,⟨(R Z940 u20 20),Z5290,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,(R Z5846 u127 127),Z1879,Z1879⟩,⟨Z2850,(R Z6961 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z450,Z4748,Z450,Z450⟩,⟨(R u7 Z1141 7),Z5398,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2078 104),Z6182,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3305 126),(R Z7156 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z589,Z4881,Z589,Z589⟩,⟨(R u91 Z1423 91),(R Z5648 u117 117),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2344 u125 125),(R Z6622 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3606,Z7300,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4306,Z7617,(R u1 Z40 1)⟩,⟨Z798,(R Z5051 u117 117),Z798,Z798⟩,⟨Z1736,Z5769,Z1736,Z1736⟩,⟨(R Z2638 u179 179),(R Z6861 u116 116),(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨(R u7 Z308 7),Z4643,Z7822,(R u7 Z308 7)⟩,⟨(R u84 Z1008 84),Z5310,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5864 u117 117),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u104 Z2912 104),Z7010,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z477,Z4788,Z477,Z477⟩,⟨Z1182,Z5415,Z1182,Z1182⟩,⟨Z2136,Z6306,Z2136,Z2136⟩,⟨Z3355,(R Z7200 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z641 93),(R Z4899 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1440 84),Z5680,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2404,Z6723,Z2404,Z2404⟩,⟨Z3661,(R Z7401 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,Z4470,(R Z7665 u116 116),Z87⟩,⟨(R u65 Z840 65),Z5235,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R (R Z5785 u117 117) u127 127),Z1762,Z1762⟩,⟨Z2678,(R Z6891 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4674,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1049 u29 29),Z5355,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R Z7051 u116 116),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩⟩,⟨⟨Z493,Z4835,Z493,Z493⟩,⟨(R u84 Z1219 84),(R Z5604 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2230 107),(R Z6410 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3422,Z7230,Z3422,Z3422⟩⟩,⟨⟨Z689,Z4945,Z689,Z689⟩,⟨(R u91 Z1585 91),(R Z5697 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6756,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3825,(R Z7447 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4531,Z7717,(R u84 Z179 84)⟩,⟨(R u84 Z894 84),Z5263,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,Z5829,Z1818,Z1818⟩,⟨(R u126 Z2813 126),Z6911,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4713 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1108,Z5374,Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z6070,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),Z7111,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,(R Z4855 u117 117),Z557,Z557⟩,⟨Z1328,Z5629,Z1328,Z1328⟩,⟨(R u108 Z2283 108),Z6522,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3498,(R Z7256 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),Z5000,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,(R Z5716 u127 127),Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R Z6796 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4042,Z7505,Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,Z7532,(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z5010,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u94 94),Z5732,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2530,(R Z6808 u28 28),Z2530,Z2530⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4547,(R Z7742 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z902 84),Z5270,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u164 164),(R (R Z5834 u117 117) u127 127),(R (R (R Z1844 u40 40) u44 44) u164 164),(R (R (R Z1844 u40 40) u44 44) u164 164)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z395 1),(R Z4730 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1121,Z5379,Z1121,Z1121⟩,⟨(R u104 Z2064 104),Z6102,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3207 126),(R Z7126 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z578,Z4862,Z578,Z578⟩,⟨(R u91 Z1372 91),(R Z5634 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 Z2294 108),(R Z6546 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3506,(R Z7270 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4246,(R Z7591 u28 28),(R u65 Z26 65)⟩,⟨Z774,(R Z5038 u117 117),Z774,Z774⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R Z2610 u116 116),(R Z6841 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z291,Z4621,Z7781,Z291⟩,⟨(R u91 (R u84 Z948 84) 91),Z5295,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1899,(R Z5851 u127 127),Z1899,Z1899⟩,⟨(R Z2874 u117 117),Z6976,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z458,Z4772,Z458,Z458⟩,⟨(R u7 Z1149 7),Z5403,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨Z3319,(R Z7170 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z599,Z4886,Z599,Z599⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5657,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u126 Z2380 126),Z6650,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,(R Z7322 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4431,(R Z7633 u28 28),(R u1 Z45 1)⟩,⟨Z805,Z5195,Z805,Z805⟩,⟨Z1749,Z5774,Z1749,Z1749⟩,⟨(R (R Z2661 u116 116) u123 123),Z6868,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z317 7),Z4654,(R Z7852 u116 116),(R u7 Z317 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5342,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1953 104),(R Z5869 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2926 u116 116),Z7024,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z482,Z4794,Z482,Z482⟩,⟨Z1197,Z5590,Z1197,Z1197⟩,⟨(R u108 Z2164 108),(R Z6342 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3375,Z7208,Z3375,Z3375⟩⟩,⟨⟨Z654,Z4925,Z654,Z654⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5686 u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z6732,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3756,Z7416,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4490,(R Z7676 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),Z5245,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),Z5818,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2690 u20 20),Z6898,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4687,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z5360,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z7072 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4841,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u84 Z1225 84),Z5610,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6446,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3430,(R Z7238 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z701 u94 94),Z4950,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5702 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u104 Z2488 104),(R Z6769 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3895,(R Z7459 u116 116),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4103,(R Z7555 u116 116),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5737 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z262,Z4562,(R Z7748 u28 28),Z262⟩,⟨(R u84 Z906 84),Z5275,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1851 104),Z5838,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2832,(R Z6936 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z418 65),Z4739,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1127 u94 94),Z5391,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2070 104),(R Z6130 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7134 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z582 108),Z4866,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z5638,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6570,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3522,(R Z7276 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4263,Z7599,(R u65 Z33 65)⟩,⟨Z779,Z5042,Z779,Z779⟩,⟨Z1723,Z5762,Z1723,Z1723⟩,⟨Z2619,(R Z6847 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R Z295 u69 69),Z4631,(R Z7801 u116 116),(R Z295 u69 69)⟩,⟨(R u84 Z997 84),(R Z5299 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5856 u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2878,(R Z6995 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z466,Z4778,Z466,Z466⟩,⟨(R u71 Z1165 71),(R Z5407 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z6250,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3324,Z7189,Z3324,Z3324⟩⟩,⟨⟨Z626,Z4891,Z626,Z626⟩,⟨Z1432,Z5664,Z1432,Z1432⟩,⟨(R u126 Z2388 126),Z6713,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3641,Z7347,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4450,(R Z7646 u28 28),(R u65 Z65 65)⟩,⟨Z809,Z5200,Z809,Z809⟩,⟨Z1755,(R Z5778 u127 127),Z1755,Z1755⟩,⟨Z2667,Z6884,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z4662,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,Z5347,Z1023,Z1023⟩,⟨(R u104 Z1961 104),Z5954,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2945 57),Z7039,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,(R Z4798 u127 127),Z486,Z486⟩,⟨(R Z1205 u20 20),(R Z5594 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2177 108),(R Z6362 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3384,(R Z7217 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4932,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1563,Z5690,Z1563,Z1563⟩,⟨(R u107 Z2434 107),Z6741,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3795,Z7428,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4506,(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,Z5250,Z873,Z873⟩,⟨(R Z1791 u43 43),(R Z5822 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6903,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4695 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,Z5365,Z1088,Z1088⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6030,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3071,(R Z7080 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u107 Z532 107),(R Z4845 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1232,Z5614,Z1232,Z1232⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6470,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3446,(R Z7246 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z705,Z4985,Z705,Z705⟩,⟨Z1637,(R Z5706 u127 127),Z1637,Z1637⟩,⟨(R u108 Z2493 108),Z6782,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3967,Z7468,Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4115,Z7572,(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R Z5020 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6822,Z2576,Z2576⟩⟩,⟨⟨Z269,Z4571,(R Z7756 u28 28),Z269⟩,⟨Z910,Z5287,Z910,Z910⟩,⟨(R u108 Z1859 108),(R Z5842 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2839,(R Z6944 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R Z436 u89 89),Z4745,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1135 7),Z5395,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2075 104),(R Z6162 u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 Z3302 126),(R Z7150 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z586,Z4878,Z586,Z586⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5642 u127 127),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2336,Z6602,Z2336,Z2336⟩,⟨Z3547,Z7282,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4291,Z7611,(R u1 Z37 1)⟩,⟨Z788,(R Z5046 u127 127),Z788,Z788⟩,⟨Z1732,Z5766,Z1732,Z1732⟩,⟨(R Z2634 u179 179),Z6856,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u7 Z304 7),Z4639,(R Z7817 u116 116),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),(R Z5306 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z5860,Z1924,Z1924⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7002,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z472,(R Z4783 u127 127),Z472,Z472⟩,⟨(R u71 Z1172 71),(R Z5412 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6270,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3351,Z7194,Z3351,Z3351⟩⟩,⟨⟨Z632,Z4896,Z632,Z632⟩,⟨Z1436,Z5669,Z1436,Z1436⟩,⟨(R u126 Z2394 126),Z6718,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,Z7370,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4463,Z7654,(R u65 Z69 65)⟩,⟨(R u1 Z817 1),(R Z5204 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R Z5782 u127 127),Z1759,Z1759⟩,⟨Z2672,Z6888,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z330 71),Z4667,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,(R Z5351 u127 127),Z1046,Z1046⟩,⟨(R u104 Z1966 104),Z5974,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2951 121),(R Z7043 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z490,Z4832,Z490,Z490⟩,⟨(R u84 Z1213 84),Z5598,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6390,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3390,Z7226,Z3390,Z3390⟩⟩,⟨⟨Z680,Z4940,Z680,Z680⟩,⟨(R u93 Z1581 93),(R Z5694 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2454,Z6749,Z2454,Z2454⟩,⟨Z3822,(R Z7442 u116 116),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4526,(R Z7710 u116 116),(R Z164 u20 20)⟩,⟨(R Z888 u20 20),(R Z5257 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1805 107),Z5826,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z6907 u28 28),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4705 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5369 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z6054,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z7100,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z547,Z4849,Z547,Z547⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5626,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2279 108),Z6502,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3472,(R Z7250 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R Z4990 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1642,(R Z5713 u117 117),Z1642,Z1642⟩,⟨(R u108 Z2499 108),Z6786,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z4030,(R Z7488 u116 116),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4205,Z7587,(R u65 Z21 65)⟩,⟨Z768,Z5033,Z768,Z768⟩,⟨(R u65 Z1701 65),Z5745,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2592,Z6832,Z2592,Z2592⟩⟩,⟨⟨Z287,Z4583,Z7769,Z287⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5291 u127 127),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1885,(R Z5847 u117 117),Z1885,Z1885⟩,⟨Z2857,Z6964,Z2857,Z2857⟩⟩,⟨⟨Z452,Z4749,Z452,Z452⟩,⟨(R u7 Z1143 7),(R Z5399 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2079 104),Z6186,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u126 Z3306 126),Z7157,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4882 u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u91 Z1424 91),(R (R Z5649 u117 117) u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2345 u125 125),Z6626,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3608,Z7301,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4307,Z7620,(R u1 Z41 1)⟩,⟨Z799,(R Z5052 u117 117),Z799,Z799⟩,⟨Z1741,(R Z5770 u117 117),Z1741,Z1741⟩,⟨Z2651,Z6862,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z312 7),(R Z4646 u127 127),(R Z7830 u116 116),(R u7 Z312 7)⟩,⟨(R u84 Z1010 84),(R Z5311 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5865 u117 117) u127 127),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2913,(R Z7014 u116 116),Z2913,Z2913⟩⟩,⟨⟨Z478,Z4789,Z478,Z478⟩,⟨Z1184,(R Z5416 u127 127),Z1184,Z1184⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z6310 u28 28),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7201,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4900 u117 117) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1487 93),Z5682,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2409,Z6724,Z2409,Z2409⟩,⟨Z3663,Z7404,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z4474,Z7667,Z88⟩,⟨(R u65 Z843 65),Z5236,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5786,Z1763,Z1763⟩,⟨Z2680,Z6892,Z2680,Z2680⟩⟩,⟨⟨Z334,Z4675,Z334,Z334⟩,⟨(R u93 Z1051 93),Z5356,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1990 7),(R Z5990 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7052,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u27 27),Z4836,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1220 84),Z5605,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2233 107),Z6418,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3424,Z7231,Z3424,Z3424⟩⟩,⟨⟨Z691,Z4946,Z691,Z691⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5698 u117 117),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),Z6757,(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3850,(R Z7450 u28 28),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4539 u117 117),(R Z7721 u116 116),(R u84 Z181 84)⟩,⟨Z895,(R Z5264 u117 117),Z895,Z895⟩,⟨Z1821,Z5830,Z1821,Z1821⟩,⟨(R u126 Z2815 126),(R Z6915 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4715 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1112,Z5375,Z1112,Z1112⟩,⟨(R u104 Z2057 104),Z6074,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z3201 126),Z7112,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z574,Z4857,Z574,Z574⟩,⟨(R (R Z1336 u89 89) u94 94),Z5630,(R (R Z1336 u89 89) u94 94),(R (R Z1336 u89 89) u94 94)⟩,⟨(R u108 Z2284 108),(R Z6526 u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3500,Z7259,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z5001 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,Z5725,Z1652,Z1652⟩,⟨(R u57 Z2512 57),Z6798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4043,Z7506,Z4043,Z4043⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4091,Z7546,(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R Z5011 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u94 94),Z5733,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2535 121),Z6809,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4550 u127 127),(R Z7745 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z903 84),Z5271,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1845 104),Z5835,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2826,Z6931,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z396 1),(R Z4731 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1123 u94 94),Z5380,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2067 104),Z6114,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7129 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4863,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u91 Z1373 91),Z5635,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2295,(R Z6558 u28 28),Z2295,Z2295⟩,⟨Z3517,Z7271,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4247,(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨Z776,Z5039,Z776,Z776⟩,⟨Z1713,(R Z5751 u127 127),Z1713,Z1713⟩,⟨Z2611,(R Z6842 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z292,Z4622,(R Z7796 u116 116),Z292⟩,⟨(R u84 Z950 84),Z5296,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R Z5852 u127 127),Z1902,Z1902⟩,⟨(R (R Z2875 u117 117) u127 127),Z6985,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z459,Z4773,Z459,Z459⟩,⟨(R u71 Z1158 71),(R Z5404 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6222,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R Z7172 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z620 u29 29),Z4887,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5659 u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u126 Z2382 126),(R Z6666 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3632,Z7326,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4439,Z7636,(R u65 Z62 65)⟩,⟨Z806,Z5196,Z806,Z806⟩,⟨Z1750,(R Z5775 u117 117),Z1750,Z1750⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6872 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z4655,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5344,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1954 104),(R (R Z5870 u117 117) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2939 57),(R Z7025 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z483,(R Z4795 u117 117),Z483,Z483⟩,⟨Z1198,Z5591,Z1198,Z1198⟩,⟨(R u108 Z2166 108),Z6346,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3376,Z7209,Z3376,Z3376⟩⟩,⟨⟨Z657,Z4926,Z657,Z657⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5687,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u107 Z2428 107),Z6735,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3757,Z7417,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4494,(R Z7689 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z859 u89 89),(R Z5246 u127 127),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1788,(R Z5819 u117 117),Z1788,Z1788⟩,⟨(R Z2691 u20 20),(R Z6899 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4689 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,Z5361,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6018,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7074,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4842,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u84 Z1226 84),Z5611,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6450,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3441,Z7240,Z3441,Z3441⟩⟩,⟨⟨(R Z702 u94 94),(R Z4951 u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5703 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u104 Z2489 104),Z6773,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3931,Z7461,Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4107 u117 117),Z7567,(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z5017 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5738,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6816 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z265,Z4566,(R Z7751 u28 28),Z265⟩,⟨Z907,(R Z5276 u127 127),Z907,Z907⟩,⟨(R u108 Z1853 108),(R Z5839 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2833,Z6939,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z422 65),Z4740,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1128 u94 94),Z5392,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2071 104),Z6138,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z7135 u28 28) u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z583,(R Z4867 u127 127),Z583,Z583⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z5639 u117 117),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6574,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3524,Z7277,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4271,Z7605,(R (R u65 Z34 65) u69 69)⟩,⟨Z780,(R Z5043 u117 117),Z780,Z780⟩,⟨Z1724,Z5763,Z1724,Z1724⟩,⟨Z2620,Z6848,Z2620,Z2620⟩⟩,⟨⟨(R Z296 u69 69),(R Z4634 u117 117),Z7802,(R Z296 u69 69)⟩,⟨(R u84 Z998 84),Z5301,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5857 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2885,(R Z6998 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z467,(R Z4780 u117 117),Z467,Z467⟩,⟨(R u71 Z1167 71),Z5409,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z6254 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,Z7190,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z628 93),Z4892,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1433,Z5665,Z1433,Z1433⟩,⟨(R u126 Z2390 126),Z6714,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3642,(R Z7354 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4455 u117 117),(R (R Z7650 u28 28) u116 116),(R u65 Z66 65)⟩,⟨Z810,Z5201,Z810,Z810⟩,⟨Z1756,(R Z5779 u117 117),Z1756,Z1756⟩,⟨Z2668,Z6885,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z4663,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1024,(R Z5348 u117 117),Z1024,Z1024⟩,⟨(R u104 Z1962 104),Z5958,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2946 57),Z7040,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z487,Z4826,Z487,Z487⟩,⟨(R Z1207 u20 20),Z5595,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2187,Z6370,Z2187,Z2187⟩,⟨Z3385,Z7220,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4933 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1574 u27 27) u29 29),Z5691,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u107 Z2438 107),Z6742,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3799,(R Z7432 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R Z4510 u127 127),(R Z7696 u28 28),Z141⟩,⟨Z882,Z5251,Z882,Z882⟩,⟨Z1794,Z5823,Z1794,Z1794⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6904,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z363 71),Z4699,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5366,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6034,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7088,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4846,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u57 Z1244 57),Z5615,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6486 u116 116),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3469,Z7247,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4986,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5707 u127 127),Z1638,Z1638⟩,⟨(R u104 Z2495 104),(R Z6783 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3974,(R Z7472 u116 116),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4119 u127 127),(R Z7578 u28 28),(R u1 Z17 1)⟩,⟨Z758,Z5029,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5742 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6823,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z270,(R Z4575 u117 117),(R (R Z7757 u28 28) u116 116),Z270⟩,⟨Z915,(R Z5288 u117 117),Z915,Z915⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5844,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2840,(R Z6949 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z440,Z4746,Z440,Z440⟩,⟨(R u7 Z1137 7),(R Z5396 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2076 104),Z6174,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3303 126),Z7152,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4879 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u91 Z1421 91),Z5645,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2339,Z6606,Z2339,Z2339⟩,⟨Z3548,(R Z7290 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4298 u117 117),Z7612,(R u1 Z38 1)⟩,⟨Z795,Z5049,Z795,Z795⟩,⟨Z1734,(R Z5767 u127 127),Z1734,Z1734⟩,⟨(R Z2635 u179 179),Z6857,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 Z305 7),Z4641,Z7820,(R u7 Z305 7)⟩,⟨(R u84 Z1004 84),(R Z5308 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,(R Z5861 u127 127),Z1931,Z1931⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7003,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z473,Z4786,Z473,Z473⟩,⟨(R u71 Z1174 71),(R Z5413 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z6286 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩,⟨⟨(R u93 Z635 93),(R Z4897 u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1437 84),Z5670,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,⟨Z3649,Z7377,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4466 u127 127),Z7660,(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z5206,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R Z5783 u117 117),Z1760,Z1760⟩,⟨Z2674,Z6889,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z331 71),(R Z4670 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1047 u29 29),Z5352,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z7046,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z491,Z4833,Z491,Z491⟩,⟨(R u84 Z1215 84),Z5600,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6394 u116 116),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3413,Z7227,Z3413,Z3413⟩⟩,⟨⟨Z683,Z4941,Z683,Z683⟩,⟨(R u93 Z1582 93),Z5695,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),Z6751,(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3823,(R Z7445 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4527,Z7712,(R Z165 u20 20)⟩,⟨(R u84 Z891 84),Z5261,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 Z1808 107),(R Z5827 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2809 126),Z6909,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4707 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1103,Z5371,Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z6058,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u108 Z3116 108),Z7101,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z548,Z4851,Z548,Z548⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5627,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 Z2280 108),Z6506,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3489,(R Z7251 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z4992,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z5714,Z1649,Z1649⟩,⟨(R u104 Z2500 104),Z6787,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z4031,(R Z7491 u28 28),Z4031,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4226,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨Z770,Z5034,Z770,Z770⟩,⟨(R u65 Z1703 65),(R Z5746 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6833,Z2596,Z2596⟩⟩,⟨⟨Z288,(R Z4585 u127 127),(R Z7774 u116 116),Z288⟩,⟨(R (R Z942 u20 20) u27 27),Z5292,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1893,(R Z5848 u117 117),Z1893,Z1893⟩,⟨Z2858,Z6965,Z2858,Z2858⟩⟩,⟨⟨Z453,(R Z4750 u127 127),Z453,Z453⟩,⟨(R u7 Z1145 7),Z5400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2080 104),(R Z6194 u28 28),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z3315 u127 127),Z7160,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u108 Z591 108),Z4883,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5650,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R Z2346 u125 125),Z6630,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3610,(R Z7305 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4311 u127 127),(R Z7621 u116 116),(R u1 Z42 1)⟩,⟨Z800,(R (R Z5053 u117 117) u127 127),Z800,Z800⟩,⟨Z1743,Z5771,Z1743,Z1743⟩,⟨Z2655,Z6863,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),(R Z4647 u127 127),Z7831,(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),(R Z5312 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5866,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u104 Z2914 104),Z7016,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z479,Z4791,Z479,Z479⟩,⟨Z1186,(R Z5417 u127 127),Z1186,Z1186⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6318,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3359,Z7203,Z3359,Z3359⟩⟩,⟨⟨(R Z647 u69 69),Z4901,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5683 u117 117),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2411,Z6725,Z2411,Z2411⟩,⟨Z3666,Z7405,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4482,(R Z7671 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z5237,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,(R Z5787 u127 127),Z1764,Z1764⟩,⟨Z2683,Z6893,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z335 7),(R Z4679 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1054 93),Z5357,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),Z5994,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4837 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1221 84),Z5606,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6422,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3425,Z7232,Z3425,Z3425⟩⟩,⟨⟨Z693,Z4947,Z693,Z693⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5699,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u104 Z2482 104),Z6758,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3854,(R (R Z7451 u28 28) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4543,(R Z7732 u116 116),(R u84 Z187 84)⟩,⟨Z897,Z5266,Z897,Z897⟩,⟨Z1822,(R Z5831 u127 127),Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6916,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,(R (R Z4719 u117 117) u127 127),Z387,Z387⟩,⟨Z1114,Z5376,Z1114,Z1114⟩,⟨(R u104 Z2058 104),Z6078,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3202 126),(R Z7116 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z575,(R Z4858 u127 127),Z575,Z575⟩,⟨(R (R Z1337 u89 89) u94 94),(R Z5631 u127 127),(R (R Z1337 u89 89) u94 94),(R (R Z1337 u89 89) u94 94)⟩,⟨(R u108 Z2286 108),(R Z6534 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3501,Z7265,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),Z5006,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1653 u94 94),Z5729,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2518 57),Z6799,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4046 u127 127),Z7516,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38266 ok38266)
