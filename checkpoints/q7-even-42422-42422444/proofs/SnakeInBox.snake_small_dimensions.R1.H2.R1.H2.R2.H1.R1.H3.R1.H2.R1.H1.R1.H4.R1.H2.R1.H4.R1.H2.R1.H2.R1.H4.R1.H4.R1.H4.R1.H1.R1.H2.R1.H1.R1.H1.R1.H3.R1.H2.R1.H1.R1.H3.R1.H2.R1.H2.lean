import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s24132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150449846254446313516) (lf 57349) (lf 57349)) (node (lf 90068884532267570048622602) (lf 1130488178797658132) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307415701) (lf 936856480001851424) (lf 119311307415701) (lf 119311307415701)) (lf 2056427)) (node (node (lf 112161729912964) (lf 8265105214304626065460) (lf 112161729912964) (lf 112161729912964)) (node (lf 135802505322647) (lf 1130531062570352702) (lf 135802505322647) (lf 135802505322647)) (lf 12765696389844703002650) (lf 3375437)) (node (node (lf 118209782145171) (lf 123157785346106) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 7969732104954111623176) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 1053944574500093959)) (node (node (lf 2214846491) (lf 9150593984532266614870) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 6272640659568023879692) (lf 44535388921869) (lf 44535388921869)) (lf 16175194347) (lf 9150638986443679940632))) (node (node (node (lf 1597603) (lf 11543461932) (lf 1597603) (lf 1597603)) (node (lf 15906218155) (lf 1130534358420930582) (lf 15906218155) (lf 15906218155)) (node (lf 122610110881943) (lf 8560289139485441769508) (lf 122610110881943) (lf 122610110881943)) (lf 3514795)) (node (node (lf 1812111379) (lf 131953475846196) (lf 1812111379) (lf 1812111379)) (node (lf 8120623129) (lf 1130525566756962392) (lf 8120623129) (lf 8120623129)) (lf 15034212566) (lf 3391835)) (node (node (lf 1677893641) (lf 9150548936441364922432) (lf 1677893641) (lf 1677893641)) (node (lf 14295801989) (lf 7231979435594699227144) (lf 14295801989) (lf 14295801989)) (lf 7584161895) (lf 7822194189957278826520)) (node (node (lf 87046201075363972919820304) (lf 16643981402) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8707800064226900869260) (lf 747678904554356756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175145169) (lf 9150395794262824747036))) (node (node (node (lf 11074183301) (lf 8486322028001467220020) (lf 11074183301) (lf 11074183301)) (node (lf 1966272) (lf 138001997414432) (lf 1966272) (lf 1966272)) (node (lf 66526963769431) (lf 8560289140584953397286) (lf 66526963769431) (lf 66526963769431)) (lf 3326235)) (node (node (lf 46732801187861) (lf 112162400469046) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 5682263782215928414216) (lf 105015911211163) (lf 105015911211163)) (lf 123709823844560) (lf 3391851)) (node (node (lf 50029725442067) (lf 1053954470105006156) (lf 50029725442067) (lf 50029725442067)) (node (lf 5436399625) (lf 8191291192222633558024) (lf 5436399625) (lf 5436399625)) (lf 109412288176133265261609034) (lf 7527109335172172431384)) (node (node (lf 8338730055520019054755) (lf 1130480481410842632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510223437) (lf 747680004065984534) (lf 6510223437) (lf 6510223437)) (lf 2056371) (lf 9150539909450900865052))) (node (node (node (lf 10201669764) (lf 105565196386356) (lf 10201669764) (lf 10201669764)) (node (lf 93091568025196665124454420) (lf 1130517866820010022) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441764505) (lf 8191327254005001420868) (lf 119311441764505) (lf 119311441764505)) (lf 3424565)) (node (node (lf 117110136283269) (lf 131953610063926) (lf 117110136283269) (lf 117110136283269)) (node (lf 96111964126363120197550110) (lf 6125012661583527231496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906709669) (lf 3408249)) (node (node (lf 15944730714125) (lf 117661971955796) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101532535098593296392) (lf 7674512144379207122956) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 7315497005) (lf 112160387203096)) (node (node (lf 15436529831) (lf 1130534357481406472) (lf 15436529831) (lf 15436529831)) (node (lf 14295916739) (lf 738675003700281370) (lf 14295916739) (lf 14295916739)) (lf 16712130775) (lf 810742496966901804)))) (node (node (node (node (lf 155659) (lf 8265060173910305767468) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 1130514567077117972) (lf 129205167038635) (lf 129205167038635)) (node (lf 972894631594852500) (lf 936857579513495584) (lf 972894631594852500) (lf 972894631594852500)) (lf 1711434936395595836)) (node (node (lf 385041) (lf 1080962874132348980) (lf 385041) (lf 385041)) (node (lf 1107989974220161174) (lf 1130517868967493702) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101304989) (lf 3375445)) (node (node (lf 117659959230615) (lf 128655343566906) (lf 117659959230615) (lf 117659959230615)) (node (lf 15235375299) (lf 7231871349203642138632) (lf 15235375299) (lf 15235375299)) (lf 127008828350631) (lf 15033171979)) (node (node (lf 2080595991) (lf 128657222615126) (lf 2080595991) (lf 2080595991)) (node (lf 12249124497688531386380) (lf 7453250294686092181516) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (node (lf 15906218125) (lf 1130496975293464602) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 7305793449980110340134) (lf 118211661586583) (lf 118211661586583)) (lf 3211535)) (node (node (lf 12013707411) (lf 837769592289312822) (lf 12013707411) (lf 12013707411)) (node (lf 434201) (lf 1130534363923857512) (lf 434201) (lf 434201)) (lf 53332689952801) (lf 3277151)) (node (node (lf 5972893705) (lf 9150593972437638709312) (lf 5972893705) (lf 5972893705)) (node (lf 12027736550504384708614) (lf 7305793433487435923464) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8121098345) (lf 7527082313574408159256)) (node (node (lf 2617548835) (lf 128657893703776) (lf 2617548835) (lf 2617548835)) (node (lf 1712331) (lf 972858889278324756) (lf 1712331) (lf 1712331)) (lf 974947) (lf 837755298638151708))) (node (node (node (lf 73735) (lf 8633913994989921583156) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 138004682096672) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 7674737340853250474026) (lf 66526426882073) (lf 66526426882073)) (lf 3211553)) (node (node (lf 99516339626131) (lf 963870381855916086) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126002723126591642) (lf 7674512142180183867400) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1925347) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 9150593979034708475980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5973352517) (lf 8560289124092278980616) (lf 5973352517) (lf 5973352517)) (lf 131407411765419) (lf 8855274908481676066840)) (node (node (lf 12148056227) (lf 137997836353544) (lf 12148056227) (lf 12148056227)) (node (lf 7584096337) (lf 7674593214670058078230) (lf 7584096337) (lf 7584096337)) (lf 1126035161941164210) (lf 1035913683048022044))) (node (node (node (lf 614411) (lf 8633995059783214399540) (lf 614411) (lf 614411)) (node (lf 99517749035156) (lf 1130511270018580522) (lf 99517749035156) (lf 99517749035156)) (node (lf 136904298930389) (lf 8191327255104513048646) (lf 136904298930389) (lf 136904298930389)) (lf 3309887)) (node (node (lf 7822230218758660702340) (lf 105565599039546) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12886466746) (lf 747672307484590088) (lf 12886466746) (lf 12886466746)) (lf 127558517031076) (lf 3506553)) (node (node (lf 33537319477261) (lf 123159530176596) (lf 33537319477261) (lf 33537319477261)) (node (lf 58829979607107) (lf 8781316788803793485836) (lf 58829979607107) (lf 58829979607107)) (lf 15906726061) (lf 8634031073187070640152)) (node (node (lf 7046750245) (lf 76974068596748) (lf 7046750245) (lf 7046750245)) (node (lf 963886882651390098) (lf 972862187813208090) (lf 963886882651390098) (lf 963886882651390098)) (lf 16577650871) (lf 98967589650476)))) (node (node (node (node (lf 548883) (lf 9150503889449974857772) (lf 548883) (lf 548883)) (node (lf 128655344107691) (lf 137998775877654) (lf 128655344107691) (lf 128655344107691)) (node (lf 52232641470535) (lf 7674593222366639472676) (lf 52232641470535) (lf 52232641470535)) (lf 16779149532)) (node (node (lf 1140957193) (lf 9150593965840568942644) (lf 1140957193) (lf 1140957193)) (node (lf 4362526773) (lf 1130525565817438282) (lf 4362526773) (lf 4362526773)) (lf 1008927826794610844) (lf 3490133)) (node (node (lf 13745439023113) (lf 9150503900445091135552) (lf 13745439023113) (lf 13745439023113)) (node (lf 5704884293) (lf 7969741112153366380552) (lf 5704884293) (lf 5704884293)) (lf 9076870068535266394278) (lf 7084252369413516525592)) (node (node (lf 6375596055) (lf 1117015860944044122) (lf 6375596055) (lf 6375596055)) (node (lf 121509793849541) (lf 675621310113693716) (lf 121509793849541) (lf 121509793849541)) (lf 1657386792662171728) (lf 8633850931400998748188))) (node (node (node (lf 4630618117) (lf 131952938975276) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 1130517866014703642) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 7674737338654227218470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326223)) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (node (lf 991297) (lf 630578716770140168) (lf 991297) (lf 991297)) (lf 1585320401457250336) (lf 3440993)) (node (node (lf 119307280490633) (lf 136352327729216) (lf 119307280490633) (lf 119307280490633)) (node (lf 15503909063) (lf 8560172030501967134728) (lf 15503909063) (lf 15503909063)) (lf 16712016103) (lf 8633886957998994522136)) (node (node (lf 11476967587) (lf 128658296356966) (lf 11476967587) (lf 11476967587)) (node (lf 1663175) (lf 8191237155624174780436) (lf 1663175) (lf 1663175)) (lf 679987) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 7527136372163099492404) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 1130514568150859812) (lf 12550856883) (lf 12550856883)) (node (lf 8120901717) (lf 7674737351848366751806) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 99516339658901) (lf 1053942375477100598) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575925) (lf 675614713043927048) (lf 4362575925) (lf 4362575925)) (lf 15504007363) (lf 3457393)) (node (node (lf 10470252690) (lf 9150639015030982262860) (lf 10470252690) (lf 10470252690)) (node (lf 5973254153) (lf 666609712812425228) (lf 5973254153) (lf 5973254153)) (lf 9224444023324234301610) (lf 9150449835259330035736)) (node (node (lf 12148056197) (lf 1130507969201946632) (lf 12148056197) (lf 12148056197)) (node (lf 16175079633) (lf 7305793441184017317910) (lf 16175079633) (lf 16175079633)) (lf 2023543) (lf 123155772080156))) (node (node (node (lf 81000833945388945089052676) (lf 7896161325630509187124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228309015) (lf 1130522265135022122) (lf 4228309015) (lf 4228309015)) (node (lf 1117015867454570708) (lf 7969930299621600002122) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260743)) (node (node (lf 47832447000599) (lf 9150539925943575281722) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592289) (lf 936823494652723208) (lf 4362592289) (lf 4362592289)) (lf 61029942616135) (lf 3391869)) (node (node (lf 121506572230805) (lf 9150639019429028773972) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519691862294538) (lf 7231817308207136849932) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1941709) (lf 9150548914451132366872)) (node (node (lf 860197) (lf 1130496974353940492) (lf 860197) (lf 860197)) (node (lf 12544308434414017740820) (lf 7674593216869081333786) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712122600) (lf 8633895976193365557292)))) (node (node (node (node (lf 1335429) (lf 116559775957036) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 1130512368188047382) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 103367511432038939215151126) (lf 7969759141945038684196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 5435957257) (lf 8855491096656953032756) (lf 5435957257) (lf 5435957257)) (node (lf 532535) (lf 1130525566220091472) (lf 532535) (lf 532535)) (lf 12913153249393756520478) (lf 3424599)) (node (node (lf 1677910025) (lf 9150539929242110165056) (lf 1677910025) (lf 1677910025)) (node (lf 14295802051) (lf 7674611221371986198536) (lf 14295802051) (lf 14295802051)) (lf 9076870067985174806694) (lf 9150287705672744402968)) (node (node (lf 53330676293661) (lf 1117021358502264922) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724033677) (lf 7231817312605183361044) (lf 114912724033677) (lf 114912724033677)) (lf 16175194321) (lf 6862999529118679597084))) (node (node (node (lf 13221568645) (lf 7822239241346715402292) (lf 13221568645) (lf 13221568645)) (node (lf 16174817453) (lf 1130534358689366042) (lf 16174817453) (lf 16174817453)) (node (lf 5973401685) (lf 7969930279830390702118) (lf 5973401685) (lf 5973401685)) (lf 3326231)) (node (node (lf 1220629) (lf 7896125297933001785398) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 7453115184498247565320) (lf 34638710399003) (lf 34638710399003)) (lf 123709890961617) (lf 3359079)) (node (node (lf 972861642219094152) (lf 116561923440716) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7047012421) (lf 7674755336560062316552) (lf 7047012421) (lf 7047012421)) (lf 1925227) (lf 7084369463003828371480)) (node (node (lf 12013854883) (lf 131957099724906) (lf 12013854883) (lf 12013854883)) (node (lf 1958087) (lf 8191291198819703324692) (lf 1958087) (lf 1958087)) (lf 2023635) (lf 8486421093999130017820))) (node (node (node (lf 10201669764) (lf 8486367063997741006900) (lf 10201669764) (lf 10201669764)) (node (lf 12550824083) (lf 1130496976098770982) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769369) (lf 7969903274725300846660) (lf 66526963769369) (lf 66526963769369)) (lf 3244331)) (node (node (lf 117110136316053) (lf 123157516910646) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 7674521149379438624776) (lf 4094074909) (lf 4094074909)) (lf 15638225093) (lf 3473779)) (node (node (lf 1286173) (lf 136353133035596) (lf 1286173) (lf 1286173)) (node (lf 7047094281) (lf 7010429357724455305228) (lf 7047094281) (lf 7047094281)) (lf 7315742797) (lf 8265060162915189489688)) (node (node (lf 127005875298467) (lf 1130517864806744072) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 7969885235038023893014) (lf 5839167571) (lf 5839167571)) (lf 7986798679) (lf 131951865233436))) (node (node (node (lf 112711552835717) (lf 8855392017465150701620) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642841239) (lf 1130512370872401982) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570648) (lf 8560289163674697580624) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3457353)) (node (node (lf 84023517546408279781031942) (lf 1053944574500356154) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 6125057697579801018376) (lf 5033746499) (lf 5033746499)) (lf 108203214782563847118798886) (lf 3506557)) (node (node (lf 120956816408724) (lf 136353669906516) (lf 120956816408724) (lf 120956816408724)) (node (lf 15772246211) (lf 747674506507845644) (lf 15772246211) (lf 15772246211)) (lf 62129856929895) (lf 8855446045267516456984)) (node (node (lf 58827831877675) (lf 1130525561656688652) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330785989) (lf 747687700647411744) (lf 121510330785989) (lf 121510330785989)) (lf 2056315) (lf 9150422824656682041388))))) (node (node (node (node (node (lf 155653) (lf 105564659515436) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 137998641659924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510330671253) (lf 972885277557686304) (lf 121510330671253) (lf 121510330671253)) (lf 2056379)) (node (node (lf 112161730035853) (lf 9150548929844295155764) (lf 112161730035853) (lf 112161730035853)) (node (lf 135801968320663) (lf 1130534361105285182) (lf 135801968320663) (lf 135801968320663)) (lf 12765696388194831515674) (lf 3440973)) (node (node (lf 100065759912082) (lf 8634112156672061128762) (lf 100065759912082) (lf 100065759912082)) (node (lf 14161600707) (lf 8191093033839028895752) (lf 14161600707) (lf 14161600707)) (lf 131407277777063) (lf 14362001419)) (node (node (lf 2214846487) (lf 123159664394326) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 7231871351402665394188) (lf 42336231399437) (lf 42336231399437)) (lf 16175194343) (lf 128653061865496))) (node (node (node (lf 106663500726404) (lf 8634085127377715462188) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 137999044313114) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415303) (lf 7969759143044550311974) (lf 135804250415303) (lf 135804250415303)) (lf 3178765)) (node (node (lf 1812127763) (lf 136351522422836) (lf 1812127763) (lf 1812127763)) (node (lf 532533) (lf 1130534362850115672) (lf 532533) (lf 532533)) (lf 1843297) (lf 3440987)) (node (node (lf 5972893717) (lf 117660629778496) (lf 5972893717) (lf 5972893717)) (node (lf 954875284410613892) (lf 7305766411889671651336) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121032807) (lf 7895981166252251250712)) (node (node (lf 87046201075363972919787536) (lf 9150621011627589025888) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8707854109071898132620) (lf 882786895388737556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1085498367919587536) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 138002265882656) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 8781695105466144456742) (lf 53332287348761) (lf 53332287348761)) (lf 3391773)) (node (node (lf 86321931657363) (lf 7896161326730020814902) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126004372998078634) (lf 666607513789169672) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1859683) (lf 3441003)) (node (node (lf 50031738724379) (lf 1117004865827717196) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047159879) (lf 8560226073697495678984) (lf 7047159879) (lf 7047159879)) (lf 109412288176133265261412394) (lf 7822257240352062128152)) (node (node (lf 1351717) (lf 1130484879457419272) (lf 1351717) (lf 1351717)) (node (lf 7583965261) (lf 972859988789952534) (lf 7583965261) (lf 7583965261)) (lf 1859795) (lf 116558702215196))) (node (node (node (lf 106507) (lf 7896125296833490157620) (lf 106507) (lf 106507)) (node (lf 99517816152213) (lf 1130525563401519142) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 8560262135479863541828) (lf 136904298930391) (lf 136904298930391)) (lf 3522869)) (node (node (lf 6641530511650192507012) (lf 136351656640566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11732417495893935505438) (lf 7674539163777948139528) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15637979301) (lf 3424633)) (node (node (lf 33537051025429) (lf 1117009263874228308) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663051) (lf 7969660049559096819724) (lf 1663051) (lf 1663051)) (lf 16175177963) (lf 7896161310237346398232)) (node (node (lf 126456052375714) (lf 1130484879725854732) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916691) (lf 747682203089240090) (lf 14295916691) (lf 14295916691)) (lf 16712130743) (lf 8633886968994110799916)))) (node (node (node (node (lf 286731) (lf 8486421102795223040044) (lf 286731) (lf 286731)) (node (lf 129205167022243) (lf 1130517865612050452) (lf 129205167022243) (lf 129205167022243)) (node (lf 990909030104334484) (lf 972891874627551264) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056429)) (node (node (lf 385035) (lf 1116991671688183860) (lf 385035) (lf 385035)) (node (lf 1107986125593821334) (lf 1130525565549002822) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832804045) (lf 3391829)) (node (node (lf 117659959222418) (lf 131953878499386) (lf 117659959222418) (lf 117659959222418)) (node (lf 8338874188302428700867) (lf 7305658325498614562824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351) (lf 15435874315)) (node (node (lf 4228112411) (lf 131955757547606) (lf 4228112411) (lf 4228112411)) (node (lf 12249124496039062568972) (lf 7969876222341210996748) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 62129856913489) (lf 6641602571436743295004))) (node (node (node (lf 2483101701) (lf 8855491092258906521644) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 1130507970409906202) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571270) (lf 7453367402570055188518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244303)) (node (node (lf 14161191059) (lf 8264979114614571089974) (lf 14161191059) (lf 14161191059)) (node (lf 991285) (lf 5460866824533992112136) (lf 991285) (lf 991285)) (lf 53332287299617) (lf 3318163)) (node (node (lf 84122774184073) (lf 123158187999296) (lf 84122774184073) (lf 84122774184073)) (node (lf 14430036163) (lf 7453367386077380771848) (lf 14430036163) (lf 14430036163)) (lf 925801) (lf 7822230218754297856024)) (node (node (lf 2885984291) (lf 9150666047623862812768) (lf 2885984291) (lf 2885984291)) (node (lf 1712327) (lf 999880487445200916) (lf 1712327) (lf 1712327)) (lf 974931) (lf 8264979100320919928860))) (node (node (node (lf 188423) (lf 8855274923874838855732) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 1130494776941264932) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 8191327239711350259754) (lf 6510288981) (lf 6510288981)) (lf 3244321)) (node (node (lf 117108525670547) (lf 8265105215404137693238) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124085) (lf 7969660047360073564168) (lf 4094124085) (lf 4094124085)) (lf 1859779) (lf 3309935)) (node (node (lf 85232590957989897410068490) (lf 123158993305676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7047094341) (lf 8781695088973470040072) (lf 7047094341) (lf 7047094341)) (lf 129207851638955) (lf 102264782405656)) (node (node (lf 99517413499013) (lf 1130493675550572552) (lf 99517413499013) (lf 99517413499013)) (node (lf 12396716473473078755344) (lf 7969741119849947774998) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 991349) (lf 1053928081825939484))) (node (node (node (lf 1155085) (lf 8855355988668131672116) (lf 1155085) (lf 1155085)) (node (lf 12148048020) (lf 1130512369530224682) (lf 12148048020) (lf 12148048020)) (node (lf 123709622493337) (lf 8560262136579375169606) (lf 123709622493337) (lf 123709622493337)) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 8633995063081749282874) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12886466742) (lf 882780298318970888) (lf 12886466742) (lf 12886466742)) (lf 129757540286628) (lf 3187075)) (node (node (lf 10478020867438799962132) (lf 9150621005030519259220) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12175256454401242972170) (lf 6051225687487578062860) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 1974509) (lf 9150539907251877609496)) (node (node (lf 319497) (lf 137998104789004) (lf 319497) (lf 319497)) (node (lf 48933972254741) (lf 8191093043734633545754) (lf 48933972254741) (lf 48933972254741)) (lf 1117028512710705334) (lf 7527091331768779194412)))) (node (node (node (node (lf 548899) (lf 112161729380396) (lf 548899) (lf 548899)) (node (lf 1053944578930204834) (lf 1130494776001740822) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 65427317907527) (lf 7969741127546529169444) (lf 65427317907527) (lf 65427317907527)) (lf 3187075)) (node (node (lf 2214731789) (lf 123157382692916) (lf 2214731789) (lf 2214731789)) (node (lf 450613) (lf 1130531063375659082) (lf 450613) (lf 450613)) (lf 1826911) (lf 3539285)) (node (node (lf 1677910037) (lf 112163071557696) (lf 1677910037) (lf 1677910037)) (node (lf 5167947781) (lf 8191102041038283653128) (lf 5167947781) (lf 5167947781)) (lf 8781695141208057757862) (lf 7526974227183351070744)) (node (node (lf 6375858207) (lf 15033172058) (lf 6375858207) (lf 6375858207)) (node (lf 112713566560397) (lf 7674521155976508391444) (lf 112713566560397) (lf 112713566560397)) (lf 1657386792527921232) (lf 8855211860285916020764))) (node (node (node (lf 9463472261) (lf 136350985551916) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1130522264061280282) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 7969885243834116915238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162391)) (node (node (lf 12013756563) (lf 8855301946572114755638) (lf 12013756563) (lf 12013756563)) (node (lf 8120705049) (lf 6124949611188743929864) (lf 8120705049) (lf 8120705049)) (lf 12986944728738332016672) (lf 3473761)) (node (node (lf 84122707067016) (lf 8634031101774372962380) (lf 84122707067016) (lf 84122707067016)) (node (lf 126458200121538) (lf 7674737322161552801800) (lf 126458200121538) (lf 126458200121538)) (lf 136905372803303) (lf 8855247886883911794712)) (node (node (lf 12013838499) (lf 131956831289446) (lf 12013838499) (lf 12013838499)) (node (lf 1827019) (lf 7969885233938512265236) (lf 1827019) (lf 1827019)) (lf 111830139851395718072385586) (lf 9150449837458353291292))) (node (node (node (lf 139273) (lf 7822284277342989189172) (lf 139273) (lf 139273)) (node (lf 12282388643) (lf 1130517866685792292) (lf 12282388643) (lf 12282388643)) (node (lf 5973385241) (lf 7674737355146901635140) (lf 5973385241) (lf 5973385241)) (lf 3309863)) (node (node (lf 117108525703317) (lf 1080963973643976758) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362575917) (lf 6124994647185017716744) (lf 4362575917) (lf 4362575917)) (lf 15504007331) (lf 3482023)) (node (node (lf 12483526811) (lf 128656551526476) (lf 12483526811) (lf 12483526811)) (node (lf 7046995977) (lf 6051198665889813790732) (lf 7046995977) (lf 7046995977)) (lf 9224435015574619766954) (lf 105563317338136)) (node (node (lf 810742502000967812) (lf 1130511267736879112) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 132506252353741) (lf 7674728322658879438870) (lf 132506252353741) (lf 132506252353741)) (lf 8121147495) (lf 126454307012636))) (node (node (node (lf 81000834017446539126980612) (lf 954862083089530932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691307031) (lf 1130525563669954602) (lf 3691307031) (lf 3691307031)) (node (lf 1008925627905638552) (lf 8191291228506517274698) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3342663)) (node (node (lf 84022336846697872777953286) (lf 116560715481146) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581246) (lf 972852292208558088) (lf 1581246) (lf 1581246)) (lf 57731273252903) (lf 3416479)) (node (node (lf 121506572230797) (lf 128657088397396) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758980291) (lf 7305604284502109274124) (lf 13758980291) (lf 13758980291)) (lf 1941677) (lf 117657945423896)) (node (node (lf 860169) (lf 1130507969470382092) (lf 860169) (lf 860169)) (node (lf 12544308436063486509076) (lf 7969741122048971030554) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16712122584) (lf 100067101294636)))) (node (node (node (node (lf 1597573) (lf 9150548925446248644652) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856010252) (lf 1130514567211335702) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 103367511405016791359471638) (lf 7969885242734605287460) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3318163)) (node (node (lf 5436088337) (lf 9150639001836842729524) (lf 5436088337) (lf 5436088337)) (node (lf 8120705079) (lf 1130531063778312272) (lf 8120705079) (lf 8120705079)) (lf 1576312652513886238) (lf 3473751)) (node (node (lf 5972893719) (lf 116561118134336) (lf 5972893719) (lf 5972893719)) (node (lf 14295867589) (lf 7969759126551875895304) (lf 14295867589) (lf 14295867589)) (lf 1908841) (lf 85772107743256)) (node (node (lf 53330676293657) (lf 15704342618) (lf 53330676293657) (lf 53330676293657)) (node (lf 121509793800333) (lf 7305604288900155785236) (lf 121509793800333) (lf 121509793800333)) (lf 132507057856721) (lf 7822230220953321111580))) (node (node (node (lf 10000375941) (lf 7896026217641687826484) (lf 10000375941) (lf 10000375941)) (node (lf 1573036) (lf 137999849668640) (lf 1573036) (lf 1573036)) (node (lf 66526426882133) (lf 8560226090190170095654) (lf 66526426882133) (lf 66526426882133)) (lf 3195163)) (node (node (lf 29139004497941) (lf 8265060179407863906358) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115739) (lf 7674476113383164837896) (lf 34638576115739) (lf 34638576115739)) (lf 123709958095064) (lf 3424615)) (node (node (lf 118757524684936) (lf 963882476483821644) (lf 118757524684936) (lf 118757524684936)) (node (lf 4765294601) (lf 7969903241739952013320) (lf 4765294601) (lf 4765294601)) (lf 61030211084363) (lf 7527091320773662916632)) (node (node (lf 15235080355) (lf 136355146301546) (lf 15235080355) (lf 15235080355)) (node (lf 1958111) (lf 8191327227616722354196) (lf 1958111) (lf 1958111)) (lf 2023603) (lf 8633995046589074866204))) (node (node (node (lf 1122436) (lf 8633941016587685855284) (lf 1122436) (lf 1122436)) (node (lf 1482805) (lf 1130507971215212582) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 7969930296323065118788) (lf 8120901657) (lf 8120901657)) (lf 3375405)) (node (node (lf 99516339626117) (lf 8634112154473037873206) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 7969669054559328321544) (lf 4094009373) (lf 4094009373)) (lf 15638225061) (lf 3506547)) (node (node (lf 18143888236565) (lf 8265105231896812109908) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047159817) (lf 7231790286609372577804) (lf 7047159817) (lf 7047159817)) (lf 7315742765) (lf 8633995044390051610648)) (node (node (lf 12215181474) (lf 1130522262853320712) (lf 12215181474) (lf 12215181474)) (node (lf 6107603027) (lf 7969930271034297679894) (lf 6107603027) (lf 6107603027)) (lf 7986798647) (lf 136349911810076))) (node (node (node (lf 112711552966797) (lf 9150539922645040398388) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617327796375) (lf 1130514569895690302) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554264) (lf 8781650092559614853200) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3162443)) (node (node (lf 100615582834835) (lf 1116994970223067194) (lf 100615582834835) (lf 100615582834835)) (node (lf 13356277955) (lf 7231862342004387381256) (lf 13356277955) (lf 13356277955)) (lf 108203214755541699262988326) (lf 3539325)) (node (node (lf 120956816408716) (lf 1053959967663145046) (lf 120956816408716) (lf 120956816408716)) (node (lf 128656552321218) (lf 882782497342226444) (lf 128656552321218) (lf 128656552321218)) (lf 61030076833839) (lf 9150593950447406153752)) (node (node (lf 58827831894059) (lf 1044912087619141644) (lf 58827831894059) (lf 58827831894059)) (node (lf 117112149942421) (lf 882796790993436704) (lf 117112149942421) (lf 117112149942421)) (lf 1007723) (lf 102266124582956))))) (node (node (node (node (node (lf 548869) (lf 7822338316140471222316) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 1130496974890811412) (lf 102815948431523) (lf 102815948431523)) (node (lf 990910679573217476) (lf 999906875724562464) (lf 990910679573217476) (lf 990910679573217476)) (lf 1007677)) (node (node (lf 918828892453707908) (lf 117659824472116) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 855784546461073558) (lf 1130512371275055172) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305045) (lf 3457357)) (node (node (lf 117657945956498) (lf 126456320278586) (lf 117657945956498) (lf 117657945956498)) (node (lf 15235342531) (lf 8560027915313891016712) (lf 15235342531) (lf 15235342531)) (lf 128108608413863) (lf 128649974726663)) (node (node (lf 4228128799) (lf 126458199326806) (lf 4228128799) (lf 4228128799)) (node (lf 44535388872717) (lf 7674593209172499939340) (lf 44535388872717) (lf 44535388872717)) (lf 16040943847) (lf 9150666008041444212760))) (node (node (node (lf 1089541) (lf 9150593961442522431532) (lf 1089541) (lf 1089541)) (node (lf 11611185293) (lf 1130493676758532122) (lf 11611185293) (lf 11611185293)) (node (lf 119311441649815) (lf 8560054953404329705510) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 10134659219) (lf 7084387493895012302902) (lf 10134659219) (lf 10134659219)) (node (lf 4362510361) (lf 1130531064717836382) (lf 4362510361) (lf 4362510361)) (lf 53332690018385) (lf 3473755)) (node (node (lf 2214797321) (lf 1116998268757950528) (lf 2214797321) (lf 2214797321)) (node (lf 1630279) (lf 7674701293364533772296) (lf 1630279) (lf 1630279)) (lf 860263) (lf 9150359763266782461976)) (node (node (lf 87046201075363972785569808) (lf 126458870415456) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8707854107422429315212) (lf 891794094777696276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958563) (lf 8633895967397272535068))) (node (node (node (lf 13221798021) (lf 7822257255745224917044) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 138002668584992) (lf 3691421747) (lf 3691421747)) (node (lf 8120901719) (lf 7453367404769078444074) (lf 8120901719) (lf 8120901719)) (lf 3490077)) (node (node (lf 99516071190675) (lf 8265096208204882935862) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078618) (lf 7231790284410349322248) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7181492323) (lf 3457387)) (node (node (lf 50031738740763) (lf 13690945612) (lf 50031738740763) (lf 50031738740763)) (node (lf 5973270537) (lf 8191327221019652587528) (lf 5973270537) (lf 5973270537)) (lf 109412288167125515646877738) (lf 837753099614896152)) (node (node (lf 3557138469) (lf 1130485978969063432) (lf 3557138469) (lf 3557138469)) (node (lf 5436448785) (lf 6272640665065582018582) (lf 5436448785) (lf 5436448785)) (lf 1859763) (lf 9150548916650155622428))) (node (node (node (lf 221195) (lf 918833286070501428) (lf 221195) (lf 221195)) (node (lf 12148162724) (lf 1130534359494672422) (lf 12148162724) (lf 12148162724)) (node (lf 123709622509721) (lf 7969930297422576746566) (lf 123709622509721) (lf 123709622509721)) (lf 3506491)) (node (node (lf 7822122132367603810436) (lf 864793389076840506) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11732412989545260630046) (lf 7969687068957837836296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 129757943185604) (lf 3449251)) (node (node (lf 33537051025421) (lf 14227816532) (lf 33537051025421) (lf 33537051025421)) (node (lf 50032947060803) (lf 8191020978444014092300) (lf 50032947060803) (lf 50032947060803)) (lf 1941739) (lf 954846689926742040)) (node (node (lf 319525) (lf 1130488178260787212) (lf 319525) (lf 319525)) (node (lf 14430134467) (lf 882790193923620890) (lf 14430134467) (lf 14430134467)) (lf 16577781975) (lf 8855247897879028072492)))) (node (node (node (node (lf 548875) (lf 8633995055385167888428) (lf 548875) (lf 548875)) (node (lf 102266125508770) (lf 1130534358286712852) (lf 102266125508770) (lf 102266125508770)) (node (lf 990910679573102740) (lf 999913472794427424) (lf 990910679573102740) (lf 990910679573102740)) (lf 2056413)) (node (node (lf 385031) (lf 12080332852) (lf 385031) (lf 385031)) (node (lf 1107989974220062870) (lf 1130534361642156102) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14832803997) (lf 3424597)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 7453232278088559411208) (lf 1613893) (lf 1613893)) (lf 135805189808295) (lf 6641530511643681980440)) (node (node (lf 6375596059) (lf 136353804124246) (lf 6375596059) (lf 6375596059)) (node (lf 12249124497688531337228) (lf 7969930265536739541004) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 13577312605488510992464) (lf 6862963500321660567580))) (node (node (node (lf 1409392645) (lf 9150638997438796218412) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 1130512368456482842) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 7674728331454972461094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260687)) (node (node (lf 10403111059) (lf 8486340043499488362550) (lf 10403111059) (lf 10403111059)) (node (lf 8120606745) (lf 5534653800828964536328) (lf 8120606745) (lf 8120606745)) (lf 1585320401457315920) (lf 3375457)) (node (node (lf 119307280507029) (lf 126456722931776) (lf 119307280507029) (lf 119307280507029)) (node (lf 15503777987) (lf 7674728314962298044424) (lf 15503777987) (lf 15503777987)) (lf 991337) (lf 7896017195049270280216)) (node (node (lf 2886000675) (lf 131956428636256) (lf 2886000675) (lf 2886000675)) (node (lf 1827025) (lf 7453367392674450538516) (lf 1827025) (lf 1827025)) (lf 811091) (lf 8633913981795782049820))) (node (node (node (lf 319495) (lf 9150422829054728552500) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 1130496975964553252) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 7305793463174249873470) (lf 66526963769429) (lf 66526963769429)) (lf 3326241)) (node (node (lf 117110136283283) (lf 117659958689846) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124077) (lf 8191020976244990836744) (lf 4094124077) (lf 4094124077)) (lf 1859747) (lf 3375473)) (node (node (lf 102814874558611) (lf 126457528238156) (lf 102814874558611) (lf 102814874558611)) (node (lf 5436383241) (lf 5534689831825006821388) (lf 5436383241) (lf 5436383241)) (lf 9224444023324234498250) (lf 7822284261949826400280)) (node (node (lf 12148121765) (lf 1130494775062216712) (lf 12148121765) (lf 12148121765)) (node (lf 15101206733) (lf 8781397859094644441110) (lf 15101206733) (lf 15101206733)) (lf 958549) (lf 1116978477548650524))) (node (node (node (lf 42334217805837) (lf 9150503893848021368884) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 1130514568553513002) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 8560289158177139441734) (lf 136903762026649) (lf 136903762026649)) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 9150503897146556252218) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819316918) (lf 891787497707929608) (lf 12819316918) (lf 12819316918)) (lf 129757942939812) (lf 3219847)) (node (node (lf 10478020867438799912972) (lf 126458065109076) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12175328511995280900106) (lf 6125012663782550487052) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16175177933) (lf 116558433779736)) (node (node (lf 860199) (lf 1130493675819008012) (lf 860199) (lf 860199)) (node (lf 12544308436063486623812) (lf 7231871359099246788634) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2039929) (lf 819749696221659180)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8634031084182186917932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344099490) (lf 1130496975025029142) (lf 128655344099490) (lf 128655344099490)) (node (lf 52232641372183) (lf 8191102056431446442020) (lf 52232641372183) (lf 52232641372183)) (lf 3195139)) (node (node (lf 5435957261) (lf 9150620987438333214772) (lf 5435957261) (lf 5435957261)) (node (lf 3691421721) (lf 1130534361910591562) (lf 3691421721) (lf 3691421721)) (lf 53332690034775) (lf 3359063)) (node (node (lf 18143619768329) (lf 7896161332227578953792) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747289283) (lf 8560036922513145774088) (lf 117111747289283) (lf 117111747289283)) (lf 9076843046387410583718) (lf 7822122132363240767512)) (node (node (lf 35736342732825) (lf 1053968763756265562) (lf 35736342732825) (lf 35736342732825)) (node (lf 121509793849485) (lf 6051225691885624573972) (lf 121509793849485) (lf 121509793849485)) (lf 16175194349) (lf 9150359765465805717532))) (node (node (node (lf 10000343173) (lf 7084369478396991160372) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 1130525562596212762) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 8560181054193896308774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227927)) (node (node (lf 14161240211) (lf 9150449851752004452406) (lf 14161240211) (lf 14161240211)) (node (lf 991257) (lf 7231754255613330292744) (lf 991257) (lf 991257)) (lf 1585320401054597152) (lf 3490145)) (node (node (lf 972861642219094152) (lf 8855392030659290234956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5436399685) (lf 7969885227341442498568) (lf 5436399685) (lf 5436399685)) (lf 16712081641) (lf 9150395792063801491480)) (node (node (lf 15235063971) (lf 136354877866086) (lf 15235063971) (lf 15235063971)) (node (lf 1958091) (lf 7674755343157132083220) (lf 1958091) (lf 1958091)) (lf 2056439) (lf 105563585773596))) (node (node (node (lf 204809) (lf 7896071253637961613364) (lf 204809) (lf 204809)) (node (lf 12282388627) (lf 1130525563267301412) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 7969885260326791331908) (lf 8120967257) (lf 8120967257)) (lf 3162411)) (node (node (lf 99516071190661) (lf 1116992771199811638) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575901) (lf 7231799291609604079624) (lf 4362575901) (lf 4362575901)) (lf 15772442819) (lf 3506545)) (node (node (lf 102265051635858) (lf 9150666036628746534988) (lf 102265051635858) (lf 102265051635858)) (node (lf 7047159889) (lf 6124985642184786214924) (lf 7047159889) (lf 7047159889)) (lf 9224444022773874507946) (lf 7822338305145354944536)) (node (node (lf 6912663591) (lf 1130512367248523272) (lf 6912663591) (lf 6912663591)) (node (lf 131956429430988) (lf 7969876227838769135638) (lf 131956429430988) (lf 131956429430988)) (lf 8121147479) (lf 9150638988642703196188))) (node (node (node (lf 95118293049477) (lf 8265096207105371308084) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307581975) (lf 1130531061228175402) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150593986187843240088) (lf 8191327260602071187536) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3408201)) (node (node (lf 84023517438318590189256710) (lf 8265105217603160948794) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 999873890375434248) (lf 4765294659) (lf 4765294659)) (lf 61029808136231) (lf 3441021)) (node (node (lf 121506572181645) (lf 9150666041026793046100) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772262603) (lf 7969687071156861091852) (lf 15772262603) (lf 15772262603)) (lf 15906480301) (lf 1116976278525394968)) (node (node (lf 1400875) (lf 1130512367516958732) (lf 1400875) (lf 1400875)) (node (lf 121510599237843) (lf 7674728324857902694426) (lf 121510599237843) (lf 121510599237843)) (lf 136905708339416) (lf 8633913990591875072044)))) (node (node (node (node (lf 1335443) (lf 117659287601196) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 1130517865746268182) (lf 11611234469) (lf 11611234469)) (node (lf 119311441748167) (lf 7969930278730879074340) (lf 119311441748167) (lf 119311441748167)) (lf 3350935)) (node (node (lf 1204243) (lf 128654940913716) (lf 1204243) (lf 1204243)) (node (lf 450585) (lf 1130534362313244752) (lf 450585) (lf 450585)) (lf 1576312102422495262) (lf 3490135)) (node (node (lf 18143619751945) (lf 963875879414054976) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289221) (lf 8560054936911655288840) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642343) (lf 6715389545532692463640)) (node (node (lf 87045020344130017658339344) (lf 1117024657037197402) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8707854109071898132676) (lf 7969687075554907602964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175177961) (lf 8264952078723155656732))) (node (node (node (lf 11074117765) (lf 819754094268170292) (lf 11074117765) (lf 11074117765)) (node (lf 16107700396) (lf 138000118136864) (lf 16107700396) (lf 16107700396)) (node (lf 48934106603545) (lf 8191327237512327004198) (lf 48934106603545) (lf 48934106603545)) (lf 3244315)) (node (node (lf 46731190542357) (lf 8633995060882726027318) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 8559919828922833928200) (lf 34638576050203) (lf 34638576050203)) (lf 123709958095056) (lf 3457383)) (node (node (lf 118757524668552) (lf 9150548943038434689100) (lf 118757524668552) (lf 118757524668552)) (node (lf 5973352519) (lf 8560199052099731406856) (lf 5973352519) (lf 5973352519)) (lf 61030076801099) (lf 9150404799263056248856)) (node (node (lf 12013887651) (lf 136355548954736) (lf 12013887651) (lf 12013887651)) (node (lf 1071978771065159878) (lf 8560289130689348747284) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2056419) (lf 9150503880653881835548))) (node (node (node (lf 10201669764) (lf 8855301945472603127860) (lf 10201669764) (lf 10201669764)) (node (lf 4094074901) (lf 1130512369261789222) (lf 4094074901) (lf 4094074901)) (node (lf 123709622509781) (lf 8191291225207982391364) (lf 123709622509781) (lf 123709622509781)) (lf 3457325)) (node (node (lf 117108525670533) (lf 126456051843126) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 8559964864919107715080) (lf 1564735) (lf 1564735)) (lf 15906660549) (lf 3252619)) (node (node (lf 18143888236557) (lf 8634040113371674230868) (lf 18143888236557) (lf 18143888236557)) (node (lf 12101532535098593296452) (lf 7305577262904345001996) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 7584194637) (lf 8855355973274968883224)) (node (node (lf 15436406946) (lf 1130525561388253192) (lf 15436406946) (lf 15436406946)) (node (lf 6107619411) (lf 8191291199919214952470) (lf 6107619411) (lf 6107619411)) (lf 7986667575) (lf 6862999537914772619308))) (node (node (node (lf 94568470126724) (lf 116560312827956) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015642742935) (lf 1130517868430622782) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 8781695128555888640080) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 118207768879251) (lf 12482986042) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 7305649318299359805448) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118569510) (lf 3383707)) (node (node (lf 990878240020267148) (lf 1117010363385856086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1679437) (lf 891789696731185164) (lf 1679437) (lf 1679437)) (lf 1648379043718676526) (lf 123155503644696)) (node (node (lf 90067113590792198824411146) (lf 1130534357749841932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237829) (lf 936839987327189024) (lf 121510599237829) (lf 121510599237829)) (lf 1007707) (lf 8265006130714777223212))))) (node (node (node (node (node (lf 548871) (lf 918828888023990316) (lf 548871) (lf 548871)) (node (lf 129204227498147) (lf 1130512368053829652) (lf 129204227498147) (lf 129204227498147)) (node (lf 990910679573217428) (lf 909835981346619424) (lf 990910679573217428) (lf 990910679573217428)) (lf 892989)) (node (node (lf 253969) (lf 1035926877187555380) (lf 253969) (lf 253969)) (node (lf 1107989974220161190) (lf 1130514570432561222) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101305037) (lf 3342673)) (node (node (lf 963870386017198226) (lf 9150639005135377612858) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 14161633475) (lf 6272640657369000624136) (lf 14161633475) (lf 14161633475)) (lf 131407143526567) (lf 15033171975)) (node (node (lf 6375612447) (lf 9150639020528540401750) (lf 6375612447) (lf 6375612447)) (node (lf 12249124497688531386436) (lf 7969741114352389636108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 131957436268774) (lf 131951596797976))) (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (node (lf 15906218149) (lf 1130494776270176282) (lf 15906218149) (lf 15906218149)) (node (lf 122609976631447) (lf 7969849215037097885734) (lf 122609976631447) (lf 122609976631447)) (lf 3162383)) (node (node (lf 10403094675) (lf 7527109351664846848054) (lf 10403094675) (lf 10403094675)) (node (lf 8120705077) (lf 1130534363252768862) (lf 8120705077) (lf 8120705077)) (lf 53332690018337) (lf 3490139)) (node (node (lf 5972959257) (lf 12885639232) (lf 5972959257) (lf 5972959257)) (node (lf 6912925767) (lf 7969849198544423469064) (lf 6912925767) (lf 6912925767)) (lf 8121098345) (lf 94568200896536)) (node (node (lf 1335331) (lf 9150639026026098540640) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898083468) (lf 936830091722489876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958547) (lf 100066027552796))) (node (node (node (lf 7231862348606289805445) (lf 8264979113515059462196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959857203) (lf 138003608223776) (lf 3959857203) (lf 3959857203)) (node (lf 5973401625) (lf 7674728333653995716650) (lf 5973401625) (lf 5973401625)) (lf 3178785)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998013082) (lf 7305577260705321746440) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1892579) (lf 3506539)) (node (node (lf 85231410240267290920763402) (lf 8634085144969901506636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7047012361) (lf 8560262102494514708488) (lf 7047012361) (lf 7047012361)) (lf 131407411962027) (lf 8264979098121896673304)) (node (node (lf 11611185315) (lf 1130488177992351752) (lf 11611185315) (lf 11611185315)) (node (lf 62128917192781) (lf 7453232285785140805654) (lf 62128917192781) (lf 62128917192781)) (lf 1728691) (lf 117658213859356))) (node (node (node (lf 352267) (lf 8265060178308352278580) (lf 352267) (lf 352267)) (node (lf 12148162708) (lf 1130507971483648042) (lf 12148162708) (lf 12148162708)) (node (lf 136903762043033) (lf 8560226107782356140102) (lf 136903762043033) (lf 136903762043033)) (lf 3277119)) (node (node (lf 7822230220957885309074) (lf 8633941019886220738618) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115691405495) (lf 738665108095631368) (lf 106115691405495) (lf 106115691405495)) (lf 129757943185572) (lf 3473785)) (node (node (lf 18143888187405) (lf 9150593983432754987092) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979623499) (lf 8559955859918876213260) (lf 58829979623499) (lf 58829979623499)) (lf 15906726093) (lf 8265096191712208519192)) (node (node (lf 2617548809) (lf 76973665943564) (lf 2617548809) (lf 2617548809)) (node (lf 14430134419) (lf 891797393312579610) (lf 14430134419) (lf 14430134419)) (lf 16577781943) (lf 9150395803058917769260)))) (node (node (node (node (lf 286739) (lf 8855355984270085161004) (lf 286739) (lf 286739)) (node (lf 128654404575394) (lf 1130488178931875862) (lf 128654404575394) (lf 128654404575394)) (node (lf 1761367) (lf 1044957166320730144) (lf 1761367) (lf 1761367)) (lf 1941725)) (node (node (lf 9961448981879765155846) (lf 8855446060660679245876) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 9076653868811560468630) (lf 1130517869235929162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832738461) (lf 3473749)) (node (node (lf 18143619768341) (lf 8633995066380284166208) (lf 18143619768341) (lf 18143619768341)) (node (lf 5167947843) (lf 7674593206973476683784) (lf 5167947843) (lf 5167947843)) (lf 9076870068535266394310) (lf 6715317487938654404632)) (node (node (lf 4228112407) (lf 1053965465221333082) (lf 4228112407) (lf 4228112407)) (node (lf 121510062301387) (lf 8560289126291302236172) (lf 121510062301387) (lf 121510062301387)) (lf 1657386792662171752) (lf 774704903854850076))) (node (node (node (lf 2483134469) (lf 128654404042796) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 1130514567479771162) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571222) (lf 7969876236634862157862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293455)) (node (node (lf 12013723795) (lf 8633913996089433210934) (lf 12013723795) (lf 12013723795)) (node (lf 532505) (lf 5682227753418909384712) (lf 532505) (lf 532505)) (lf 1585320401457315872) (lf 3408225)) (node (node (lf 119307280507017) (lf 128655746220096) (lf 119307280507017) (lf 119307280507017)) (node (lf 127008023044291) (lf 7969876220142187741192) (lf 127008023044291) (lf 127008023044291)) (lf 16175145191) (lf 8264952076524132401176)) (node (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 1958097) (lf 7674728321559367811092) (lf 1958097) (lf 1958097)) (lf 811059) (lf 9150422815860589019164))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 1130512369127571492) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 7674728344649111994430) (lf 53332287332377) (lf 53332287332377)) (lf 3227943)) (node (node (lf 86321931657349) (lf 1008906378532306998) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094124061) (lf 5682272789415183171592) (lf 4094124061) (lf 4094124061)) (lf 15772475619) (lf 3408241)) (node (node (lf 102265051635858) (lf 8855491109851092566092) (lf 102265051635858) (lf 102265051635858)) (node (lf 7047159877) (lf 5682263784414951669772) (lf 7047159877) (lf 7047159877)) (lf 9224444023324234498218) (lf 8265006119719660945432)) (node (node (lf 11611185285) (lf 1130496974085505032) (lf 11611185285) (lf 11611185285)) (node (lf 16174948557) (lf 7969849206241004863510) (lf 16174948557) (lf 16174948557)) (lf 958517) (lf 10469720092))) (node (node (node (lf 80999653353768227677749252) (lf 112162266251316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228309031) (lf 1130517867088445482) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930329) (lf 8781695123058330501190) (lf 136904298930329) (lf 136904298930329)) (lf 3227975)) (node (node (lf 47830433718291) (lf 112162668904506) (lf 47830433718291) (lf 47830433718291)) (node (lf 1581121) (lf 909801896485847048) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 3375485)) (node (node (lf 86322065875085) (lf 8855491114249139077204) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519691929477130) (lf 6272586616372495335436) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 16175177901) (lf 8265105198911463276568)) (node (node (lf 303113) (lf 1130494775330652172) (lf 303113) (lf 303113)) (node (lf 12544308436063486623764) (lf 7453232287984164061210) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13872496543863466164312) (lf 8264961094718503436332)))) (node (node (node (node (lf 1204357) (lf 9150539918246993887276) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1130507970141470742) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 8560036937906308562980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3219847)) (node (node (lf 2214731785) (lf 126455917625396) (lf 2214731785) (lf 2214731785)) (node (lf 8120623157) (lf 999913474338046032) (lf 8120623157) (lf 8120623157)) (lf 52232909938719) (lf 3408215)) (node (node (lf 2214797335) (lf 8265096213702441074752) (lf 2214797335) (lf 2214797335)) (node (lf 13758931139) (lf 8781397851398063046664) (lf 13758931139) (lf 13758931139)) (lf 9076870068535266164902) (lf 7895909108658213191704)) (node (node (lf 53328528777241) (lf 15435874394) (lf 53328528777241) (lf 53328528777241)) (node (lf 121510062301381) (lf 6125012668180596998164) (lf 121510062301381) (lf 121510062301381)) (lf 16175194345) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 7527091336166825705524) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 1130531060154433562) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 8560199068592405823526) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 105565330604086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 7305541231908302716936) (lf 1531963) (lf 1531963)) (lf 123710025212121) (lf 3514795)) (node (node (lf 118757524684948) (lf 9150539935839179931724) (lf 118757524684948) (lf 118757524684948)) (node (lf 5973270597) (lf 8560181037701221892104) (lf 5973270597) (lf 5973270597)) (lf 136355549880550) (lf 98966247473176)) (node (node (lf 11476983971) (lf 9150666053121420951658) (lf 11476983971) (lf 11476983971)) (node (lf 1827015) (lf 7969930269934786052116) (lf 1827015) (lf 1827015)) (lf 2023651) (lf 8265060165114212745244))) (node (node (node (lf 10201669764) (lf 864790090541957172) (lf 10201669764) (lf 10201669764)) (node (lf 12550824099) (lf 1130534359360454692) (lf 12550824099) (lf 12550824099)) (node (lf 6510288921) (lf 8560181070686570725444) (lf 6510288921) (lf 6510288921)) (lf 3195179)) (node (node (lf 117108257235077) (lf 12214550582) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094074925) (lf 7305586267904576503816) (lf 4094074925) (lf 4094074925)) (lf 15772442787) (lf 3359091)) (node (node (lf 12483518610) (lf 131955086458956) (lf 12483518610) (lf 12483518610)) (node (lf 5973352457) (lf 6272559594774731063308) (lf 5973352457) (lf 5973352457)) (lf 7584194667) (lf 7896125281440327368728)) (node (node (lf 88859811120685952352403462) (lf 1130514566271811592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 7674737329858134196246) (lf 1728595) (lf 1728595)) (lf 8121147447) (lf 128653330300956))) (node (node (node (lf 112710479093893) (lf 8634031088580233429044) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841255) (lf 1130534359763107882) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117012018962530456) (lf 8560262142076933308496) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3424585)) (node (node (lf 84023517546408279848181766) (lf 117660227125306) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033730115) (lf 1044909887320227848) (lf 5033730115) (lf 5033730115)) (lf 108203214782563847118798918) (lf 3473789)) (node (node (lf 86321998758028) (lf 131955623329876) (lf 86321998758028) (lf 86321998758028)) (node (lf 129206375243971) (lf 738667307118886924) (lf 129206375243971) (lf 129206375243971)) (lf 1957999) (lf 10201284632)) (node (node (lf 58827026571307) (lf 1130517865075179532) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307530437) (lf 7674737332057157451802) (lf 119311307530437) (lf 119311307530437)) (lf 16712007896) (lf 8855274919476792344620)))) (node (node (node (node (lf 1597587) (lf 1053936877918961708) (lf 1597587) (lf 1597587)) (node (lf 11611234445) (lf 1130525562327777302) (lf 11611234445) (lf 11611234445)) (node (lf 119311441748119) (lf 8191327236412815376420) (lf 119311441748119) (lf 119311441748119)) (lf 3482023)) (node (node (lf 1543675923) (lf 9150666023434607001652) (lf 1543675923) (lf 1543675923)) (node (lf 991287) (lf 999917872787210328) (lf 991287) (lf 991287)) (lf 15101321431) (lf 3359067)) (node (node (lf 2214797333) (lf 8265105220901695832128) (lf 2214797333) (lf 2214797333)) (node (lf 13758931077) (lf 8781415865796572561416) (lf 13758931077) (lf 13758931077)) (lf 7584161895) (lf 6862963498122637312024)) (node (node (lf 87046201075363972919820312) (lf 16107044954) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8117504253868195217548) (lf 738671705165398036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175177937) (lf 8855247889082935050268))) (node (node (node (lf 13221601413) (lf 8264961099116549947444) (lf 13221601413) (lf 13221601413)) (node (lf 1966252) (lf 138001460477984) (lf 1966252) (lf 1966252)) (node (lf 6510288983) (lf 8560262118987189125158) (lf 6510288983) (lf 6510288983)) (lf 3293467)) (node (node (lf 46732801155093) (lf 8855355989767643299894) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178115550791936065562) (lf 5534689829625983565832) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123709958062288) (lf 3359083)) (node (node (lf 1269787) (lf 117661435084876) (lf 1269787) (lf 1269787)) (node (lf 7047094343) (lf 7969930263337716285448) (lf 7047094343) (lf 7047094343)) (lf 61030076604459) (lf 100065759117336)) (node (node (lf 15235113123) (lf 138000118751274) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 6125012669280108625942) (lf 1712209) (lf 1712209)) (lf 2056403) (lf 112160655638556))) (node (node (node (lf 1245321) (lf 9150449850652492824628) (lf 1245321) (lf 1245321)) (node (lf 3557072917) (lf 1130514568285077542) (lf 3557072917) (lf 3557072917)) (node (lf 136903762043093) (lf 8560226106682844512324) (lf 136903762043093) (lf 136903762043093)) (lf 3391797)) (node (node (lf 117110136348821) (lf 128655075131446) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356244535) (lf 693629111553441800) (lf 35738356244535) (lf 35738356244535)) (lf 15235326117) (lf 3375481)) (node (node (lf 33537319477275) (lf 9150548947436481200212) (lf 33537319477275) (lf 33537319477275)) (node (lf 12101532535097922191368) (lf 7453151215494289850380) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 7584194605) (lf 9150503878454858579992)) (node (node (lf 126456052375714) (lf 1130531058946473992) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430150867) (lf 8560289131788860375062) (lf 14430150867) (lf 14430150867)) (lf 16712130791) (lf 7527082324569524437036))) (node (node (node (lf 112160656171140) (lf 963869282344288308) (lf 112160656171140) (lf 112160656171140)) (node (lf 135802505322663) (lf 1130525565012131902) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844703002698) (lf 8560289168072744091736) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342667)) (node (node (lf 118209782161559) (lf 9150593969139103825978) (lf 118209782161559) (lf 118209782161559)) (node (lf 14161584323) (lf 7674584199774221926408) (lf 14161584323) (lf 14161584323)) (lf 128108608643239) (lf 1008908577555300359)) (node (node (lf 120956816359564) (lf 14362034262) (lf 120956816359564) (lf 120956816359564)) (node (lf 44535388921925) (lf 972854491231813644) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090855) (lf 126454038577176)) (node (node (lf 90068884478223274941366282) (lf 1130485979774369812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237781) (lf 972868784883023904) (lf 121510599237781) (lf 121510599237781)) (lf 1007675) (lf 8633941012189639344172))))))
set_option maxRecDepth 524288 in
private def p24132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c46bf463f8316019431f46738cd619ca334c6010c06087c108463f85c2051c33486ab0c7d361e69b808e844700f41118d858362074a6c1c629011d360668c8d3c9aff1804301821d042535f605180f29af70af40fe448187ba12542404d798c060ba26b5c5830b7a16d43058d6a9aef33f4053817e9ad7143c1d585a2946718043018d688e631cc450080511407344c6aa813293ff012404b8183033a03cc3c0cd230c95047667e80a71a260472398ca011a263554398811d940627fc08e8a108e6317042da8a011a2635741458cfd003a07746aa82670c021cc415587810a6217c2500cd6b140228cc6bac03500b528ce6ae85b50c0216fc4e38a3303de07ac0f98a25144e28dc0d7827d03ba283c2828a2d1aea28d421a8415131135d61d68341146135be20784a1146928ce1798a330c0601541748d6e9ae70d045164d6f9ad628046ae85c10b6a35bc09682889adf18043c14a33946635bc1204d71844a08ea6b7c35b06ae28dc2d08a309ad7183405c8d6b02f2097c51286011a7635b66a987d69a77089469d4d6b8172170413386011139187630e86869ad306dc10a4d678c121b8437986f09acb005c019817f02a9188631086909abb35946ae46a18de61a826b2c6011aca0a7c4dd4d658c02266c2e085b50c060a7414985f30f062274233846f04ce262425089a9018a034424a81551469196669186588dc71b943714d638c5e023a6b0ca2b1a26285a345c6f30d15357e06882669abb180446f4d5b84de289a501c1150222280a377c6ef0c113566514853f145d328665089c69aaf0f1c1b38a8e9aab029c67e4d539aa635544f1815b13c935560b3815d1401354e5018a2302c227aa6a8ca430306286a69ecd3d141e06045084d4f947a06040c18a291a26285232ac6eb0ca9353601b805c9a9729b41d88a6a9a9306b427a81d69a8f1b743274d45942a28144e78d43822203ca6a0c9d70762275269fc04b011e347407c48db84e6236a69ec1830312288a64aca5f09ea2a1a312c6ed0c491b5e2d98609192a1b5a37ac6f50c1134ee01e807c9a2334443274d398302057404780711a6f189c375862282fb1834019803502f91876047861d0c6134d6315808e9a6701340278a5c9a63043402c4d2f85f210541944d2d803a0852695c63501e534a60518cbc9a4f00dc02d4d259a3a023a65eccbd011d348e36e86349a3b18d4688c6dd0c5532f63168cbd01e5342e6858a350322283a685c189031a287a4fec06500ce28a2319c6eb0c65184e18684ea8003184c52b800103de3472329c6131a15185e07d80228c27000411286528007062407940018ca6182c691822b0ca629244fe82170c060bb4174826d05de3494000815902ba346451c400181263444031819d0c8e192430986170c661894037800100060094016802701e628344f08d1714413496086811f024a28344f0804100b9348e32986030c02087410a81b71a1729940f28a568ca729246918d0b0ca5348e524810d023e049450689e11a3f00d402b46539a2a29dc328865304fa2994116804d149234440338d1f1a43180c17482ef033a023c686cd0d0c8d347e3298a490c1a024c04b89fd13c200cc689807d1a2e05e2329c65104da292468886031442012c08b82e905de194c07986330c26191c685819d0126025c4fe8d1d93c2346e019805a9a17056468c8d0b1471346630181528ca3180c17646378c6e1b243284d178256017268ac6030c02084267fc09b1539194e04e80a319fd186e30d86528d831bcc3604d138c06343a688c6030302060c51c8a211a1f02b40ab4d0d8dd6189a685c15902b6057450689fd1a1300ec03e4d07835e076a368c1af03b9187e30f86d09a0b016c30585bd006e00e42754d03803600840e94d018072016a67fca3919fb180c0ab4cfb88aa0f242938cd099f3122c2024cf788be17ca0dcc1b903761722310c6210dd133d607f828a99e7174c29185ee82d7050c0b5465f8de6197a678c0d119c133be2ec8327082d33861248266896318242588ce10de133b62f185f299d732e40114ce98bc2119c2f94ce781a23396125826699c712b43458ce18de61aba66fc0d302f133761ef8461091a034c2034cdb8496336606c82668d1b1b9434645338a66335e2ef85f099ab1a2434fc6fd0d3d1a5637e86948cc31b9433044198bba110c078841899a7122c2b8831b073933462f784ad0dc61b943584ccf89ca183c2024ccd8b9a10e41ec83ec9997005c00f8322999306cc0d882c8998f0b24662c1b1041d330e05280e29983330459f833f1669330665f8b4306862cca164c603059132fe1aa833d166d19c63388cbd8d9218da65dc24b04c932e60d981b50b9132de1d989dc996b17842504cb38776168a658c0ab07d132be24383a2995b16dc2e1842e9957177c2fa4ca9814a0392653c487074d32962ba8610886718043018908885b10cc2dc842c994718342604ca193ae11f44ee4c9f87ca0f9c2e38265193b07440e480229937123c3084c998bfa0d9c2ac847f192f182434f8c958dfa1bba649c1b704193246304865d0da61bda647c4870c2132362fe83670905322e05a815099130f841f18022990f157c2c94c858bfa12541ee847e990310fc1e08c80923f111422a891e9243248421f89288433157c10c45ef8b9617ba641c3c307922522640c32706b9) (q (ReplayFast.packedGroup 6 0xfc5358d990101281653581e71afe293a0d0c9f30cd2299a0a4c5c10b6a0524143810a8293062c03286010c06007404e80a5042a052c0a482bd140905060d08141012e02646f0c3ad148903d60478d1d01e9377609f8603030234f451f8ddb84fa0bb20a0c603028206841db8ddb14f20bb413683bb150601940248a41030204946f08a3304fa29ac6ee8a189bc306841db8ddb1bbf07ac52e4ddb8c0605040d083ad068229f4176826d07762a0c0328049148a06040928ddb146609f45378a1d1bbb08c46944ddb868206841d68dd983d629826ebc2750a7e22ba6e9c3ad076e2a226dbc9f70cd229ba0a0c05303420ecc0a04d0b84ea22c20a0c1410342342c6db8daf1b770edc5434db79a1606846d1c3b707762a32685c1411a1636bc0d083ad06822a3a6c7c5970a29342e0d0834113db0eb41dd8a9c828306841d981a1028228cc6c882e39466363a0a0cd0b046e062c0d08da300ca012404781a10c02180c6bf86690422085410b81a702820edc54386290dda185431386eb0c4601940248a4f13ea00ac171414180ca012404786290dda185431386eb0c4627b401581e714be27bc17c814093db18a437686150c4e1bac3118065009229444f682f9004e05060a0806e9b47363c6c8c3b714d5363e1a083ad14dd342e0d083bb05cb29dc5198a6503ce36420d0c1a109e20b9252acaa7046201940248603011e18ac36e863503d6298c176826d04fa23de5238dab143d13c61d88a8b06820ea454c42e583420b9404b8a4686cb13d448142e59ba606845538a9100ca04fc024860305ca29fc1b28a73046207ac53182ed04da09f452381251a1634a46e243658c02180c52a42e59ba6068455382e5146636bc53942e59ba6068455380650316012411b808f0c521bb432b8a6305ca29cc29f82bd035a080a172c1a11ba62a9c032818b009208dc04786290dda185431386eb0c46068403280490c02180c3348211042a27e410b81a7004e0b8e6eb806f06ca05060a08014834313c46e58dd300ca063447b84f11b1e0b8c54182310092023c31586dd0c6a180c1d481a105ca29f41768da304da09f4525c1251afa2872172c3a9076218343018db683430ea4032818d0462012404786270dd6191c3018143034229f41748da305de36ea0d0c049011e189c375864707620682171c18d00ca0af4029822f0092023c31786ab0d9618b4364866714960b94171826d05de37642be85890481376627781e09b1f13c46c78dcb812e02646d1c3a91489363e6e98065031a23dc6c78a8304620124047862b0dba193c27883b10c1a180c1d48da31b9636de1a08a41097a36da6e5c065031a08c4024808f0286372a6e8c1250345368e6d18a889b97189c375864703430d040d084a9148136ee092819c9b4708c4024860314c229f40d684f505da09b40eb41a18c0629e417482ef034229026c7cdd30b6a13c41d885bd0a3223dc0c680650c060af41178a4b120a0ea46c780991bb1363e024808f0c5a1b2433382e50c0616d41d885bd0a3224141d48da309ea363a6d1c26f14b9292e1d88a8d06820ea454e48f789e20ec42da86030b7e36ec5258a331b82299c17682e904da09f41778a15086a28f4051841513fe050c47b4a4b9ba2374c6dd8a8309e218043018dcb042a06c46d182351495368e3008603042a00841bd837d0362084410b818d00ca012404786270dd6188c6d14dd994c213d45444a8380022a0a6e8c1eb14b136ee2788dcb1ba228cc6e083a91b75372e04880991b960ea433489f69ba3374c16e8da70c0213c40c680650092180c04786270dd6188c6e88211042a085c01081b106f60df46d1c6691b46375e01380729b47368c4f74dd19b820d046e544f19ba611f454a8dd114da08c40c68065009213c40478dcf812e290a278cdd308fa37445368dcf031a0124301862b0dba18d42788dd714f513c631786ab0d9618b43648667152a08c40c682bd05c60bbc1d58a87152a09042c485a10afa13c45494dd188fa37426e7c47d151e02646e98a95031a019402486031ba229b4118808f0c561b7431a8dcf1bb229ec176826d04fa37146d58a429bb30af4547860d0c0612f46db8a429baf0bb413681eb14be09f46cd8dc49ba70ebc6e94dd58302291a6e9cdd315320ee41a08a8a9ba70ebc1da847d151e0ee41a08a8694ab28cc10a8a5514c537465198dcf83d6297a6e6c6010c0629b4519821514be06c40f38a509b9729cc537847d075229b26e4c6031b8f0af447e4daf857a18043018dae9b8b287c23e8a1a9b7f36346df4dc394f229fc1d8847d14f537066a5847d14e536fe5338231150536f620a897e940b28f40ad8a049b7728cc1a08a6e9b73044407a4db7895224026dac7311b67356451c4db18a7e0dc26c6c22f1b1936be29f8908802308bc15e80110026052c1b482029b5b105469f4115822a028c695c6dd1a5527fe08a89fe9b5704546be4da98c4e023a6d3cda7046a08dc52d4da794ca08cc5414a558362079c52a4da59afe079c5124da383ce27b26d0ca6d08fa265a6cfc34114f1367629f899a9b3704646be4d99835a0af410b81fc9b2f16841204d9594b235fc52542e1857a0b82525c1ef1495364e0a187d69b2329dc6bf8a569b1f0d0453048f58952105447a4d8d846e29da686c08f1a1a068a6c5c217047536262cb85869aff) (ReplayFast.packedGroup 6 0xec46a58a5d1432281c0338275022232f224dc0050e62012447b8067011e18ac36e8635132a14fc52f8a1b093628224cac0491442283424d8a6491ef01240288dcd14b228540348275011e34746a2466f8132001439880490c02180c5168a39076235645178d7f0cd208440348a2513ca085c047802b070234dc03945f98512076a29ec53f1429126e13a8d42882329dc27a8a5886d3296450a827511b900461d7849b00220ebc00285b50b7e0eec1dc8369068228c415d8d13082228721b4c0050776063c1dc83af05ca012430182b9145a019c1178d1302ae023c50c809d014e18ac50386dd022218d4079836904ea29720f1c5c10b6a0a240f1453b84662962278c597146d00461d78011093729f41dc8d9e80230ebc00882e5812e02645224011800a0eec0c783b905ca08bc03383af0092180c047862b0dba18d40088369068228c415d8d1302ae287404e80a7082a36e45054369800a01243018a2d1a26055c50c801d013a029c503811101e600a613681da80230b94033822f000a0eec0c78049011e18a4376861507720ed41d78029068229840088a8e8053019c00287310092180c5168a5d150e055c0d68369013a029c00a8029140d104e13a8dac85cb0ebc1728a3314de0ee41a082b88327001430086031456064c53342e585ca00141da83bb0772365415c8dcd031e08cc00842e5812202646db401180d20014024808f0c561b74337834114620aec0088d131a5e287215cc0050c02180c5168a6b032734b40ab418f831e064c50f8d131469050652d8a830b7a16d4300851914f2014e27a8994800b014c0024115857a09d44544005800a374c08a80051466180c15c814105da09b413e806500920b8c16e8231011e18ac36e863505ca0eac50242e58092292c5224141857204540028a3302820b8c6e48a7d075629e216ec2dd153a0eac54642e394de0eac53542dd875e0ee454442b98572001430182ed04fa09b408a8a330282019402482dd00020b942098a55075a0ecc5378a8f04620b8a209c3250b6a16fc2498411886a36f2172c2b9000a180c176827d022a28cc0a080650092287450a83a90462286c171c08f1b6227d431442dd864a01942da86010b7e0eec1d782bb086a29bc50e8d9d014610544bd81fb1a7d0ae608a80051466019402482b9057636fc04786290dda19f408a82bb000a28cc0a0806505c60b741d683b313da36c454742bb87760ebc54c42b9822a0014519814100ca012424d8dbf011e18a4376867d0572299c53e8a83075236c453d42b980ca012404781410c06371c31686c90d5204540028a33028217e4300860305ca29bc4df849d075223f44cd8413082229b415d82b90a7a14ec36b449b8c060ebc53e8dc714dd0b760a08065154e29cc2788db1152104560028a3300ca0124301849b05ba0ba41768ddd05de09b413e83411afa000408a8d910462023c31586dd0c6a23dc1db8a05943236ac52048f7809223da08ac06500920454118808f0c4e18ac37586dd0c8e18d46cd8a04822b01245278a3d142a04543254d7d80920eec1dc8a8b1432290408c84a91afa1e063c081a29b630be46d84a5594aa29ca502ca051421367630188fc89370d0424d818b1b320edc53c449b868200145198dd10282180424d8a6714f22a0c1d88d9d14f5126e0028a331ba236fc0328049011e18b436486a906820504301849b1b8e36466c88a72893728cc30188fd09360af42548a3c9ba7062c6ee42e394660b8c5394dd1800a28cc0a0860307720d0453c8dc714d536660c5818d14fd2a161df860d095212f44c949ef947e08bc51e40059b3200140c08de114a500166cc800503d629841d58a5c800b36640028a85000207ac53083a914be0be44f782311b2936661a083bf028218340f58a5d14760edc25e8a630952264a4f7c00514760494542800102820194024808f1a4218a40ae86ed13de19f43348db114b12a161d78dd907720d046ef4a53831a3752527ca3d140b12a46e84005800a281453e8a5b028216f42da83ab075e29e428c8a9b150528160028a05028216f42da83ad076e0eec4f68dd314c2146454d4a05800a05043018a4f1b4e2a1450283ab14c223f415e8a6f1afe079c5294a8583160194024808f0c5a1b2435481410b7a16d41928519150a298c24e8327132d2a160a08a85153713d44cb4a858282180c6e382e4949f062c002814100ca01241da83af07722a3c54c8a6115120be4119808f0c5218ac37686dd0c7619bc0088d2f065228740a4c40f0291004630084ef09e6161c2cb8a9a800b001400883b71b3d27d6376867c800b00441db83bb1b4e00141a08a5c800b01940c58049011e18a4376867d0cae189c375862307660edc0a086010c060d046d18a87149e0dbc1b5853f000a27d2008c341028201940248601002229fc53c818d07620ee453d8da71506023c31386290dd61bb4311867d150a00146cc8d9d14cd366630086030cd208444f98217070201ca542cdb106d6299c1c0866913e500461a0804902820044032818b1b4e023c31686c90d5207ac0c58a63093612a451d4a058282180c52e88fd057a2812008c18b00ca180430183b507722a1c52e8233011e189c31486eb0dda188c31d86570cfa293c1b58005002227d65358669042227d410b8072949f08cc032837d06fe0e0454289f50cd2))) (q (ReplayFast.packedGroup 6 0x5f600289d1064a18046e1805b006a00cc0be8d530f95064e00289d10c02180c45788d102861e940be805a828f17042da828f0c060af40a38a5f1a16286a0a3c5c10b6a0a3c192814704de0aea0a3c2bd0c02180c45488af08fa14fc6d18aa68133045403085c10b6a004414785bd0c02146404c8a7b14b629e45418a1709ea14fc46d40998b6a01842de8519022a061c2e08011051e180c15e809914be286c54a8c9504ea22b204cc11500c2061c2e085b500220a3c04c83ad057a051c3018193057222a20c9c5b50b7a14640c982bb84e2284a0c9c6010c0609d450c8a2103260d9215cc60d0c16180430188af06ce229c68d83a2828f00143008603139a27146eb89e08133341404c411580c2061c2e085b500220a3c5338a59142a09d408a8325076e051a0f1ca3d0126346c4f841479b82235a08ac5bd0b6a29ac28c841111b901862e085b500220a3c0308a2b0772289c50782750b6a16fc1dd8a2d086a078c51a4061802201841dc85c10b6a0a3c02889fd0b7e0eec21a811514f6296c53c8a7f142e105423e8273119104561dd83af057a34cc30684bd1b3a371408a80a314be2a1c54881f708250456301847d1b8a298c52382bb014609d404d88ab011e18a431586ed0dba18ec31a8147032e03ca04cc5c10b6a0a3c0028603139a27144e88ca1022901862e085b5051e299c5368a59142a09d41dc8a150b6a16fc1dd8a6b086a29cc20a847d1191004603080110132061a0fec4a9131d02666828098830f36cc5004099800a16f42da86010c0627344e889d713c20af429f88f919420edc28c836513a900461d78051002228c404c8a2280230ebc0308051077600440a481f7030e291c04d82ba83ef2a3c04d8a42830f0af423e8d9c829329f404d8a3e822300144e4809b13b101860888a2913fa28f45368a59009a01442de85b500c2023c04d8a6f05c60eb41d5841114e614646d04061800a273c0a48a731b220eb45378335067a29a45388039025e01820a4c62d0d921aa431486ed0c76299c23e8149093904461d78a6f00a228f404cc09b00210146028822f045a296a028c53b14cd00461dc8d3307760ebc4fe808f00220bcc04c80511ab628aa028c3b91a66023c31486ed0cae18ec1dd83af048208ec2cb821700a20af453e8a79067e2a0204cc3b91a66023c31586dd0c9e02645138a2d035a075c27984f1048102661dc8d33011e18ac36e864f0c521bb432b863b077234cc1dd82410476165c10b8051057a296c53c8a81035a13cc0eb405183fa003c0d6814b14be11f453140118c5a1b2435486290dda18ec5338a6d145229bc5398a3d08fa12a40a48498800b180c008805106d20ba417682ef04da09f40028d3d07660262002c11100220da430182ed04fa09b417482ef1466001404c811d87760002088c01106d2180c176827d1a7a0142002c051000a1cc46a7853f1aa102663018157013a34640ac8d1300a202644ff8191148d02665088187143d014600880511b960da430182ed04fa09b417482ef1466026468c815705ba056404e83b5057208c4000409980a20ea41d880050131014600880050e62180c1b48a3305d20bb4177826d04fa01441728dcf093634640ab8159013a0ebc15c853f0001014600883690c060bb413e8a330afa180c0888157013a34640ac80111aaa0bb413682e905de001439880510c1a047450182b902fe08c40fd81f700021d1438f83af077601ec11c84bd0e821d246ab8746822300143988111145207ec1d78a311446283c30685b50c0616fc1dd83b9146a10d425e88f5145915f61b4857d05bb180c0ab809d003a34640ac801105da09f413682e905de28cc024811d0572019c690808f05ba28422bec01106d2180c176827d1466001408889fd141e0464008860305da09b417482ef000a01241d78a231462023c313862b0dd61b743238635034603dc25184a91add14f6689828b0ca1126e04b800514450da600880050b8216d430182ed0516344c0f58a2685bb01242c541e3882a23320c9c53d144102666b98a3080230014398801101322a0c0c9853f14f60ec453c83a9068229f20c9c099032504460028db48133026408880111466078c689860302ae00742e085b50bf10ae650a89ff1479078e0028731146228e41d48d588223001404c81e3031e004439886010c06369c08882dd0572344c0ab801d013a029c10a82e30a7e0da41d883a915110da624d82e507562a1a15cca31075628b20f1c0050e62180430183ad13da0ecc5188a8f02ae14fc00e821514dd04462da80110b7a0c9428c8099000a16fc08883a9153a28c45308a9909ea344c50e8435082a2612088c005031e00446d387310b8216d430086030222344c0ab828f003a027405382150936025c0f18a490a7e290a0f1c5b50b7a0c9428c841106d1044600287311472289c6d28d588133004400280490c0602641a082b9031e23dc5198d8d0cde344c0ab801d013a029c0f1857d06c60ec46a58a19140e019c088808f0b17076c315826d1a5515f62778a331b1a00140c78099077e1cc402483bd0a0a2654033808f0c5e1aac36589bf0a7e2a4c2c5857c937f0d64554499586b229d247bc00506820ae40c780111b4e23da15cc0050e62368c1db83b3057214fc54348f78132012430086030cde344c0ab801d013a029c10a849b06c6) (q (ReplayFast.packedGroup 6 0x104600289e086d300144ee4365800a276a192c00513b10b8600289d685bb00144ea4275800a274a100c005139d07f600289cc83f700144e541f7800a27220f1c0051389069e00289c2832700144e04187800a271a0c2c00513a1052600289de828f15c4308411589aa008a087c5670c21023e369865c80b300cc02c4011801e17042da853d002100960878a008023003c3288011032600442da85c10516346c012808e821f18044cd84330c02364a047c60d02f6180404f8d6c804b003c2da860d0b7a182c0bd8025076e0eec28c8001030e14fc52c8a3d13e229ac0ae84f50f920eb41b383a30f710096306817b002216d42e0828b0c1600945118a35030e27941d783a3146212f425483810f6e027c6a94025801e294c03480251476291c51e89eb009a08b423e853f0ca60ebc1dc82b9148a2904047838105f218c41b580538cd619fa012c00f14a60044012800f0b6a170414580110c1a05ec034860b0c06014c29f8653075e0ee415c8d33013e354c3d481f903f61e3c690822b021a353204fc0351a2d014e52c81e51a4e2932012ca5300d211f41b38a6314e627e4026822d02ba024c69c8d21004a34c2008c005139a00446bf81e51395004600289cd009a271c00789c9030209b403489cf045a027c008800100a60eb41db811113aa023c6888d4880a7003c0008005139a16f42da86011942043c1d589d50a32014a087c00513ba2724306860113b212f40fe409f800a271c4e48181000a27344e7822d0a7e00444f0402f813e043c079400f805e003c689813f0b8216d41448d5d03b6051c0178a33000a275c4e781150a7e278208ac3b9075e068408a40518c02180c10a402f801e00bc53d86010c06014410a801d19f9014600289d103c6015c0868069147e04fc6b0818314b6344c0d385c10b6a0a3c6ae805114ce14fc54183af0292023c31586dd0c6a09cc0c280f2805f003c68985c10b6a0a3c017805b03c700d430686031ac9069e025804d1425061604e8cfc805f04fc6ae8d13000a27344eb89c9138a01341198069030a09d400889e10a7e273c68a8d7f0cd2085c4e589c1012600bc039836711ad0046034804d000a180430183af0222023c31586dd0c9e00440eb81a7035a08544e74011800a180427785870b2e0ee44ef84f313a9003e00780111466061c1dc8a2d075e0684518833f146d068630085031b11026607d80b6801f003c1d681a114f600445198a6705ba2a0c29f800513a228fc68d80988343003c1d6800f03c60b8400289d700220b745198a6d031636fc4fe81f7011e08040d042e1809e36ea0d0c6290c5a1bb436486570cce35ec0d08d8a840328cc536800513ae06ac6938a5083c70b74007801105c208040f183ad1b5e33fc52441e39466078a100c00f075a0802171c5a105c50aee0a381dc8403004451989fd001e0b74170818b1b7e0aec15e8201076e1804301808f009e1c0429f8a8c84030af4314862d0dda1b2432b8667034208ec10b82011af606ac02d80370a7e295a0d0c18b05de068215dca330c1629bc15d8a6b05c6168c172c1470a0a077215dca33066a0aea171c2f304810b86519800513c236bc4e742dd8776003a15dcd0114d10ae615c8a45012a27aa15cc09b012627da0d0c2e104da05f60a381da822b00144ec89d5067e277a007c011146627f400286011b32003c4e88a7b14ce28fc53f847d022a2a0c6df853f0e0a05f453c8db10cfa1bb4314808f0126346c4f9411594fe28fc1d78a8514f9003e0088a330c06003c5218a6d057a0bcc17888e8801f0044519800f05e606845238a73057a0bc408a41a188fa372451e82f1124d003e6cc8011146627f42da8603075e0ee40d082b905e608ec12082170b2e17c415d800f013628f452382bd08fa23ec15888e48577180c5228a9914de11f415e82f111c9003e04786290dda195c31d800f154a0cfc545400f88fa003c535833f14e9003e15e8d7b001e052a15cc22f13de29cc537847d1509068630684bd0c06013c5358a8b1512290415e84a90dfd050601c8058822b180430188e511ce11f429f8aa6813329f453d860d0c1618044f983a302f60e04030c15d0f75004600286010c06004410a801900c2016c4e340618c060044300821500320014030805b13a1018603286030022180410a8211042e19a46bf818b00c20eac0a3800513ae00144e6804d0131018630180110c0208546bf86690422085c03080650316051c699800513ae02641d685b50b7a146400289cd13c227546508a9a80c3180c0088601042a19a4002860d0b8216d430585bf075e0e8c1dd83b900c228d45168a2b145e271c5138a3113ca04541c0828f141e10d413a84151171018600883b90776182c3068669075e0e8c3018601042a07d400285b50b7e01844e88a7b14fa068453f8a79022a0e0423e8a17086a105449d406180ca01841d786010022180c10882170cd235fc69981410327180c3008215028f006402d4141800a02644eb4115803a17042da85bf050e040c085812f0855026600289cd13b2272c4e08233005e0e0404a80739b0e01ca008c5bd0b6a1804301801100c2061c0c58d9914f6296c5338a83076e14fc28c8a79028213d40a2890280c3018451583bb031d01861dd8d98802317042da8011051e01840c381150132051c53d8a5b1506285c29f82730325) (ReplayFast.packedGroup 6 0x29d6246871e94e71394538c5c3081529be5758af1066a2bb2536c33515b1295619f8a5494d7179421a4a69898e139230ec61d0795188631085ee94cf0c44532c62107d90d0e1a1834f1651298e5318c5506b6315a531c35106a631aa530c33b068e0d146314a5f868a0d041a38c76939717a44e54a5d966e0cdc5984a5b80220b8252ccb3907062aea52bca5706ae0d646354a5798ca0d6c6334a5586722cb2529c4c709cd29462e185b70861145e29b84c709d5144e28b85b70a25293e0c18be2949b29345f3816116f929360b3815b16e51ea61ef848b0f51292e2ba807b074d29262ad8d66948f03ac0994a4594862b0c555815d1581290e5218ab102c22b7a521c16702b62aba520c56b09c928fe5638335158928f61a0833f169128ee2f085f0946f0f641f64a3582362b42518c117157d28ae568811315852896092812102322e4231bc1d70c6e03e2511c5e30be1288610e823a943f15cc0e68a1d914e099250dc4c70a2928661ec8cef095a1a5435645498a92152c2874a17816602a40bc4a15842a09441624a13803600846448408942314143684a0f8372076a506c07d193602020a5c47d0295282e1f283090b9128260548019049a038a365c17b0d96029c0ab471d8c321a92387c71d00da1c3a503c5d30bdd28162b0838694030f7c4ffc5e90b9127f624484bc9157139c272804511550e362a78609071927e62f4842a93ef093c066826893eb15e4262854093e711b42f949f18b8e099236bc48b028d176e2ed84c50dad06762ed81d5033927be1e3866693db270c257446388c61f224f5c3671909279624783a293c3171413249df890a117438f49dd973e05745a949db86ce11fa4ecc3db07dd1a4e318869293af0bb417949d59a4e09aa37bc6f70de9274e3e583ec93a305845bf49cf836e07724e6c03f0101272e07f83df085f10bc1db8430837b06f40df85c89393321422084950d421abc25749c785fe0f7c19149c5814603d232acbef07062fb231ac635094a12ac602463598c212a46014623843e020229ec20f047e0dbe2b182c686db0874101c1b1041905161c0837f16b501c61ab834d17a9004e02080e8800f14fc1188095070201c431186550c6a0db41b78007002614f40a28202938718bc2a940f5809603d24e0c045004526fe26889958bce172249dc0ad021524860c18d2501ed08a61148080923f0b9c128818e8f6f123c3db47fb909e0b5c3fd4903890a22e247dc3ad098123e624488c891ef09c45e544bb891212ea47ac5bb04cd239e242861091cb121420246eb8bc61baa076c0a7029d039e076801701cd236e053815091a3170c27248c98ae6184245cc4c1075a12ea457c54f0c3e164a456c03f072622ae17e8322915314d42fb48a78b8a13aa3e5c6290aa51f262f085f28f77073413447b98c0218423dbc07b02fd1ea618d840a8a871bbc2d985428f4b03fc3c7c5e908691d262f482888e8b139c2de86108e83153c30c85448e63170c27384e5008a0bfc191471f87be101a382c31b09d51c062f480ff05111bfe30186108dfb132416346278c4e154a37dc6af09591be626680228def1a341f746f381ba102a35fc4cd0d7d1bc6243810e8ddb15ac30846eb8a6a17c2372cd670bdd0afe12382be8dbb17bc1f6851b0db70c34272462587b6120a29ec0690c7513e600b81d2833b13e430a853c80df0674312806e8db300fc03f463380961054697867101f100be016804b01261b6401786330c451b660b3806e8da7133c16346cb891205fa364c0ad029d1b16059824b029d1afe26580228cd7159433546bd89ae0452182c48d0c210c0e18283030b911aee243839c8d730c0419146b787be101235ac5b70be11aae12482648d53123c0a346a78ace126a34ec4c909c91a662cb823e8d23167c308468782ea1842342c48b0c2119fe1758251059119f607280ed0152099233dc56d0c211926052810a8c4b18943244679850209e42e446778916101a2cdc59b0c2119be17d83228cdb105407c466b8992126a334c0a502050e661cc808086030c0417f85c88ccf154c31784ac851b0f6c18883ec850b0a142dd828c80e7018c03946638a36330232ec91f124100be0c1802e8caf0d5c65f45438bf6150a2a2c5fb0a8915062fd854088ff17f423f41ff80ce07fa0a5c065029501be031806e86db01a41b64329809e0ca20ebc04d03ad03e602580f881ef012c07b40f3809603ca1b5c06906d50dbe034836e80e3018c03842618b9e09821f9c5cd07e50fc62e683f087df17341f7420380ce080a1b8c06906e1120e2fe8482857f17fc15f43ed8b9a0fb210cc2d30431194e37286ba8c9f1b9434c46458dca19da2a8c6f30aa1190e3798642802b1b7400a463b8dd636a231ac6eb0cf518c633686628c5f1adc35a462d8d6e1a9a315c6b70d3918a635b86908c4f1adc32246198da61b1230ac6d30d79182636986848bf31b4c33c45b38dfa1afa2c5c6fd0d7115f633586868a771bb429d45558df618222a9c6f90c11154637886088a9f1bdc304454d8db616ca29ec6d90b65005630c80148a77185400a40038146012c00144f3891a337a240c5fd090113c62f08cf6893b18042a742c58c060b1224dc6010aa512663008550886718042aa42c78c021532161c603058d063e30182c280230d8c008418b8316063a209c0051a81)))) (q (q (ReplayFast.packedGroup 6 0x146431385e7121a0a5c45842bf9216050c15f86650c5a18944bb45a7876a0ec40fa836307e2146c2d385ad0bf6173c2ab85510e8226844b286e10b52177e22885ee8b5b0aac4ce45a78c4e267c2ab8be68b4b058c039899b0fae07d41b1890902860afc332862d0c4a25ca252c5e1085501ce0b181f506c621240168073108a21cc3cd887710f2050c2ab818b831616942d385450e3a120a0c5c6ef0e821a7c54e407382c600b44248363094a227444685ad00e6131c27581b1042906162da861080e70f6c2e6830d00e61e7c0c587a080e70f6c2e68073030a062e2ab86f50d1a11441f6418587b6212c0a1845116f901ce2e6884d113e050c2ab8c970c4900b66b483b106fa085c10a8019003a06fc0d880eb09d60f3c1da83910726016c11c861105d2069c1928d331b4e06140c9818b005a01ca252c8491ad20ec41b1889d094a16b42ef8531143516b62e68a611141129629a83f1842a06fc0d884e682c707d41b1865d094a0fc40b1887d05b21f0a0b1c5ad0cc20aac3018661113a323c303888d0f46224c1ed844d02c615142d485270d69198645182d90fb516b645082d90fb10fc632e84a5040a07d41b186c70b9e0fc44bb897912e617ec2ab86ef0e82259434f85ad090604fc153829712361d9446343f18d8e197425282ab07e116be153892e8a3b147450343f18b9e07d41b189bd137617ec2ab86f50e821f6c330868d098616b42d780c107e11b1e43e836303ea19742528a8f114628e4301889d191e1b1a36ec5270bdd1b1e450855714c2154437a87411126131c370868d0b5216b422686dc8d870a24309c0ad02a10fc613083f10386184a0b1c3db0d861b1c346862d02c5298e31784b4942b1e8416a885e93931d341f7476585ce285235ac5ef0dc21a2c35081628d131a3412e83ee82c718940b183ee8c4f14c426389c882db189c0b645218a6229a2252c6030c220e44243865d03ea0d8c52a8aed094a173c3b286890a421ad2344c5cf134a26b43e884c50aae298a290c51b0d12155c5f383db17da1f4c2bc852113e92fb62ab85cf0bf60b640608be98aa618a45054be78b9e1f3c4cb82d9158f13143a046898b9e267c3ec844b07b60b6406083ef0d121a7c6428ac719d20aa43c346b58d6a1392290c6c10d9e0f242c644a58bf6228444687a3112621f444b855707b617342bc89f50a42298436186c70d821a3431686cf090611fc2c68163094a0fba576c89d13361f5c4d4897301820f6c560844b07de1a24345869f0d5e321425a8989032e33a43c14a558a62335a505c44b07dd27262ef850e8cc71f24233866291670a8c14988b28ecb25dc3e182d915d91d3606080bf0e35198e183801f0c06178421a8a0b04a2040a32ec3b106c608e41e783b50dfe121c1c885a3043a14d43a684eb0a5e170c2e285b70cc611c432e8b750eca25e44b287c3139225823b2c44b14a9197632e876512552f56151892e8e9b218427585c30b8a16dc331874d1125198e33184350856054423d82c501fe0baa5e5c4a90c392e461f385c88cc710d421580fd08f5195e331865696ff0f6c5bec62519aa0fb25bac2a7135d2956153874f934226d43a7898c945f029414547659246249c496874f864e1254634474d911a1e8c44289c911451c561f381010f1d113e18482fd043a13aa1f5c13507d6113c517871a895704cc2558a910e2a1dac3b189c90ec91c4609984790cba2a443a6871114aa1d3a356c69f0d592dce3cd887510f621c44e4c19913910426084813a96730ad43974b19848a176a576c5570a862b2e2bc896c89ef0c9c27b4ac7931626142ab85790a852b160d884ea958717bc2ea888495830f244dc4abf8266224c227873695530c7c553c1cf09d5216e42d82b111352a3e2e585cd10f51eae16582d90f55298e16c87409243012c49047418bf61d02530c5570a9e18644fa889694ab03042534a2f818206645d44635814e03aa255c11b0ed611043b1444f889e2a42253cba9176e12a45dd43eb886e129c25284ab0c6a0fac5d544a7945e31742538c00909317fc2fd884894970a6c42145438bf6150a51cc5fb113928be1f58bb9094e2e9a365c4890d9528363018a0c939711844e54633832218ca516c3bf151d05ae167816a94530d1c52a418d94c2298a0a5c18d0295289e2478a4a93eb155c4fa4005800a32da385c06500d228bc1d88a2d00ce28a45198a27076a28e42de85b50e151bf62b286fc950b13fc5424aa59892311c19d8b18953b16b4241470b89ea14643854a9b84a20a1a54cc1af03bd2a56264856509cd0426084864902792a4e02080ea94ef0b6416d87e693a329dc4e88be89523289456d81131595048e2ec85d51369046e512811b02462afa547c3410a75295e2f384c70a1d198e52b866294bf0b2410e8cc68caf295c5a18657168d295e52f8a56951b01543c44073812a01ca545c5c906022a26269802286d71cfc39b82970f110bde17b837f06d52a1e16482ec8acf06dc10744d58ace13541bb82c6950b16dc2de85c3037306e40ee4a83807e01f221ec43d088611244b34a81891e05fa53fc48b081529f61ed83ec9387270c25a44b98972184253dc1d309d506b60d68d8280df024c03746718ce20ca253cc3e90b9129de0b3815b16e914ee29d834d06a6319a29dcc5306b2315a0d6c067035a14ea147c5e9051d) (q (ReplayFast.packedGroup 6 0x196e23687fc8b5f0b5c1d88363076a189c05c855b091a05fc035821b0cb616cc1c8c9f513490b0e2fe899a828f051c17e837b028e15c41c886fe857f17f45f44147805a051c161855f13521e442d789731376266c2e783630bfa0f6c37a8c570d1a0afc6748437139116be1d8879106c632fc6458aec828f00b42e78363076226a40a3807306f620ac4cd882f13760b5c3318c568abf157c4dc4147805a26a44dc85af153a123c0a38cd4953b0dec010820f123e2a7266ac36319aa0ec465f855f8abe20ba65fc5cf052e0ab44cd88df0f061e9462b41478c060c1c0a3837a95db170c2e38307198e0dec2b884ea929f179c576482b997e253c2b0882a941b0b9c17942c3805a0aac161831b136f0bf41bd42c387620d8c4d48a0d06f60c1c4cd85cf058632fc4db8cd585ae20ba65fc55d0abe20324dbc5fd197d0b0e2e7894f105626dc16b85610586315a506c9a9141a266a660c3df0585283650689b9105e157c16b85fd0762173c1b18cbf8dde1a7c64289bb0586262265bc4171943193c3514a0d891615c42e184eb07520e9c01e8a0c80e715c40394c978bae237a62bc5fd0aa618b464289889893122c18d840b0ae217142668c05014e0ea462481509807174c37247fd81a610323c8c2d905ae1e42379c603180515be46c84951199129616b87fc8587117c252402d805a315c161856f089f123437f42c38de6315c11c837b003e0b0c2b7844e992b0b5c3ca4c6b85a20b5c40044d38bce134c2e44c578de621dc1bd4bd58b8616e45ea4c498916197401182fd074e311e0b7840a980b083c1644a4b94962182601c25114012f560ec85188dcb172c37246f3805a15b43794b1988d6240a562c1c5104d29ee2b584c70a5e1392533c5d3129929962b586fe949317942e448778ad621da016c02d07520ed42b58a7a940f180c12885e30b9100b6016887d055625e23e9c7d3041d216e2b58c028f9715b4039474187b225f2016c56b00590e3e4608b19129900b63a0802d071e1f2c43b837b00e61f5a3e9c4cd15891f2e016823917aa216a3cbc99b1376254c4d883db08a2299c503402d805a1d061d483b514f500b6016879710ee1d041bd47978dfe122424387ca8e2b21841598736805b0e3c1d8802d10ee0dec1e783b514d21bfc2d1848f0a3617ec2e687970f461f6c3e982d7149100b611c85fb14ca00b438a8959126226844d785590622112c1688be987b6274a38ac02d0bf61c54495894b13260b442ac83db08a22fa238ac02d0e2a1692016c07300591c561ed844d0bf60d8c38a855917d20c441e086898d121a0c1c34be98622274a532c38f07621e8c44688a311260f6c226807310de0ed453488970622299467947ef852e1fba50ac2970fd920d614b87f2871f0e3c41a887706f60f3c1da8a7b113a0aac4dd48958042083a41ac159005a1f2a31ac7f3103a03c4393438f8c6a0b640608159106a00b43a082ab0dfe0e3c1da8a7b0bf617344d08833135e0f6c2ad8be8906b0dec43b81590f9708e41bd801f089e0b0a33fc0bd0e6d18d633f86350dfe0e3c1da8a7b114518d61bd883502b217341da83a90c6a29ec50a463586f621dc437837b003e00841da83a906c60b0c0fa863514f61f2c44a467f82b219fc601802d180a0b6c3f44c058cfe300c0ac802d180a17ec2e683b10dea1b8c37f838f076a168c534851b112e11445034c058ab61fa2601c37b106b08e443b42c382a20b0a33fc1590cfe00b411d467f82b20dec00f815106f60bf418485ed09d619fc52588348cff094452f42c38cfe0b0a482c68d120a0fca5f7c251123e0b9c2f18567050d2fb62f1828697cf13b4273831f0df12df60cd89c296e7179c14545f588ce17842fa4a3b8a6a28ea4e9c5cd13a52bb648f82e70ace2a6a563c03d01091f4e3e987d1089a281a55fc5bb0be12a7614b88de94f714d42d14a698a5e1c442898a571a0d298614b87ea937f0a9c40148778042006c43b499d8ab615643ef438b80da0e2a482c4370bed22c612882e7058921de18482fd14f521ce19184ea90a700f403f483590be0a7c41a48498f1e27e407f847a908b16dc27247cb898e14bc27384e5039e1d9617e80228e2b0a9c4894711898e14bc27346358ab22b1a255c7cb07e50fae2f2850e872b180c12889be805b00b411c86ff090e0e3c1c883950456073c42281c706c60ed41b985a3004614d412c8d27059218d4056871508e21d9438883eb09562dd21f5c47107d521160c782c304b205421f5c3eb16e91d9655f87648e2b0ec438a82ea8cff054433f479b924e3214491476590e62dcc4294741890e1bfa37dc5e50a311bce24586fe8d8f3224202840705fa1ad606580228ccb1cdc15088428cc30ea41d3465d89160c7437942bf8bc233a41d88ced085610b41f38102805b00b4247807b057e34b40ab817a8bbf1a8437d45ad856a1cda0b1c8a11126225c2ab857913ea058c2a145a987a612f22d3c2ad054e1d4a2d2c2a7124d0a9649882a50f11150e1e4852b0b19130e1f28022857f01cc01641638b661b32039c48f0dfd00b60b1802d00e60b2c16c87b080e71e8c167884e805b058c1da8d69076207d41b180730b9e00b42d285fb0b4e0fc428d82bf0fb2155c2a885430e821f0c37085790b521f4c31385df0fb50afe2fd85cf057e155c0c585430e82050c2bc84c3120a) (ReplayFast.packedGroup 6 0x1104224851b0a5111662e386608893170c22c84e9027e331a220c4410e5e112444045299146224c56186e10d422274446886f13d6221222cc22907ae01ac0a380df01a601cc44988a3088211645618529056a1cca22cc7871125110622c84410e591ffe39388a2845312342068479091a102c2e385c307ae103421b807300d613cc09f86ff19b205fc44987ff09d200f411447ff9146146c56187878dc21a8444e888d09023234431472785622182330c4790809189e2b088688bbf095c16245b184ae008c0a68c0484b3116c222876e84af095c12c80228b5f0f2464345a78bfa17ec4cc45a586ce0daa2afc2a31169129633083a485a30b44252451d8dde1a7c6464443894212341c88321063212841ef848d196a117c20380cb0046023e3018257099a1722035c08f00d6062c1ca831b0b610e561ca85590ab6204a1cac82f0ac2254a0c5c55f0ab6155c418406b8b5e173c24686030316110c186831b06320c8428e899b104225144d083950bf60b5c37683c112fe0f541c6843f00d605fc06580d307f610040118777020a13345ed8a0701e2235a28ec5cf0a3a169c2d282d710660e5421f881c8b4b17f418d830d0a9e18242ef843f0b49169e4dd8395087e262228ec31b0b9e147416b882f1066204c1b383950782189a28ec5fd06360c342a785530c1218bc28e85a70bbe16962d2831b072a24fa2efc95910660d9c1e08a048b4f1ffc2ef451d863626ec4a9839507821472221c18b091a180c03985a7128a26841c886ed12fe267c1e3865b0eee110c4cd85fb0b9e208416b89c30336249c5f7829511ad196e246865a8b4f173c24685a7086e101420683df01a61e1c40f82d7103a110c393481f886e10141ef83d7103e115c3b9481f892a110c64c87608f0f262422187828b4f12340a385a705ae20bc419883110260e441e383670c4f0dac40e45a7828e17f42e7848d0a9e154c30c862f0b4e1e1c3ff862706ce207c1c8898b13ea29544c2481f937a26344fa8cdd136a1e244a7829511c51ffe2fe86ef0d3e1bd4327848d092a32141ee848106ce04fc45881791182034c20c87608f0f17f42e7854f0c3212342ef862706ce1e1c1c8898b078e27d445789850a36335a3c3c9bd126226341e38cdd1386066c3c4462792b20e4449f45df8bfa1bbc34f848d092a321424089ed06ce04fc48981790336034c3b045a7937626e44a98391078e14764c484950959062e04787ff03160c6c22a814707aa147416b88311042204c1e3836718e2100412e8bb48a3b0c6c2fd85cf0a3a25144cf83c10a4e22ba28ec5cf0bf6153c304831b061a147441685a51129147618d830d091a180c28e86110b4e1374489893f0de60a6c46045a78bf6173c2a786090b4b0d9c1e083868a3b0f74415418b8ffe207c0a3807303160b5c418882110260f1c1b3836b103a3374156872686d712542ef8c848317207c2fd85cf0dea1b8c0c5899f0a3a265c2d2894f0c4d062e2fd85a7105a22541b3818b0b9e153c30485ed04b612343c383c7071201ac0bf80d3055a0daa44ac93f19ba20d61568760905b17ec2e786ef0d3e125424083dd193204fc14b88b11181169e24685a708160f5c1ef882b054e248a415c5cf092a0a9c64c8912903f123421b844108b2101420683df01a61dca408c2d105ae200a2d3c0d30b4d1ffe4cd82c30b9e20bc16b85530c5e1bd4371807312a6051c4dc83c708aa14742568527136212542f784c713121bcc64b47fd905615642ad8557101d1e6e0258d288f23115c5be46f98782115425646b58d6a15642ad88108d6b20b42b089508cc714c4655465d878231ca324c0d302fd18d640f8561128118c63ff8561121d16c62b5848d0c06334c1d2859b09ca13b42e185c5188e331a2d7c9a9104e156c16b85fb1326173c2468603055626bc37689ad00e6252c2a783670c3227d452a89a48aab0b9c54d4511891a170c26684cb0d6a102a1cac3210632123430183df08be1c7c06586f90bc2008c12b85c8831722c448f813f03ea062a1c8c3df08be101210cc515077214420a3c48d14c9023e1d9825b005a12341d8808f028e0864660807306f60ea4010801b060e0c2417e86c70816281c23686491062208440e8635102612541e38bdc8433051c4198391043220d21c8c9bf1065051e04783b1028e17ec2e7802d06c60b5c2ad8395005a051c04783910ab60b5c2fd85cf06c6153c2aa86ef0c3218c434f85af190a198a2d7c3b1091a00b41b1878713ea16bc1bd801f060e0bf420580d3020616c414a836a8b63233453588dc8b5f180c2b8831b0b5e13ac0e185b1048a098414b80b90f5226322d8c8cd11ba0f7c2f2865d0b611e1e47089bd13160a8466e87868cc72684313c29711ad0e462ad82d7076217ec2e7836307220e5666083b50c4e153c37786190d3e0e544fa8997190a26121cac99f190a262a1c8c2190ab60b5c24685fb0b9e180c1b186110ae20dec1838309072a1bcc2a786ef0c321a7c3cd82a7137a27d44da408f904e00b40a3808f043217ec2e7836305ae156c2a786190cc629541c889ac8cc726bc14b88d88b6332e40e94219923e086444a837a8b5f170c6244219863615c43e9891e811f209c4958ac5135a0a445ba88d90bf60b5c2e7855b0a9e023c10c81f50dde1a7c2aa863106c609442d782c904c204fc2d884831325))) (q (ReplayFast.packedGroup 6 0x255c1e4858d0af22532148c8110a8618c432e84dd0586150c16885cf00d61b343fe85510dde1b3c2d9858f105216443fe83db0bb624b414888dc8bb7173c37785b30bb6091433245db8dde16cc2ed866591c2209446045af8cca20522c7c06b104604fc2c74591928a267c4cb83c70af216422c7c2c30ffa1544367858f133e265c2d788208b1f0b0c3fe85530c5a1544367858f0fc6218c4a685af10251b3632e854305a201ac0c582c30b9e1b341868775133e265c1e4851f115d1dd62e785510d9e1dd422582be8eeb25b440c85af12ed1b363c385710b6213922c7c96d12ee147c2c7465d8a860a3466b8603051a1bb424784dd00d61bac1ca87f1027e1974493829111ad19762e782c30aa618b432e83db10c60e3a32ec8c70522246a26ec54305a20a3426e863199ae0a3226ec4dd0b9e062c16185510d9e26e44d8851f0d9916be28f85ae89bb01ac30186ed091e1bac32e86310522137232ec2c312e6254c4cd831108962fa22a1c811051a14d403987fd0eea17ec298851b05a2173c2a886cf0cba22cc2d78542905324e44b2896d12ee20961b389f48cbb01ac0398775051a14c429a851b05a2173c412813f0cb920962fd87fd0aa618b42a886cf0b1e1f8c2d788688fc7255c431899e8a8720a42bc85428b1f17ec2a886cf12da25dc2bc858e8eeb0a3429a80730ffa146c16885cf0fc51976332828d00d609442f18775180a183c00c8251059230145038567003a0084145865d01fe0fa23f1c2c30aa21b3c366c82f1582321c4dc42d1851a0b445f7829311b1162e2c586cc85a31f8c2e7828d00d60b4403988091256252c4d488270bf615443f886cf135a2094148882311b1209628d83c3190d208e3328251102b331c602885109d11fc62b58535157e208a3f7c57913491f8e035883100e620244d489690fc60b5c41347e3827e173c2a9862d1296218c4c9477590ae0b22310c5d50c423332347c3111999169e26384e8888715ac388428f8ad613b2146c073051a189c035855f051e1a3c2d3886d10f6222c44d83db0885169e146807300d60a3c347855f0b4e1dd414f883c8eeb189c3f1838787b61dd41c347e3853e20da2d3c28d0b4d1f4e02281d28d1f20fc14f8890851b0a3c039828c8d130f6c1b3862588960e1e18883c1070d110e18883c106ce0e1e1f6838708831824347428d80d61104146844305ae20cc16b8a15089a0b5c30383db0c4a20bc18883c106ce1a22312c2d714c1110e22186b50c4a0a4c46a462592b214462258311057d110e221829709bb13742b085590fe1137645e855b0fd5110e14b88d7089a0a5c15f831111810a36035844110120a3416b87ef10490a364d782c309ba173c2a98629052e22ec14688ce888325e414b88c687af0f5c2b0855910290f5e499855b10090a3e035828f0abe01cc2d38a8f07ae1104506844288832a3c1eb85110d46189409f88b10881144654783d70d1a29f450683110a210f5e3138a3904a2180c2a985510c5218b437087d307ae222a3e9c62707b6189415f83ef027e0c3405c8665198e13ac307817887af21941888cf313a60f5c4434627933a189c3f146258c4a21bc3bac3671139169e035887c851f01cc1558a0d00d625e42d386b50b9e094463585530c5226bc4448567051e301400c802106461f4c30789a107b605e405c8a0a851f169c2a9862d0c52094409f82c11106250c49283c106221e44666877512fa03fc14748898d6a173c2d385530c5a0944164813f1342220e312895906ce26ea434c8131042218e1ed8c8c90af1f4c10788518032008419148318bfa17ec4c7482d884e17221ebc3d7103d20ae2d589d29047199466384e6903f131c4ca42c38bf60b0a40ec9930fc2114415f46358c6a15642ad8806901320742ac855b101120764a3856110451f86188894a8b63133426585b08fbf114c1c84787891e15c403b831f09491cbe22a896889bb0a5c22684dc8ccb17142668c048cc3115448b465d81d205e232dc99107b6259a2afc55f1122112c43d455f88aa114443a44dd88a2231221ec2930abd046e08d8a9087231dec225876a828f26ec2ad8832811f051c2258455011d08a612b818e82c7051c22584550ed610f44af414782c611440a3416392b611144b3414788722602047c43f12bd01ae1c88163028e0c64190806b07be178404785b080d7058c18d8603091a051c37683d506420c6403584a11126228422483c908b208a463a83f708022ee42d8801d099a281c0838bdd02261cda22cc48d01a611b420385b913e5051e1c8806b02c60c6c0a388a306320dec22c8cdd091a180c30884dd0de6199222cc8a307aa128444984490cb611641e484ad0d621b8c2938ac28cb7115421f88828a530f041b545118fbe0b4c42844438fc20b4c42b416382c60e4612580df04cd08a622b843f0e59058e0b1822900d612341c886030dda01cc44984490cb6110c1ea85110816037445083c918ba0d4c02e8b408a2311241f0837b0a561166435888911320d9c32e416380d6123411483910c061bb403988930892110c1ea816311420f2463c4449911a125444241638a622274446886f06ce058a114c06b091a08a41ef8cdd0816037c45186650de612341ef840b01ba1442220c86105a61fa2114c48d0452034c22c822901a61234330806b0452034c06f80731146) (q (ReplayFast.packedGroup 6 0xc141534881891a008c065814d02f121a62bf86fc854f08ec2b5803f00f60c8c26582a7044a139a153c4e3054d21960ba813c884315ac2108d710e2120c664e88251061218e2f388079032172207ec47108f603f40618807016d203617d8824854f0a9c40648618ad620a4109425988aa096242bc28b107f02c42e4483d937607e448648318192099a210c421047520be2f48b90905727842734829841a126a412c24d049e008a411c5e90b92109c17487489033094c40c4399807e0e6240ec41f0b9104d607d81348e431c841c84421844a108240cc25500451f8e56e8415166d1b1e0b7813c884301ec36389b70fc6108240ac3650c211f8e246856b0fc51f7e1e084b48843108401f807b1a3615ac19180210fbe20460ee880f94b61842406c7ff0d560aca3efc17504d60a921c8c7df0722115c4b344218ad6108424687e38c2235e400744218ad600fc03d8d1b064600840ee8a5b0c7e184401f807b06460bfc17d8d1b02ea1f8c09e813308e210843d2480b93ee09a41268022901326a4402c94b06ce264a153c2a70ffd1a262ac86888d8f00fc03d88050ad6180426486fd093a18fc45682fd139e081c24680230d8e0ba44fb880908f2285c5008296901327dc14b80fb0509201e0568132900b15ac2cb84e70b7a132c18283228fff1ffc15582a312611fc62f483e704aa17223f7c48d1912008c06584068fdb1fb4397c4510e5d1d3e3a789ae8e2b01ec4f242a781a209aa152c715054e0a9238ac75312620ab443042a7854e1c523d2c47b0f4a11c2330c6611232112c494466188a219823f6c979089626ba3a5c2df0e951f4e3f682af0fa61cda3f6c7d310c1144622585108ea31ddc24a87728e7b1d4414c82af0e791d4645a829d0ea10ace3f5829f116e0acc39f47eb92620a6447147e384d60a5a054c0a9015617223e9c2a305521d4a393c2ab0e4d1ee60ab81768f230f043c8443d8ba6261214bc29708791e5e1da849a8f230c442258c5a8f0f15a43dc4775841213242b486d589360ed424e46cd8ad2180431f44538daa114c366476f876632ba390c45108b61c823b4c45108b61da23b1c45108b61d8a391c44508b61c8a38ec451088a257236dc44512291b564af84470ed51b3621c87708d1b2f4c56a834117a1199608184308cbb17544c5463f89121842152c2a5114518d62dd85f28c630bec19944f78af213da312c46f0be50f6e1ed83dd12bd181e24684068143028431f451d8bf61472302c5e50b92176e2688a888ba3111444045b3862a102a2d8c2ab0fd10a5e5258297054e22da2d7c2c105e510f621e88a28b2317a467a407780ee2a022a1c7ef1359149e4cf84811315137638e854085a30c4462d8c5907022e2a14dc17902f600ec07442918fa61392146c3e5193905c62a184ac828f32846424073856a1df2035c14713360b440a38171051a092c1c7806b0c0626a44b980730b6214b44a987970522125414d898885a3051c0b889ba828f05c4146824b028e0b4415a8d5f0eed0b460a381711341051e0398146833b0f942e4414782e206740a3806b05a2252c4b48367062211445bf813f11620f5e14f88d885a30e540358171051a051c12582d10d120ad46af876c85a30ad46af8760828f01ac4d78979028e1a2403989588537179464f85c8833b01cc035819d12d206744048171135e209c49582d3103906760358171051a0b0c0ce829a857f25ac2978974833b0b0c0ce899b07b60e544a984dd0c4a11f4148419d833a146c0b882c3057e18d44a289a1124e2084188845505a620ac37242bf833a146c0b8828d04960e3c1618603072a112c344891312b2204c16985b10dca17442ea85c9193e24fa0cec06b02e20a34161819d05370f5c49c89791032246c1e085cb05a61e4414d876d19e2231a0cec5cd02e20a34161819d0c6a25144d0892710420f04169829b0f22235c6788776833b01ac0b8828d04960e3c2d7819d0ad604fc161839508961374489881305a616c436d82be833b1ff42e6824b0b5e04fc16182d1128a26844938821133e0f04293819c85a31ff42e684dd122625644ab88130a4e0f240cec2d3115d05c60ce806b05a214d4039817110fa224c3fe8387911a0e1c43741718c06092c1328267198e13840b886108b1f10e4229876e8a2310fc22b876289bb0f6c2e6837d0622112c1f68b7f0c520e541b38553125e0b4c417438f81b6074413442d1833a01ac03982d1112621bc313888d10fa0e1e225838685a3339c122c5f10bee1784239419d833a0b5c122882e85230c441e0844b19c629f2122c19d048a01ac12d82d105ae2064303868905ae20820cec24500d6096c168819d00e625cc4cd83950a210676035825b051a01cc0ce8291058601ac12d828d048a0674511813f071e0a4c463438f8b9e1564377869f0dea218c3468311120a333405f897f19d21dda122c06b04b60a340ce807312a6335c039824485232afc2d742458586288c1ca824505ae204a122c939128a173c1ed838e833b0a3414882d10a6a01cc298851b17de01ac26e860505ae09140ce45438c5e1b52122c7fd105e206434482930fd906762e78805101a1fac407880710160f6c12284c50af2067226ec06b00e614d4298851b0ffa2fbc2e782c30aa21b3c26e8543078f0f1c2c9454392ee112c4bb8311057e0a4c46944dd92a6) (ReplayFast.packedGroup 6 0x22ee54286d109d5221e2b28886916b029408348b381fe04ea257c495095d22b60ec81d29137209401180c504cd2266268832f0a291c8612487210cc1225606f8ce0821f1804087488b99121012444c0450ec906fe108820d037e0b1a336c1910cd9221e264849c89fb075427e46758d1619d2441c1430901220619d8c5e90ef17142db828a90e715cc53884ea8a7b158c29e48658aea2aa2382c5710e091da62b9876890c3178c31243a1809632f21cfc3a10c1e0e7a41ec04319960392418c043064520be167855090130854115472b856a0aac3954803893a324c28c4339831a2cbc19c8b46885f040421747e982020a2a3e5c819105d160e07d828a87d70cc42c183ea8f73132c18c84e48f2313b427384cb0645142e28585c88ed313340e384e68e8f010c07447439092171c33045df899a07f20a6c023029a177a39ec3e5061506762f4819c887b030c04c4123824610f2039c05d06c9001600280730e7a1d0c3f58cf1055e1e223a1c73d000a24c23a0c1d110611cf6158800500e60ad414f875319e222da390c1af0b211c46158891c8db7114436d45ad8bfe17ec484459b8bfa17fc47e455f86320f84205453d8afe12721bec5e5172107f62b581fc8523180437641e791561bf2039c7ff000b00142b58073036712242264073800a01cc2b5848d089901ce002856b00e611320bac1b1042505be2e281b3052101ce11c87ed0a7a123c30681e7000a05d41be82f30abe166c13185ad01fa072423d856b00e61cc440f81dd03a2017423d871080e7138c2d08073056a05ba388c52d168e16be0f58c3e8b5b14f44eb459b99c20bb22afc36d0ad6132424d849d0b2e22aa1becd5f01a2093c3dc41758a7a123c0f384f90abe004c06781d31b0a00840ba837b064603f41be890112d2209c40489a90fc207e4622455f83ce13e429e80050f7113e600e84f88a7b08e403581e70a7a157c2c086fc8abf33940648379193914f603581e7000a05d46c280410b5e05da0f3c0050ad6079c226c611073335dc0bd438f855616b20f3c1e7060f32ec35589d684470dec26582fd09d5079e247800504720bcc18381e7044603f41be83878556224a1bec395070d0c1e247856b00d613240ba84eb09ce082c16085970a7a05dc43b804310e50a9e16682cb0fd103f64bc80fd135d088e2b584c9105207f600c802110e5079e2b5885b10ee13240ba8873003208320bac4c90ad605ce2c0849c800b15ac002817502e6122431f81e70b8200f40e68d5f0e7a27f4651849f08ed05d62b5848d01be18442df85c108160e3c134831b039a02020b9c173000a346c0ba81c9039a00f42b581fd0c2218042e081f70426357c100847b06ca0e44390876903f2049c3a3844d0e8507f6247808082eb00140ba81e78ad618442e0826482eb05d41354173800a15ac12586ff02ea099a0b7c76d0f221d82002c16f000a1f2c11c89cd0e8103f64dd89590d122682002c0fd000a05bc2b5848d0c2216f4275803f0e0a2182002c16f0ad603f424686111a36088c1008067007a16240fb823903a602040d7830706fa07f452d8187009a08b41d4800503020c940888bca81fb05bc68d856b107a03f4244848f02e608e417989cd010213ac2768019003617142648a8504260dec401886503ce157c155839083cf0a9c2cd81e718310a9e1ca82a7070f0aac1c3887c81fb15ac41e871102de346c2c486110c0216f427584e7007e22b400782e100d203f425182390e7a0204108859714b60c94088837d040210440ee8ddb04620c1c0f18d3d0096187207ec8ad001e16d42df8d1b01fa0d940478a5b1bb610ba07ec8ad05c201a42e086010b7e11c423d80fd081e043467e81f70472061c0bc83990422165c0c0812d0222080420881e30462271241ec16f007a20f42478860907b00f40b78d1b0ad6184441e823903a61cf40d789fd0766296a41ec16f007a20f4430c239010120f60b7856b0c2200f468d807b03a600740d78307107a0d9404782f30b820a6c2c88650907b1704238847b0b22208e32882f2900711c423d8591150d079e58d81e7184507fe29f81fe860f00740ab42a790121df402a8b3a82df0a9c183848d02de037c20583e38b8e099a0b7c307054e15ac1f1874100ea0a5c0b784eb09961334440416f84a201d42468223038e0b240b786879912102a210c10505150f8e18382a501a60c1c24682a708160f8c0ab8178860f15ac18386030ffe092c3438266851b1084417828c8e83180c2b5863f00d61324275803d03a633240b98610860f0a9c68d856b0e820c1c3ff863f0b820e3c39e8275064a27f41db874f866a0b72117c5cf151d028611780a08e7b0f4c0404307860e0a9c2b587ff143a00f4418466183ba1642050c2bd0141166e41e8832893713242b5849b036220a2210c24913fd0c1e0108741003615ac15384cb09d6074c2728a7b0e9e0c1c04086610b360ac4210873c8b3733c41588390860f008400d81d31a360c1c04044219abe170464d43078586146c2108861060e33c412484a108f60d944114421925e200c49888e9125a156c1668c02860f123c4308cf108f60d942cd839d07620c1c4fc82b108411d3e3a0801b0e9e0202430c2b10fd51d3e265802106ee21843534741854e287c3ff433986722cd21edc3db0e82258a210c4a10e9d0a9e2b584210c06))))) (q (q (q (ReplayFast.packedGroup 6 0x2d92006ca8f00170eb45b04009803a00245aa802900122d54005808d169a06440168b5d082a022c5a780b50166005404e801d13c619b431c867301ea34fc0338069001a2d5c5af8329058213bc6b481df0a9609fc2e440f5803a095a005c00916aa00745ac800b01ea095e14184ef03b903d65ac802d16ba02740468b4d001619b431c867300122d540c8841501162d3c0598015003a34fc006832909de077c3a487028013095c0168b5d01ea2da427a808d169a064420a8015013a0a0c0048d3e81eb08dc07a8b50846f01a41da8b5e81eb08dc0468b4d032200b45ae8415002a027408b80f48117022c5b4802d16ba0ebc058c05316c1022e0168b5d01162d5427a808d169a02c41398282816302345a6808b16aa09cc0168b5d011a2d340c4801500ca012c6b1861b01162d5427a809d0742075c0d48b5300aa02c2141c02d16ba02345a6809d151e2d841d683a916ca18cc5af408b8116007414181db04da02345a6818900ca005404e82b78ce20e82141c4ef005a2d740468b4d013a00745478b61075a0ea40ed8b6516be09b43194257811a09cc5a6402d84ae02345a6828304ae09b4016428384e62d5212bc3b716ca02345a6819107562d84547809d002a0ec45af80690742043400b80571501002e046800a846f2a3c1d78b60811b0234119cb55029707940f58b530163349c555408d816202bc4f1802d050603ec2e4801700ae29ac55540898a1214342e4402d803a076a00ac08916d200b42c28015011700740ee4089805a005400e8577046e08c45ac8b570112076c0ee86d30ac615a44ae82e70419022600a801d03b600b41188b570a9608dc5ac857701122d7400a801d04fe0774287808b01ee2aaa045c3a914e1022604483b116bd02261b1808907722da2044c02d0aee1bf2016c015003a076c00a808916d208c45ab8d69046e2d641608b4f056e02740168b5d076e0ec45b28b5f029618f46918a6516a100b600f8017002a02245b4823116ae35a412b823716b20b9c2b3821d04d2022c5af802d0481022e00f8017002a02245b4823116ae35a412b823716b20b0413e80b707ce00746448b4d04da2d3c2b38221013a0d8c0458b6509420eb46578b61066a332c5ad408b88fa1054319857b12f502261d783b916c22d74029c341149a2aaa015c5070a1500565aa82e516c208b45ab823316b208d45b48089013a00744f183bb16ca005417682e9042a09b412a8b5105de151c254885705021e045a64015846a2da41da8b5f07722d7417c83bb16ca0b945b0822d16ae08cc5ac808d0116027400f8017056e095c1608b4f08fa052c31e864100a60dc417b853916b6297c5a981a9002a00ac6808aaa85cb08d41d78b6885c7094c5ea84d282fb0d045ae40f780b603dc5258b5481ef349c5a9817d05ca0b8c5ae80f7169907fe11881fe83d307a46938b52951f026c5a84a898036015a540c119155519c608b8b508c6f07cc55545a783ba00de02d80370072169a171c27d0c6e0b8c5b046379a022d6c15d8505066a2d7217ac6d104e307bc5a940f796a2045c0c181e516aa34040be805b16b609b400c82f503ba13bc5268b61075a2d9420a867101ed002e1388b4c801300240058636907f02bc41f4a7186822d82525c03714952996136827d14ca2d32535c1f3150a2d9a4e0c3011381293619a8a4c805b08241d9802c94cb045c0014a6193c61842526cd0116b5292e0f28b52949315cc28b4a3994722cbc1a08c5a94730cd419d8b3e87230e44228845b08aa1d9a51ac26519c201040724423884610742e4474b8e7e1d2c3a9412982522bcc08c8bc2825304a451a491992321ecc060885e946319fc3b6438390321d220a2c145175d07f60fe8bb507062d820fec38506fe2d7a0ddc1bb03f928ae07f8470944b010c0754a17939e1b44115474d8e9a305c0f98af88e9b07bc0f88b148cff1d3433f87a291ab289446a8a2a942b0d0419a8b3093a311bc23384a0923b0f7c524443b87b210ec1f7453b8ad6239a26ec9d1123911fe1b3855909ba11fa1a3c51b068e14ea4eec9dd172905865bb8be102c22e7a505c16116f124565268914940b2c1c29f8b1693ff15c45f349f58ae213924f6c48b063629c438249eb8ae60c8455349e58412278603f822a93b713340e38704939b273c542849c9393183c2d149c58a320ec416349bf8412247a019c033027926763e080bf0f411d463a8877c9333146450782770b9126561268264931f15cc273497d89160c6c20247cb8f96008a4bac3bb07661b4a27bc51f09ed0126024804b009e2b5a4b6c18903022b424b5c5e901fe10c24b1c5d5092a33424afc48902a100ce019808092bb088411e495193be121422e894f808610124a3c3dd13b5250607f81388a7b133c29e492f8ae213b2496c48d08151aee1e986ba925715fc369492982ce056c5b64925924a05840ad8b7a924b2dc40b38be4922b24545ae491392262d5248ecb63173a05745d44915974a05745cd4913972e05745d0490f8526238a093c117024a049c56d470d8e320aac38649059a32061a474c52d0dc9235608f8a251461234e18c8022919f019c0328b6e81e7060c07947818306045c079c78101e506de0db81da917b02b4082419b806a330a0ccc2490082099a0cac19512561d4c0cb87b4832b06643e881950ef906660cd81990e35) (q (ReplayFast.packedGroup 6 0x140c0f041478b9a12aa09fcb2d07022caa058c019003a0392042c0ab0985015e35f81cd01190156245815f02ca0154058805706ce268422f897e80af122c0af805501620a1c1fe83ff090a02144c689af08c20f044d78789032e015c4d78789032e2a3402f8aee80af0ec41bd83a9003e006c5d38c011812054403f80570676290a042c1650916057c02a80b10ab20a1c16183ff090a10dc236845f0ee6260c0cb83c1027e33840428884827f1dcc466813f052a221209fc26704d6093c0838d4d11a902c64ac845f127d01560af828707fe122c242843700aa25144ac894b07ba11b424a8761032e02c446084190c9e1ac425740b18ec23384154886e810b173c16c89c280ab12140af816502d6051c14384370c1a122c1fa840f021a11e402a8993032e0f042ac82c307fe0adc04289c30b9e33844464085886e1834242848b07ea0a1c0b2816b02be051c207810d08f201541ff88d7035a04fc47e88d7132e122c0588169039207444108213010a2a6403681f903aa2e020d6c8d707fe0a54672888c827f0a544464055821a156420782c306ce0f741508495092e269426283270bb20154241813f028624040d688d901e2106c34b862b0d8215140fa82c90486092c2a685cf112506b62f182511162281c0ca8227180e03be181833280ab176419384c50e121c1c2ac86a30d4a191432786530c32106c2a0854501de08c402a852506be0d8427d830f06260f140d642a187ba251c35186a10c9e1abc67789a50782065c2594147886e0a84160846d134226d41b3849507ba051c67742c1881e1ddc3a8877f07ba251c6508cee82d705940af83fd090a183c21b816b054214841e085a513410a864d7846d0ef905ae207810d0a4211e20b2c15f050e0ff424584850c1e10dc4d48953133626ec236845f0f0626241e08197092a0f7425986b10c9e33bc29089b082bf0a1c16183f507fe122c242860d086e172c0af89a912a6266c1728783032e059435786b10c861b8c1508cf311be26c41608909105e05ac1ca80bb02d22272172c99b0916254c24289a907fa10dc23089890782175424a896319f6148c4dc8a7b13610b06128881e82cb10dc3ef415f850e057c24582c30582183c24283ff07fa20140b2876105420ab417288c082cb251421b8461094224fc2ea849507ba05944b185ef0dc21b7c37486a10d2a18bc2408417095e056c19a8bb0858310dc2ac836705821ddc230897f0baa23a416c82cf111a336c47e42c186ce0ffc160415f82be0a1a160c2ad111a0a8467088d682bf0b0c1fe83ff09161214307843702be25144a582c10aae0e544ab816914f605944378a670bde1b843508c85127e118441a42c187fa0ffc21b82c085cb338443742c1891625142e5860f02ca0b042a986e50c5a16ac2eb85d514ce120c460893f098e050c37988ee8583122c16c82db10de05a440941658a36148c27284c71299057e2e582c307fa0ffc21b855902ca0f040af82b71386153c37a8553032e1824371862d0eee0e24679846102ba265c4bf8a7b0baa1b7429342b785b20b6c4468169104105962428165078626b42ac8a7b134a174c29182b7104e05a444982d90dc90ade2e982db0dc905962ac848502ca0e240368827070e05a60e680b082cb172c304854f05b2224c67083d682bf0b0c21b83c10a5a15642e5815f071205942d585ef0dca1ba40b48a6282cb15640b289c302ba14720b2c16902ca12d43568c8c82bf15642e586830d021824371869f0d66153c2f784b502be16ac64642878fae0a1c3ed848509161efc3e783670fa210dc1e0836b0f8e118415a871a850f122c3df87cf06ce12143e8843708be14a43e340b18c1e02c44538268850707b43a642718e9a07ac0f28b0484af16d4652423780420832119c6bf09d108262b482090455089e184837a844315b464740ad85ce22c4056828883d3158c495853d076215220ebc4e90b8a09a20e5c31d14fd06660cc86aa83531344197850e832309242c8417d8492131c146844282db12142604119803e006c071411382262e4c0908ad88227044c08c8ac8829712544c5412985561cca093ca39069a2cd207bc5e3144633b45f68289150a207445e40f593ce27a40b640b5824e04a2059c3df12f902c618c83210806202a046c57309d5022e06187b680a7072c0708268805b15d438a40298b8a16dc1434015872626da006c7970b0d002600a8aab00522d9c004814b16aa141417a400996ba00a45b3802d0012365c05840098466022c11c860f00522d9c50b850300a62d840068009036e341c1154009802a2aac307800903b20cec5ad839707aa257c45884e31011022e0148b67047e0054555814b16aa09c401bc52f0da100b60148b67002a2aac0168699047e16740f781eb16a62d5453486d0805b00545558a61044e09c2014c637002b03dc01b80f716ce07a415d8b54801b133c1d4823f0da60884219400b899213aa004c00916ca00340468b4d016602345a6800b16aa09cc0468b4d002a02740148b69046e0ada014c00b16aa00245b2802d16ba02345a6804b002a027427a80291a6a0e846a3810d03ae06a41d68b5316c20d046a68aaa805300245b2806907662d7a005c00b1556022c5a780b5003e005c00e89e303b6077443184ff0b4d002e014800a8167060c5a84029805a05f2005c0090016) (ReplayFast.packedGroup 6 0x11ec33246df8786219a291c5230632036a2acc6df049632ec6728c0503a21562338c319104916a65138765005914761e4851c80af1c1433889ec80a727dc02b808d0b8a014a0ddc5bb0b5106be0d781ba85af1a8c4ff42cd859a0b5a2a3c6010de1142e1e9854685ff0bfc28543998c1a0e62351c4cb0d4502be13c80ae83370f840cd47158c160144115470f849228d2384ca7b14911c1e2b489e489ef176427b40db8e82036a33ec0430cf9037e06f8a748e07131c48e46e38bca171437188248e0317142dd85c706161bde1da85188deb172418083fb10611b8e19785188d4b0ec42ffc3b30869072e2e3819b049a163c0e588248bf717fc2fd86a513f61eb403688ea8d0301ac340884b059a1f9236fc1c904d102061128080859f0b3c3c582cd0f3118d62b886348dbb244c4948a0b17c502fe05f873e81db03b413342a7854e1fea369c09b0c39036e132826b01b6209222fc2b108bd1b0e387873a84d3093413442cf85b60b3c3ee42b7856e242a360c4c70d291aee18c824d0b1d0d1e1a38a2916520d2c5994693904a163c133446188c21a4c16d879e8d5b168c289c3ab0a25098616c826085af0b6c16b87988433131c28d84e50432076432246a58bfe17ec3fa46a3862e27d2255c0a901c9125e24b889c8837106c2ae84aa8d3b131c10c46338c661aaa0dcc5c503711a5e1f3842e8c8b0c643224695863627d2349c25b05ae1182341c4cb07c2333a340c2d70596118403587f68cff0034443467584fa04ca338c4cb099a163a336c9f504be194e2db85c50b7a170c2a081b882530ad40944645898e0c842d94643820206e2320c1dd005104d615588968187030c09a413986ca02a409c442f8bd210ba31ec67905e518b62e2862c8c4f0aac313463b8a361afc4e08a408c6f35340a084ec8c6b0c6c468897c8c5b16dc3164633993a132c0fa462d86c20a2a315c1610b21026668c80988c3722f4142449987be10d20dfc1bf0931186609b86099aea04ea0b6c46b02d9175e0998d0108150ab63a882ad00d1101e2e4860d080d16ce64488628b53171c13d84348b1f03842c74315891616a42038405062a105a2d4c48b07c2322420b831d08190a2612882890589169e4a784068b4b094417386c31161019e51a80b10202019a10dc5610435163e06680228b0709542c143ef844a1b2a1ecc389084109861ec80c104c20fba2bdc3e50c09156605380e48867117421944bb80f6123c0bd42f785ee12ea07ac06d01e91536687813286ff0364670413f827e29641bf8385157109a60588268851322f4144454b846218ea2a4c4cf1005151e2b68ca68a8b0c5467c4541814a041229ec83f020904fe09f8ab48a730cec61644f7898a13da0d2c1cd0ae620aa0cfc1ef03d63052043c1a5010e067a294c4910c21148e06f83e31259148608b8aea8a3b155c2bc858c88c31e4c16c87e4882b10545a1888118cd112606c826b0892338466c8461015e145669381328a2330940f58b1c8a1f17142dd85c10b8e283c28a444981b209ac66c85c708120114127844911a510565168415166d11261268cd884bf15c418d848b14e5058626681af09cd01be03789dc82b7097c034406f82c2059c0ad8b6a80d31124449402f97be303c5c7802f17790196032879a806300c40ae806e80cf17a42188a510b7e171c0ce406380ce018c0348b888a1b2e345db802f181506760ce87ca81e7183c25e40a3814603ca08ec11d001d142e1fd8cb088ff13142bc847e8a0f2a4c51284ea89fb0b3c16587a089eb17fc48644d78fc62d22269c4d3030206245e044d3949e2efa268c96d15be060c56742078ad2135c103849c85bf0b7c3d8447d88fa32b2261c2cb0f1905de0618176896b343c0bb43a3890e0f4c1cec3a315060e72259c597110d0d7621c8ccd0cea0d72257c255013112ae4b785591269125e2ab855910d502ee33f8a310f8602ec43e4483803e006c0754481820202da23ec3b714a1117e14f88b688a7213c3d880c111e50b7e16f87b4889f332c512443387be239205ec433133a02f405d887a88671dac38c80c10e690b7e16f87a6883724cc2ab893484c31a4c13040af815e042a20cc7ab0f3a1eac1678846882f031c06b802280ab123402a40ad84aa02b220ac33f14290c26242830884af121c12b43fd843e08fa0d4c5e50351066e24585b2825704ac0cd43f58ada1aea1ebc12b0cd10f162f28898824717b409143a18aca1a721cac063119d0e4e1ef89508713095442b43818ac620a214ac29508a50d1612984d2867b0ec41d583a2866f01046754127824e28e41a2833d066e2cb2093c12707020d441a48b328703314c1ab8b28824f049c62a43718b6e17142de80ee86d715cc22743138a4a0c4a1b0c1dd0da21334273435f898e0eec28741c183b20702189c5dd064e13f2187c5cd0ded0c26234840685ef122447d42f5898e1c12172c4870b510b2629281d51869049e0938c64858314c451142b7933e050c3ec42a1936a26f42bc89ba84370b6c0368c9104350a562228762851b14442c78767088e256a143c4f915250a0e21880a50cc903a60218401199603a2138c2470596098207bc60304a20b9c07b88b0837306e414542278ad6139a109c63504c907d6124828c835b0b9c128870080171594005416b8e421aaa0b2c28304e1057e2ca861082a3))) (q (ReplayFast.packedGroup 6 0x1c2b180610b320ee404b84770cad025e07682450be2080c2a385b701350186109804d0126001c2b186010b460394443836d19ca283468380610bd6132404b83a081cb091425c85f6809b024c02682690426001c2b1823904ca32ec2cb820d01c901360498213000e158c2cb804d19ca099c1b680e58b8a1272026c6010082039429a852f09b6013405380a906da22c42f540938426024c04880c501aa001c2b185810d7a1d040f341b1969207ac6204093800e084c0d8826504d632ec127824d01aa158c11c8597041a024a0d8c563012201040628597012606c444d83790df9089e54a800684271ec410980070cfa002a109c7b1000e2a5400382130f620994126826b01aa093c00587650a6e161437e42138f6209ac06a8265049a093c00386010426159400580230c220c5c248411583ca2c4a076cce5048a151c41e83a0815f0ec428086fc814729b456b400d81260454006409b915619aa049c6bd093901360e68699110d001e3ef804d000e024a04acc6318b60d645974007800e013404a87de812f010c25540958cfa167450e404d800e35340268ce100c733944eb404d8fbe001c020823905e6039400f85590ad6013403182ed144611dc1e88cb3097d018e3ef80070082098c072801f009a02ac2398245012a025c19986570bd6018a04bc7df04c6001c02080e5003e02ac02680951a0e11cc2b586ad07720ebc32b40958fbe001c239828d06ca207c1998653148220f41e78656809b168427185350a5e11dc1998126800f204c00387df009a024e13285c5044d01360268091815e0bca026c263018a010400387df04720bcc662804d0bee04ec084827d0122023c3c185f7011e024c4e484c081271c741d4851081230a041b285af039218ea031c5f7011e0d943488339072e1ae2030c5990a2501363ef8d3b05e608e466280610426031409680930b2a01341ca83b9000e0244032810d068e1fd452d806281271f7c0308007018a08e41798091012601962cf84b90752296a031c611096e018c3f28064812715ac2d1409184c6010468386d104fe15ac53d87f5074635ac35c406180c211c2031c7e300c5018646d806080cb07b4585833f161d018e58a8b1d15ee2af456e84d7045a024c139892080c31f7c0038a2305e608e46628263150d001e4098006804f009c588404983d607945804007860e001c6708267049e207201bc5c909960cda003c7df09c6031401b85a10b2e167441380490136042c003804d827620a42384007904e1f7c2cb85a1006e08e42718049076234ec662858905de001a013cc2f069a30e2003c063021a04ec23884a3000e01340f584d1046a04fc0138ab115e2025430e4027846a13440268063004e09cc3698ad8804f018c0324007873e134c0038027082a2ba45598ae1027e0182013c39f0f56009c04880970c9a15f41e5829f02ba1f543e087bd0f9a0c441b38c2a813734ec1d88a5b04c6031402087df047233142c4891f01da026c179828106061fdc6588cb8813709b41d88063021a0bbc09d84710946001c0f58065809a134411a809b10562b4456f8af1012a019204dc4d115622abc5568abb01360192003c00715d22acc5698ae10126028a003c4d30f56001c013cbfb069a2ff2003c091004e025c325864d1a4615f41e5800302ba2f145e48bcd000e2f1a1e5cbf10caa0f2a024c7df09c6031401b8d3b0b42165c2ce8827021a049c238812d009220a668c895f0c21012629c84a3009208e466282ef072a20a426887a1046a29bc415c0931a1908d61168235163d20a60f58538904f14d43ef4803900609cc1378bce900723dc61347bb9a4e200a38ec71d130e10e44b845398a721eea2d7c5af168d208629881dc903b042c28a48139a4e09ac06a805a8ff709ac06a8265049a1fea2d7c27d0b5d202e3a083d4900b2d1463a834d18c1200e6ba826a8ff71cec18b889a8fef09243cdc30300451446288879a8feb0724444479b8f3607b420a47e583e61f8e0f58c35068230ea288c1f303d61444621853f186d1f7e3d883068fbb1aac65d82ec8f9f32ec4eb47cb95fa2bfc19a8afa8f772c3c584833516151ed600181e2815f099c05781328f63073411f47ad83d614e629c834d068230a229cc53918611eae5c2834d17051e8655a8abb066a2ada20aca051619025e04b81a2868f0d1c20a45218a421a323cfc34d06762f5a3cec043008a09aa3cdcb3d163a14fc5a54799879205c23cbc18d14b91dc61a08c7c8e9f0c943a7827488af1e5c22b843f0ee11e5e3bd844713011e4e68f8d4d04d51e3668381db04ca2824135478b8af226120a5c14b1359065e3c489af032e1f6a3c1c3bb075e12fa109c86108de084c69381088297052c4cf45938a32266468389f082e305c42c94781877626623bfc26504ce010465445098a120a2a3bec249039204b40ee828a8eef0cec5fb477389c61aec1324053943e1004029467d8cfa09aa3b5c3c306220d723b1c4ff03b91d86188832706b91a1e35f8819140100f64f6831b091615c4252803d0d0e276c03e474d93da1c1406380d70d7d111622288728d8b03640e54445839e1a1a076c6c501d90c56228844510e105a64ed831480a705a40e680530f76157c19088248e831a8c64e82d68e7715c428b892e8e6b11143ab4733888a1c5a0e5c1cb04cd1c6628b84ec8de3) (q (ReplayFast.packedGroup 6 0x15c42f085f1143a136c0db85c8806f001c01b819919c21aac02685e904921c841818338809b00dc12481990d5608cc003403780a6009c1d8803704d6099c69d828d07560e7a01bc0370472009c2b680531a1201341d583b1073e138c122404d806e014c013856d04ca171414684ea806f014c01380370f6214dc13285c5051a27d201bc053000e0cbc1138053009a009c00380630bca00da031c265051a1cea029c063009a014c01387cf00ce16dc04480070f9e01040e4889b062e0dcc39e408984c6001c0af82f305da0ecc1484067809a001c3e7803784c6327c01b85c9018a029423d847c80a71ec40298537004e0994127874080af31bc3b88b4a80a7001c2f2804d00ae019c13382650082341c029801d036a363c0c14067800e179428785c505e6165c2c94057800e0134013805700ce099c02081c900a5019e013804d00ae093c64e850f09c6341c3804057800e179413285c7049e1fec37840538bca098c0428605018a11ec141404d804e072c013804d091619ec29b80cd0e810136003805706821ea2013c007004e1aac6708199049217a40268ce909e2288c255877f051613fc368404d800e009c2f4824903323384355805300ce013439083b708f612ac3bf8cac809b001c02683d5004e33840cc805300ce09242f480ed0322022420e8505012903b612484ab0efe1422033c2491402033435f4053809a0f5401386ab000e019c3908ce10a6e014a033c007004e17a4124819919c201341ea806708921ae41a38027000e06643558ce100ce1124076406780ce0924381417d82fa07bc0f58c10804f009c3e780070bc217c427880ed89c214a2032c0650f5a03b2126c4910f0d024619b843480a70d1c1348656804f009c02687b10a6e0242013c053000e1794013826b04ce171c127824d067e0d0c287813d000e1094099434384d6099c0038d0703a2073434c86e2809329140f586dc804f001c26380270082098c0e48234804f001c2f282650b8e283c029804d004e0354024832f10490126003804d00a6179413285c7141e009c26380490a310cee6418955078226aa0becaff03ca2c3a051c55d0f31012613285c7098e0cec179402787aa11ec1c8883d0092009a048c26502ca09340ed4053809a014c29b809104d6099c127817c812301340298537000e038406686bf0122098c35d80a2812314dc1ef83d504ca327418c8ccf08460d1a029c4490f1a014c133826b000e11240e8809080a7001c02680530683098c381405384ca09340038053065e163a029c0cd000e179422483df0cca014c11f433f800e11ec332832f03a2008a19dc5e5077608b419bc12d08550246412824f020602420becc9d0f72183c2af404d809a28ec003404d800e01343558ce1033209242f4833702fa0ce623d877f08fa12aa0bec17d02d5019e124847b00cd0cde2f4824906070f7c0668036844f09ac133824f1939060e2f285db0a31057e23d877f085901360c1804d000e11241ef82f305da1f741258ce50082033433480370b6e057c195869311b633220afc22705220ef421683ff02bd0a461dd88db06de297a113c3b3044d0a363ce880c844f0a34216404d844e001c17982ed19ca01342248490809b19a414883ff08f5009e026802685230eac1d6842c851b0ffc376418389221bb20c0c1810306061c68981e281bf037c1c8836484ff12243488273893e27f2134c401107909161dc85a3047d089e34883d4812b195c3378227012a0d6c1a783551659063619c818d06861e5a030c24500c20cec1a68c50848b313c5908341189908ce0e484c70469002648a8a4506762494004823302ba2e6211ac37d0af6008a0feca3f159105160fe8145175908ce5d1833b174908b62f287810869089e04a822706a20d245a1422796620d5c62f41e7869a1dda0ebc331077902462dd86e3065e0eec24c4007800e275404840078122001c0688d1e812302443ef407197b601c456d41b78496275a04ac095036e0d2c1a68b46836f2cfc1a98c768123001c04881b70ad614d429185f1048a16d431f41b7800a001a048c0d1012105462bf85488147075c070823280c32c8c19a8b24800f001c224879300c1025e04b877907861d62030c0a300c22a5413580070ee6002a051c061000e1ec414880a3008a100c3388266814701841d087b1000e01842d080a3089218042b188e708f2049c072c3b107721bf2051c5350f61026e0db8151110d019605185390f5a09cc36187a080c30c1c00380e500c2026c003848500ca23942df86ec80cb026c030800703ce0192051c68d0f3e028a032cd0700ca12143768275064a004419a841283cf001c67080cd03ce001c67080cd0492026c030848508921bb453d85b504271b4421041e786323272076ca6f01da1482030c061060d041629c87ad03ca1f2a076c1170145018600380e500c2001c22481e708f203b2030c1e709c6026c2d08007089211e403080cd0126128408280b50ea220120f3c09b1152026c00381e70be216ec2db8267080229020f3c535013503b603080e103921a0c34940e5808a072418c8692813708fc00381cd0ae609941268cbb1012099413580e10b8a1c1403f409787820f243ae409384b2115a030c3e3081101360268b0f06a230b2026c35706922c22003c0070f26204c003c04d044e084c11c804d0126) (ReplayFast.packedGroup 6 0x125a028c5ed008e00140b082c904da010c0a785730e3234044288ccb002a0f54301825105ce26dc02884c70bce294c0e58a9b04c6140c0eb40518ae61c6442881dd0a6e00a6014898e802b15cc10b84890c7e1d1437f81fb0732014400a8201001e0b8452d81ab19fa06846ed829b030e10440f1810d03fe1964001414f8bda011c056c005047d011e02182c9008e131c056808d0db234040a781bd8ae608ac263808d0bce27ac18c8205101235a41118a5b068206f20a7c0ad0ae6011c263808d0db208ac164804310a2283410a40ad808e110c11f409f81fe08242328608808f010c16485ed008e027c2b982390e3214dc36c8321131e1da411585b7042a02b435f409f86ae05841648043008e14b40a789cb013d053e173891f1162159c127404780860b242f680470ae608e41a685370456285c4c783f10b6e1552023c161071e011c0b0820f059a010c29685cb0b5a053c3fe86e50a9e174c533861f134a0f1c4d9414f841e010c1198161059214b42b585df09d61714330809f824616b416686270dc9011e11f8233041e020c02182c90ad6177c14784eb03ba16842e285b709960cfc2c1828b0666053c1bd809f025a04bc023409f86b2137404f812686b31efc16887c2846708cc1abc161071d08ce1198161089e0b242f682cf9a0209ce09e8a2b026508ce186823300861ff41078161059a020c29685ed04e508ce4288161089e34040ee816100860b244db8a5b071e0bcc104813304f20a0411984d902c909ce29b85fb06a9083e02182c90bda247c1078851099a09ca102c603040a16ca166c2cf059a0b6426143558b96154c37286290b560fb41a9c2ab10f9070612981c0869f0f7c38f85a7069d0d464ef839307be11741a7c42f01c50d3629b8719007e1e421a5c2e704290d2631684e6867f03fc232847c808f011c011420988ca03fc09b404385921324021860100160c6419088191402082419f828382c20aac1414343800a14da19fc33f0c020b2400580430aca132418c832110c60d061fc8610867f0b2400580430992180418c8321103228040918209061a14b42f781610a5a1b9c2fc82ab112e22144378c811125010e104800b059217b40218d01067310dc1c888b3011d0cde33c813a860f10dc1c8808f089e2502181c91f1162273c127c6130509010e104800b09922a542b282c902c217b412782171a0208e429b83030eea1b5410f80af10a213242b28601060e11c423d80ff0266010c04289750f490c1e665826d066e1d1c25a8306866f04f409d88b305fe18f2183c3d511aa025c2868bda86071594300861104121242176c45b0e650b6e22d873485ab114439542638bd220b43a442098aca1804473824f0aca002c300863f152a34041648239041213240b085ed089e14dc2f380af05e6161428c8ddb02660e3a127c2c90bda098c506800b049e2a52131ca950bbe098a127c53710a216141274263941a098a169c573099a1afc03a880885930584162c29f0556210a06bc48500be340402d846b01ae1032148c44107150a361e1894a850711542e842078b0a081a104c707007e082213fc21513c1052629b8d1f02921bd20b0c6ab02c109ce27484eb0ad614da135c2b1056a1d4a132c597139908360aa801d041a05ca0a8c56302a1098e10684b2849f083444342378c0208da122c571039508de2b284c9039508ce2b581cb199613aa0efc4cf1389035606280d500450586003845e813715940ef809b02c1089e19382c8844311a467641cb836e13aa0dfc3190b1d06de1808a78836b01f428541978c360b12033c6bd00ce008a06fc5fd1341022604480df1001064646d8c0481bf022406f418f85d6063a0c1c4370d6e024a070c0e11115057e1d483a4820712544a240f58a4e26b2033c23700cd03b64bb8acb12e5014e02989a481bf0b543ca40db8bfa235a066c5431351022616d82d30f6502061dc83b1037d00361b6800c80cf0ddc35340638fb6065c4ac82db01e9014e4cb8495130900de1b9830a804f26bc4d084951319001e3dd8007004e00dc355819900a61224031860b089a02041e6827280c73384064863280a7001c01b8027112a33c403180530dd600dc032c7b10d55018e013803719c203243198006806f0bcc3288027000e00dc24488c904fe08fa01bc823006d014e23d80de806f009c00380371476001201bc02701b6132c00d801f000e327c29189d719ce092c2bd85c90bc200da026c3c9117d00de23d853710161d0404a4027806e170413281cd006e009c003846300a608fa01bc04d004e001c01b806308ca22ca031c5e90492066467086ab09561dfc14584c70da101360268027000e018c23283d1093e12fa031c027009a0c1c6838007047200dc17982210106018c0db8267107a0bb41e8855901ca0192031c77f049e040a026c7b10f9d00de22e8902804f001c01385b50b82099c01b804d19d213c42f880b10efe2084145404d804e1704132804d039a014e30185c104ca18040ba82011a76064c48281f702ba014c27181490a5a1f543ca81f90f5d014e0c9890502ba18342de860b04ea13942d08325074e0e143df404d804e17043d88264806f208c013c007006e33a42f084f10be2009c6708199049202c4255877f0ec60a2a013c007006e17842f884f119d2009c271867c804f00dc0038c9f004e)))) (q (q (ReplayFast.packedGroup 6 0x1ae29684550cba17bc374862f0dc21a2c250814b153e31fc25680f5015e01aa07ac4550cba07040c586e480d731a419a8148808f0dc40a1852d08aa19742f782b101ea04a4374862f02961be402382ab10d5011e296865d0bde1b84350806b0606011a0cdc371028614b409482d30a6e115432e85ef0dd218bc250814b0df231fc4ab847102df097c26686948287050c1bb40458bce29ec29784430d3a0114456414385a6228c16987ff06fa0b4c0028303028605bc1548789033603f4040c4c903d205cc04085df07660e02040c56b02e602042ef874283370b4c1be814302de0014154878902eb066c07f8175050e14520cdc56b14f6110c18f835b09c618ac0e941758bd203fc021856b09d60c7c1ad83171a020e0c146859082df0a8c1698005004e1284238808f02de0d3448c81c517760a1c60f416f85a6009c2508471011e2a842b581f902ea179c53d852f098e110c665816f036d05d61698005094211c40478303004e15ac0cd817502e6307a0fcc2d3000a1284238808f0606009c550856b02a205d42f38a7b098e110c1ad84f9036d05d6181808f08e21284013819b041e307c1a7828702ea0b1c62581f908a5066e250802703e207bc0f28207168a30f468088ba82a305440cd83750935066e2b58a95183e07941328c3c817b02f407382b682870b4c0a189cb0709050e16987ff05a6050c21f898c82870df416980050606009c2508385071608a42e780df02861ad437786670d3e0f040cd414386fa0b4c0028303028507a62f3852f03d1050e264837d05a6001401384a10ad605cc41989a10fb6243410681c5028505ce264856b040605ca1c5c74d1a4e0da436b438585521e221bec2d306e226f2107c81710361e5410787f884bf1a8c20b825e86f31d7c154886c86ef0b4c4d7434d869a1f9a1b8c589047d098e28f826286df0dc431884e485d3005c00f810105d20e0a1b5c0490e350b4e375823e80df01bc0f286dc851b077413e8019003a291a08ac2d302fa0454254828d02950b4e16981e503de2ba21b3c60106b2002a16ac0e7033f02ec0d341799a1e15040bc411585aa067c08a435b862e0c7c40c435999da288c26c85e306420fdc18c880686af1d7c157891086a320041578724814b179c052434f8e3a241c3ea8987041e25c21a6c2a310010c0e17383030bce1692114ca77192905462f38150832f0944114891f05ce179c4e781968683227c1548784867f2244154877a863b21f4154876c85971df42f941478596051a18ac7790552223a183c4a106d102c605882ed83ba28bc210415f82be0f5216dc5e3003a07741c4414382862faa16ac19f16050b4e5fc81eb15cd0b2620f867884e321ec13888f0858f128415b42c384aa1fa215bc0271775047e092811f159904861ea8c0d17562bd40908096851f128401383d50676024c23c8c74851316f452d83b1076a1bea103c4a1004e31fa0efc45d05ee0d4206ec2070fde0c7406e840c81e7133c2c2851903be0edc1d580f2850713f442682d90f5d09fe43d82cb11e1098e28e858b09ed09760a984ae833724f44a488ed0f7a220c4a1414d87a208fa035c48d01a605e40e580770336346c0998d0f05ce053403540a596e60294210425984a607642c8415190d20ec40a8421f8c02087a127c3e70901091e2c1802282ff01d40bf42338baa0ac4491422b93b210ec388422985ce0a220bdc2c3137e166a053c07b091e1edc053817a84170eec16340a7814e1d1a016c3af076a00b203bc0cf00ed05360a6820b045100ee01d8808843f133c43142118556219a107c24704c108262988708840f0f842a240259a320092102c31b0cd907fe2ae89ee83af131c31641c18d0211820dec6010ad2239a0dcc4510c41060e30082070c8905862db85830d7d053e51b83f314fa097443f414992ee28dc4c5403b807609fa07ac2ab10b901b61558884802b00540b08726808f0adc07a40438b8616f40dc40338c8213aa014c5570aba1d6a00ac015086e010c16485ed0052001417b80330ae61c64680833906d60c8418c81ff043e1fbc00e82048067005421b80290bda001417b8043059214b403582110e5e12340198259030617a438f83210632032c40c87ef0d7e07040a44029802a010c16481610bda011c2b982390e321b64680806d060e06f40ff8a170a6e0b9c014406d808e17b411c85730e321b6402182c900da239c30181fe80db0b2402382390bda15cc38c86d9008621445068808808f0584023838e80a30c8418c8686808f005402882c9008e272c1414051808e08fc06b816105922c642428083002a10dc2b5834f05da1c8c16d806d03261842023c01502c20b5400a85ed0fda00540b082c9013e0aac18a403381a600cc0e54015808e010c16485ed000a005402883d5029e15cc1b587191a020c8418c81d703fe087c40c8205003a1fbc23c810104121c0c19281e3012e045c0fb42098a6e0d22102c2d30046263c0e0853683ff15cc38c8d01045606f429b83f083af034c2a684f282ff123406e817e8397123432441a185562272028c01516320d5a00ac5ed008e001402182c904da0584296814f0ae61c64680830d10a2332c00a8051034106ae59f81ef183906862d681a106aa06ac0e582cb11e623f4480868911dd072e43e886f11261a2444641ab913a0b2c48441a18556) (q (ReplayFast.packedGroup 6 0x12a010c57309ca13b42db81cf048d006608a85730065003604e8025002200642658483001a14dc4c78d2704e500360128019004200442b98a23001a0f540ee82f300a6138c69380bd0762124440740bd89221d3c3084053803600842b989e1049a0d2a006c019099600442b9831709d6349c00885730032132c18b84eb013a00942418ced1446146c099801f141a055421b801b004204bc112800d06e60e7c1df83ab00121f443ec80bd00a61f1c13187d6817b05c42ab87d68033027401280110ae6006429b811f007e0c8c42280bc807f14dc3b48573039e1c6454a84e703ba00fc2db85551011047e29b84710ae602b407d83491a4e04ea056c7690046073c16b40198666027401280110bc6283405680bd0032073c08f857303ba002c4048d1b07aa041208fc573003204060e7803f0e2a14a205ec323020102b62f18a0d002201e405680eb003a02f203cc5730032073c18f807900f902b62f18011103202b4080c11501f3008c05ec1dd0b0502b62508a2309c6340405681a706d2056c0fd40ad9446136427185e305b6091204ec02508e633b404cc38f0101012e0b1847509420e3c05e4025802200944e584f10132009c26383df0bd2027440c804b080e1a5c071409d8132131c1ef8119065e157c30682f30cf208b2025c09909e2009c02e84c70de60f7c207857304da087c431860d1a321c2c48280ad0802038c38c811509ca0274080803d042a078c28182010096062407c8411044a348c118815f057234d2056c7a902920f540118325038e005419d409989e200ba03ec00b101101162f488190c86008a017c5730a6e1da43dc80270046077401e40278ae6073c1908718804b011401280110ae600bc263802700fa1c6408a80ef080a18341798d27066d01f60b48183136e01f41fd8d01027901f626389eb063220642f3840710c6105c0ec8d0114b5009e008802f098e27ac2f384a1004a01f400e81c704a6276c08a80151a020fdc545802706d101f60128045005e0044250857301320ffc098807d06d2184201bc32d006d026607784c713d615cc04c83190f72157c104860d05e619e428a4099903216cc04c8022805f00940088045005e02b208ac573099a071c27540ef8b8627ac64440ad82d212842b9853707aa1da43dc836f082e02b42c3837b077902b62b987b90ed213244f5806b8c2e04da017c0250022128418180450ae6085c29b87690f7205bc1b7841700d600bc03ec027055601a2017c58707aa14dc136802f0a5a0a8419d8c7a805f31e46368a3d1a3604bc017406b8ae61ee43b484c9074227ac1fb825d0045011601280110ae6128401480450bce11e40498aa1043231fc03582f5002a0a3a035c4c713d6138c0e385b30232284a022c025005201142508537012618d463f852d051d0156035833e808b009423c4029855a009a012c0110bc60b044f9805500be01142c380290822150c01240298022011467685e313e6288c02f819700aa10642b984a102f6146c342861107fe00a4037c751055201a2014c3d50242047c04b8779152e00a4457405580220b04022858719da178c4f9805f0ae6128402a806f06d210440a5878b004901be0088573058233b42f189f31446017c0228055032e054c25086850c220d641ea83ff1176045426d88530a7a012446a871680ab01bc02a861080df161c25083690822052c24a80530af2266a022c2c10ae60d9c264821d0cfd00f62f482c2802302b4095803d013e01bc03e8015007a17b411f812b000a05b414380451a060ccc27c85b106a603bc1b18d270da204f40998011029a0fa437684b705e60ef433c8597034103be155888510de03bc3d1407d807a08fc03785ed000a0544172807d063e0ecc1fa412b871e01ba077c5610d1e0c44148406f80de02b601e80838fa621843ff406f80de0b4c056406f80de011411f406f807a050c04f803d029a08fc01e81430ad605d40b6819b00de0a1c227848309d60ccc43b812b025a049a037c23f007a050c2b5817502da066c0418a0d05a604fc0a980ef1a4e34040c5800b10b6059403787c508721f020b2c4dd0f820b443de40ef941a05b40cd82f30c1a15ac09e8133096e03ec140827901de05cc42d83bd0b2e1cc433c81650343137c1a3417382e608da0cdc1af03b904fe25e83b7098215ac0b68083141a32cc1d9818b02a604fa0c5cd27025e340415d887709d504fe2b5813f0bbe204209fc4e30da201243de87ad027d05b60a6816c82eb08fc2b5803d090e0f4c17283b30739054617283d30ad61dba0a4c255049d050e1698080826b002438d4129855221aa059c45d016503d61e1835c81030e14451403d828600f41c3406b85562ce201ec14308aa14b4169803d01ea1ffc1c781ad054e272c04085ad00d61b941aa85d3061a29ec09a4081828600f407a838f13960b4c00287ff035a05d404040f582860dc4023c2ab114100f616987ff05a6011c0028045028611542968303025200f407a41298b96048c2f786e1059a166c2a8806b80d616c201ec143008e00f422a82ab05a6001418184a108e201a40a8403d828614b422a8047008a048c169800506060b342cd86e5007a189c07ac143002a0b4c002830302e500f602382d3000a15ac245831b007a3424252406b8ab60682023c14306e20b4c0cd804708e201aa057c2ab10f1) (ReplayFast.packedGroup 6 0x2f44e38323002a0cbc06f833b0122124c016894911fe26ac4b388910aba051a016c22f095a1abc34583f3057e09fc0ff89368057000c009834280530044014876900260a9411c801b0ae6000c31b802b098e139401783d5005a0c943f8805100d500be2b984c709ca1b04053402b805200442b986370ed2004c1528239003600fc017847b0d2e008c351806e80530044009801b0ae6000c0028537098e00a408a8517039e353401583d5005a00cc192847b0fe2008c19781268067004400185730036004c00280290a2e073c0158d4d022a14dc263848d088a032c011832f0e7a00cc11a85e90dee0ecc0dd403387aa0c94016c097056a0cea015c07b091e057c51340298026000c00880050a6e131c00d84e3028200a400a83d506760c943f8805110a201aa014c573091e0bd423d83911029004e00d85e90be2006c67487d3002200ac08a85310006006c27886eb02b233b407b81dd006600f40ab8039039e136c01183e5005200f40098d4d07aa00b4192804b0cf2044c3ac87670622014a014c01b002204540ee803d000603dc01c81cf00460f9427880131a9a055c3758ced00660f542f4815900520c940258679065601861f285ff0e79014e59681eb1859012e177826d050a109410e8061154a012c03e80a10f5a07f2025cbaf01422fd201cc1150ae613ac0128075006d00ae3e9801b000613c400880f709c602f466581570a62214467680e902821364375829b00560bca016c09705521b7c18a402b8c1a077416488d500a500a604b83c9078204a200dc01b00521ffa010c76903ba0082014c01b0dd6090200dc01b002215cc00180390bce131c0148471011e024c016804b14a6139439881cf06461a7417d8d2714ae0d9409d827b0055012e001801b002200142b9804b1a02349c28b404b8006006c0088005007200a4238808f012600b41ea85e704e60d94061813b019e0bcc13c86b9022a1e6c093402d800a012c03b805b0ae6123c03d833d06ca01dc247807b098e179c2b9802d05c602a404540938022000c00d8029012600141c7828e8127065c047847100f201741b286a88117057c2d440298072131c001801b0022001424680270052034c0e584f30abe346c3638a0310c616cc1fb81148053000c00d8011000a024c23c80290942022c1ea828f18ea0ad404b408b891a276c06e40398006006c00880050a6e1da401c84710146022c1ea81dd004234040028537011600fc04a408b8d46022c05640a3811e11c4002803f0a6e15cc31b83650d5201be1ea80948073001429b8769007e15cc24687b901de1fbc0118479018e03ec2eb401b802215cc00182c10dd6288c676851b086e05ec00d8459017a00e44a58983134a25a44d687e1064e03d201cc06f0072255c4d9898b07821d8201cc5cd00720f24051855d078e0c4445786cf0d16053a051c103127d00e6051894d007224fa037c96112ca24e44bb84950145006e676847302fe0174037801a817b15d403d848f0899006e18383048007000c00d86eb0ffd02a618b802301f602a409b40218ae61394265802080fb079c571403987922862012c57300f9006e0018240801b0c5c18f80f88007004411c8011004a000c01c801b000600340128011017a0b042b983d501d61c6469382c10202120c1394101839e15cc26384e5004600f43f88a110e9d03ae22782c1059d02f601280e70036131c1608003001a00442b9847b00d61c640e7804507ca0cbc4fc83b3061501ae23d83910bd200442b98141199601ac1b281cf09c61ae40118731065e0f1413d843080b30e3c1504043871e1e2200dc003004a004401c8003001a0094008857303ba00f400d8ce901fe14dc01f879101d6145200dc00d002215cc00180250036010c02e82d50a51010e2f4857303ba15541ea81cf007e13ac0058ced0086202421280590209014e1ea809702f9006e1ea8141017a006c029853708f60252029ca2309c6014c17940bd8ae6040419140459032008c0ce8d19029100de2e185bd0996011200cc1cf00f20b9c00c4003801a009400880bd058200dc12c80ff021a02f400180bd098e219416085730e32047c241805b04e5047e2b984c710ca206411a860d00ab08942524003898e219427785e9081e09b418b835b004608d41f386a500b60b8448281e300060cc431c82dd0ce60be419440378022131c43280e7072211ec02a805d06ca00dc12981d9068a2dcc214842717aa0ebc05d84a6806f131c3f882350046171c1ad8036817b02f40d68ce900f214dc3b486a31032198205ec0bd0a6e11ec3518697015902f62f4857319da03dc03c805d006613341298115017a285c5f6828b05aa0b2205ec39b013b0b54652403380f2077401e80230d7e0c5c1b9832b0e79003601280110066003401cc851022900360198011001a0b0426385e7004a15cc0478471013200e424180bd013a1c6205ec5e705f60bf409b806b09c6286c13e827b001e0c02035c3d5002a340405e4039802215cc01c88310a0e02a438c8d2706c900e61ea80110ae601ac0e78719002a00e405ec33b035500ce00684c70bce0b040128011011e11c4019804b017a071c12981151a020d9412240bd804a003401982c108e200442b984c7011e012c283886500460c5c3518209013b349c09e404b898e179c07d81391a4e340439d40338582))) (q (q (ReplayFast.packedGroup 6 0x11740ca81f6801b000400186ab0332072401b81f48007000c004852f1ad6000c0008249001229ec40f82ff04cd000e000800319e21aac1248ce10192084c2f180050013019400040038002000c05c8007002a0024296812300220072004c0010012003c0068013002a037c0e189790b9a1f6c419821b12b1005600080070012004c001800d01b209ac0e4824901b20bb42da8007001e005429d823c802b001c06c8ac701720052009c003000200240e881c9001a003c009801b018a03543a083170a6e06d400080090392000c00680190026001c119852d0172023c00ec5ef0dc21a2c11582b11235006e003826a802700040068003001207240e88019000e02e400782490026031406a8741062e14dc00d81910b2e135200dc06707b606d427a80891066023c4dd89790ab60c3a009c2490efe11dc6a68012803315c412480d909160614176401586a20d5c2b08062802702d43c4401185621b6a007c1cd0d55003600080030bc6003412480b105961aaa006c5e304920dfc67082ed03921aaa004c6ab0001000e67080018002020c0014001802215cc001800105e60bbc08684a304da00240ac81b30c7e1b3405e8d1b044a07dc1118a03010e296c0c3864b04fa348c3da4009802215cc001800105e6283458c8153001a179c263800f0012294c2728d270d3a113c33a40098022000c00082f30ae628340a9800d001e131c2f382391632027c1778861042e146c00981150a2e073c6938225002a03ec13e8023065a14643c1812d003201b41a981b9062200243df401980921f6a00ac4c7021a04cc24185070156218c48281f704ea064c6c080308027179c2b984e310a2340436c844f101204cc13e80f2801f15cc506823905de0434251848700f20f34464805b097a1c2c0fb811107660edc08e876f0302068c16e83fd0c8e013c2a58200801b15cc17982391632218429b8361007e00843b4816100b60034398844f115604cc52d8678801b095c0064001800600440098573002a294c00084890dfe0fba000c003000200442b98013002a294c0e786370ed2131c00780e7008a0f9419781a9003a0eec4fc400f8ae6294c0e789df001e00f40714015802200040018463054a15cc009801505e618fc02f82890b7e127c282827d0f1d005600980030002118c29782a5002215cc26383030032039c00d8015022a145c0e78d4d008a0f94197801d093e27e200ec0e708c60a942b9819f0c2212dc17982c90f1d005627180150101006e0738573090e01e4308805d033d00662b980b30866277c1c981bd09c6038c00e803a8003004c00180110002288c152857314a6065c1f780030002288c00985e7002215cc26384e50d3a294c0e782a5032e18dc007829508ee00641b286b904ee0bca007c57314a6073c26384e50ed212140de88e70f721b0407789b70b823464011800f04fa02dc13488b88003004c00180110a620a942b981970002122417b863f0d9611dc06b8179017a07dc11281e3022e00543c44001802614c41528011000615cc0bd81970a5e131c2f38001052a11dc07380190036045428b81cf1a9a0d94012838900460cb43c18518804b14bc28b8d4d054a0bcc13e807f02a6046c26e870c80370c34271801506820de41ed82830aba274c18e40198ae6121c03c80730c2100061528573032e14bc2f38485037a239c01385bf0b82346402e81870032006c4f0820109c6102c08c80a506f6140c170800f000214fc03f81f7071e1f540ae8192803717045198215003a108200cc57305ea0c6c02a4013800600442b980130bd2118c15281df00321da431b823903ba00fc01e8555006e008c0ab84e507ca0bec00d84890535006e0ef85e905e60b543088679086a12dc218401988c60062009c0110ae6000c009863706de288c1528239007e006c0128477031a0bdc31b87910e62137c0738a23052a11dc1b282a505e619e408d8042804b06f447380590b0e104200dca23054a08e42b98487040a043c308829508ee01642c38aa28027004400982a5003308e429b40138022000c2f18221002623e42de85c10ae6122437f86cb02f202f4112828b09d621440ee40138fa6000c11080e70bc617cc21b80110ae603dc009811503ba054c00c801b0386136c6a682d50a7a0f6425c824311aa089401283b1005202ec0a240298e261d5c3aa82610e5100960738134803704542b984eb004a171403f8017084100661108487194a006402d82d4802703dc11080e70bc605040098851199607740aa82f3084209e446a86d906d5004e11084870139000e016801b002200ac2b9802901fe075c0018013131e073c693876919ba17a4139802f010a0cbc1af8848805b004c3ff801b0052004401587690cc2171c009800319ba15cc07f81d709ca17a44c781cf01f20bec424800d1156094418682390416161c1ea8849092625ac21b81c301fe349c09980b9005a00cc01c852d019a015a01cc9a31356264432d847f134d00ce1088948805b00b41e084ad0d5e1acc32f868b0c3e0fcc13880af01da106c296858c805b03f45338cfb008d00ae00980110ae600ac297802d0a2e0044001801b0052131c08a81cf01fe17a4017832f00c100be40c8023033a0f9c21e8d27140500b6015801b000600a400980111a021ffc271830d0a5e13bc66e85e904e606b419c80b9019e) (ReplayFast.packedGroup 5 0x2372010c00111c10066000801908ce00b4487801908ce00b445140198032006e00f80010036210a00fc293053e228a00dc2ab11c5006600b800108de274400d801900d20a4c2b74019803e07b40f280191841007e62081f103e630546938b128037335c00081e08033349c0d840178002235c00b82931119005e0038299124d003e24a8c8507ba1764193843f196d002e14e80208007001c0058ced1086002c00180190e6d000e00d80170cc61f24676810d001e04340788327088e000c5ec88b51765002e149800b115233b4470400b8526002c2f985b90cc617dc3e48ced119a138c318801f004a10e422388c700521cfa012c01b0f9233b4466832704b617cc2db8c1b0042071439f80270fe5007e00d87c919da23342fb83270cc6002c31884e30b1217cc2da88d9079210fc60d8c65038a007c3f9400b85261f2467688cd04b6006c2f985b90cc60c9c01280210e7e00ac46c826311be039404d800b186607ac6938b34804b10fc21c88d911ca231a00fc3d5072e329200dc01b0cc633b414988dc8037001c3318896802f005c2f985bb0172099c00c8293004900663e48ced0036042200bc5f70a6a17cc2dd80b904ce33b442185cf0f9223342dc88e1002e1e9c06082d9118e0c2433b840911b2230400f80db061a00c42ae838d02ce12c200bc5f30b7602e41338ced108616e43038017017e231a00bc5f30b761f2467682f3026e006449d801702ee08fc25d8623150d00c624a88d6803333b400c402f800e1cda016c001058900ae231846f10c2042402d8619002e042a014c4850b4e016c0844027811a34040844025853a1cda004c009000e0262011c00111c5008600082a91085007e1e0804c803b000445b82af00021cfa00ac001055e22da008c015003a008400a82eb003a007c0118011004a034406480090e9602d43e48106804b0b7c0128b1103de0494609874b1a7604ec5c386c902ba2fca012c1e504de07ac4528b0106da2c6c15e8ae50d9202d409d8738803b008c17580150039008e6ba82eb002a007c178802197fe07ac579401f984e07ac593401d87ae200c45b401199762884008401b8f92016c02f8017006a00660858136802b005414b8d07132a076a00ac66303c1004e0008013002a2312009c013122d0056003829310e9004e14c88c48023092c0c7400f85260a743964003800618c419983ab003e041c038400d8dfa2272004c00105650016000845e80072a2419940018006001400085bd001214bc1f54001800a000c00084c703ea1aaa002c003000205ac000800f000633840068603000e1aac020805d047a1bac0e4860d05d2001438781bf01c2)) (q (ReplayFast.packedGroup 4 0x14003800910be14cc29a85f510b2078442a836f044d0026001829f000a0a6449880050a6a069411d4007800a000c14e82990ea50016001829d003600bc003800c8007000c0008009000e005439f80050fd6118c312846f004223342dd88c70872004413340098002006c42140038002006c421800900060004003801511c21cfc29988dd0a4a15ac29a85f10bea07841b785b7119a29041938c3503d6340459b40098046002400240038006002c004c007001e0022005c003000a008a001c0010036002c00180211085000e001801c80170004005873f00060052005c001002e10dc005844b08721f24465400b802e10dc0008013087e1f244614003803614ac0008a55000e000c420800b086e1cdc6748019107620e4193801f0ed620da010c9f301b223d200fc001002e1b14421401799d2295400088cd0002231c00b800111b9005e00088d90792286424a801680370a8c000801b052622da00dc2930552096c000800d0e7d00662368002801b0034001801f001f00b400680030045003600d846f003233a428d8437002e00841498893110a0a4c52a88970bba12541ee81d5064e003c67783630d36185418984fb0aee131400640218032006c29a846f086e33a400b800111b200044668a55092a0f740008021079212b4358864f19de) (ReplayFast.packedGroup 0 0x141208003053e0a6400d80010ad6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24132 : (runProg 6 (evenMask 217) (s24132,get4 s24132 0) p24132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h87 h88 h94 h100 h103 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s24132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5245,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1047,Z6108,Z1047,Z1047⟩,⟨Z2177,(R Z7463 u80 80),Z2177,Z2177⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5383,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1386,Z6596,Z1386,Z1386⟩,(R Z2318 u46 46),Z3671⟩,⟨⟨Z535,(R (R Z5571 u63 63) u127 127),Z535,Z535⟩,⟨(R u65 Z1695 65),Z6802,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z4405⟩,⟨⟨(R u7 Z707 7),Z5800,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,Z6959,Z1928,Z1928⟩,(R u103 Z2854 103),Z4899⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1106 88),Z6232,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2222,Z7564,Z2222,Z2222⟩,Z3337⟩,⟨⟨(R u1 Z392 1),(R (R Z5416 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1404 28),Z6692,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3735⟩,⟨⟨(R u28 Z560 28),Z5623,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u114 Z1758 114),Z6848,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u20 Z2673 20),Z4774⟩,⟨⟨Z782,(R (R (R Z5837 u63 63) u109 109) u127 127),Z782,Z782⟩,⟨Z1973,(R Z7069 u80 80),Z1973,Z1973⟩,(R u88 Z2923 88),Z4950⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R (R (R Z1233 u72 72) u84 84) u87 87) 88),(R Z6324 u80 80),(R u88 (R (R (R Z1233 u72 72) u84 84) u87 87) 88),(R u88 (R (R (R Z1233 u72 72) u84 84) u87 87) 88)⟩,⟨Z2248,Z7630,Z2248,Z2248⟩,Z3449⟩,⟨⟨Z459,(R (R Z5463 u63 63) u127 127),Z459,Z459⟩,⟨Z1487,Z6732,Z1487,Z1487⟩,(R (R Z2506 u80 80) u128 128),Z3803⟩,⟨⟨Z606,(R Z5728 u109 109),Z606,Z606⟩,⟨(R u36 Z1825 36),Z6875,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2740,Z4815⟩,⟨⟨Z859,Z5956,Z859,Z859⟩,⟨(R u36 Z2041 36),(R Z7189 u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2960 121),Z5019⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z5351 u63 63) u127 127),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1313,Z6432,Z1313,Z1313⟩,⟨Z2272,Z7812,Z2272,Z2272⟩,Z3566⟩,⟨⟨Z486,(R (R Z5507 u63 63) u127 127),Z486,Z486⟩,⟨Z1574,Z6766,Z1574,Z1574⟩,(R u114 Z2599 114),Z3859⟩,⟨⟨Z657,(R (R Z5760 u63 63) u127 127),Z657,Z657⟩,⟨(R u36 Z1843 36),Z6896,(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R u62 Z2792 62),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6028,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2117 121),(R Z7293 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3047 121),(R Z5200 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5261,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1058,Z6148,Z1058,Z1058⟩,⟨(R Z2186 u122 122),(R Z7469 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z5394 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1390 u92 92),Z6636,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2390 126),Z3707⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5583 u63 63) u127 127),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u65 Z1704 65),Z6810,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2655,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5813 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1948 u46 46),Z6976,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2878,(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5306 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1118 88),Z6248,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2230,Z7605,Z2230,Z2230⟩,Z3384⟩,⟨⟨(R u65 Z421 65),(R Z5423 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6712,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,Z2463,Z3754⟩,⟨⟨(R u28 Z566 28),Z5636,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1791 u39 39),Z6856,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u20 Z2684 20),Z4788⟩,⟨⟨(R u1 Z814 1),(R (R Z5849 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z7078 u80 80),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u57 Z2939 57),(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5336,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),(R Z6348 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,Z7668,Z2252,Z2252⟩,Z3470⟩,⟨⟨Z472,(R Z5473 u109 109),Z472,Z472⟩,⟨(R Z1498 u94 94),Z6743,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 (R u114 Z2538 114) 121),Z3823⟩,⟨⟨Z621,Z5736,Z621,Z621⟩,⟨(R u36 Z1829 36),Z6881,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2761,Z4823⟩,⟨⟨(R u114 Z899 114),(R Z5972 u80 80),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z2047 36),Z7222,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R u121 Z2964 121) u122 122),(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5369,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6464,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2280,Z7827,Z2280,Z2280⟩,Z3611⟩,⟨⟨Z490,(R (R Z5520 u63 63) u127 127),Z490,Z490⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z6780 u80 80),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,(R (R u114 Z2610 114) u122 122),Z3863⟩,⟨⟨Z666,(R (R Z5773 u63 63) u127 127),Z666,Z666⟩,⟨Z1888,Z6900,Z1888,Z1888⟩,(R u126 Z2807 126),Z4864⟩,⟨⟨(R u20 Z974 20),(R Z6043 u80 80),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2131 u109 109),(R Z7303 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3060 121),(R (R Z5207 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5266,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z6176 u80 80),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2200,Z7496,Z2200,Z2200⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨(R u7 Z335 7),Z5401,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1395 28),Z6664,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2396 u109 109),Z3713⟩,⟨⟨Z548,Z5606,Z548,Z548⟩,⟨(R u36 Z1723 36),Z6814,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2661,Z4738⟩,⟨⟨(R u7 Z723 7),(R Z5821 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1955,(R Z7038 u80 80),Z1955,Z1955⟩,(R (R Z2902 u24 24) u64 64),Z4933⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5311 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z6276,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,Z7613,Z2239,Z2239⟩,Z3390⟩,⟨⟨(R u65 Z428 65),(R (R Z5430 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z6716 u80 80),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,(R (R Z2478 u46 46) u64 64),Z3760⟩,⟨⟨Z587,(R (R Z5652 u63 63) u127 127),Z587,Z587⟩,⟨(R u103 Z1808 103),Z6861,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u114 Z2694 114),Z4795⟩,⟨⟨(R u65 Z843 65),(R (R Z5865 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z7149,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u57 Z2947 57),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5341,Z141,Z141⟩,⟨(R u121 Z1274 121),Z6380,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2256 36),Z7777,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3503⟩,⟨⟨Z478,(R Z5484 u109 109),Z478,Z478⟩,⟨(R u62 Z1513 62),(R Z6749 u80 80),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u121 Z2547 121),Z3829⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5748,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1833 36),(R Z6886 u80 80),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2769,Z4836⟩,⟨⟨(R u114 Z910 114),Z5996,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u103 Z2064 103),Z7265,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3018,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,Z5373,Z269,Z269⟩,⟨(R u28 Z1347 28),Z6480,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2289 u100 100),Z7833,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3647⟩,⟨⟨Z503,Z5549,Z503,Z503⟩,⟨(R u28 Z1612 28),(R Z6788 u80 80),(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2619,Z3874⟩,⟨⟨Z685,Z5784,Z685,Z685⟩,⟨(R Z1897 u39 39),Z6924,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u126 (R u114 Z2815 114) 126),Z4874⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z6056,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R Z2161 u46 46),Z7327,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5276 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u24 24),Z6208,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2212,Z7508,Z2212,Z2212⟩,Z3321⟩,⟨⟨(R u7 Z341 7),Z5412,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z6680,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,(R Z2423 u39 39),Z3719⟩,⟨⟨(R u28 Z554 28),Z5615,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u114 Z1746 114),Z6824,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2665,Z4749⟩,⟨⟨Z774,(R Z5833 u109 109),Z774,Z774⟩,⟨Z1963,Z7060,Z1963,Z1963⟩,(R u88 Z2914 88),Z4938⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5317,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1223 88),Z6292,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u36 Z2244 36),Z7623,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3430⟩,⟨⟨Z440,Z5455,Z440,Z440⟩,⟨Z1450,Z6725,Z1450,Z1450⟩,Z2491,Z3784⟩,⟨⟨(R Z596 u92 92),(R (R Z5716 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u36 Z1821 36),Z6869,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2719,Z4800⟩,⟨⟨(R u65 Z851 65),(R (R Z5870 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z7164,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R u121 Z2956 121),Z5007⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5347,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1280 121),Z6404,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2261,Z7804,Z2261,Z2261⟩,Z3521⟩,⟨⟨Z482,(R (R Z5493 u63 63) u127 127),Z482,Z482⟩,⟨(R u62 Z1519 62),Z6759,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u114 Z2589 114),Z3839⟩,⟨⟨Z652,(R (R Z5752 u63 63) u127 127),Z652,Z652⟩,⟨(R u36 Z1837 36),Z6892,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u62 Z2780 62),Z4852⟩,⟨⟨Z958,Z6012,Z958,Z958⟩,⟨(R u57 Z2086 57),Z7274,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3032 57),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5379,Z292,Z292⟩,⟨Z1379,Z6576,Z1379,Z1379⟩,⟨(R Z2293 u100 100),Z7846,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3656⟩,⟨⟨Z519,(R Z5562 u109 109),Z519,Z519⟩,⟨(R u1 Z1672 1),Z6793,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2635,Z3878⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5788 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u103 Z1909 103),(R Z6933 u80 80),(R u103 Z1909 103),(R u103 Z1909 103)⟩,Z2826,Z4886⟩,⟨⟨Z1032,Z6092,Z1032,Z1032⟩,⟨Z2167,(R Z7398 u80 80),Z2167,Z2167⟩,Z3124,Z5233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5246 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,(R Z6112 u80 80),Z1049,Z1049⟩,⟨Z2180,(R Z7464 u80 80),Z2180,Z2180⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5388,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1387,Z6600,Z1387,Z1387⟩,(R Z2320 u46 46),Z3674⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5577,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u65 Z1700 65),Z6803,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2646,(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z5801 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,Z6963,Z1931,Z1931⟩,(R u103 Z2857 103),(R (R Z4900 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5294,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,(R Z6236 u80 80),Z1108,Z1108⟩,⟨Z2223,Z7574,Z2223,Z2223⟩,Z3372⟩,⟨⟨(R u1 Z398 1),(R (R Z5417 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z6700,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,Z2454,Z3737⟩,⟨⟨(R u28 Z562 28),(R (R Z5624 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1760 u100 100),Z6849,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u36 Z2674 36),Z4775⟩,⟨⟨Z783,Z5845,Z783,Z783⟩,⟨Z1974,(R Z7074 u80 80),Z1974,Z1974⟩,(R Z2925 u128 128),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5326 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z6328 u80 80),Z1235,Z1235⟩,⟨Z2249,Z7632,Z2249,Z2249⟩,Z3452⟩,⟨⟨Z467,Z5464,Z467,Z467⟩,⟨(R Z1495 u94 94),(R Z6733 u80 80),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2507,Z3805⟩,⟨⟨Z609,(R Z5730 u109 109),Z609,Z609⟩,⟨(R u36 Z1826 36),Z6876,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2743,Z4816⟩,⟨⟨Z864,Z5960,Z864,Z864⟩,⟨(R u36 Z2042 36),(R Z7198 u80 80),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z2961 121),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5364,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1322,Z6440,Z1322,Z1322⟩,⟨Z2274,Z7813,Z2274,Z2274⟩,Z3570⟩,⟨⟨Z487,(R (R Z5508 u63 63) u127 127),Z487,Z487⟩,⟨(R Z1577 u63 63),Z6774,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u114 Z2602 114),Z3860⟩,⟨⟨Z658,(R Z5766 u109 109),Z658,Z658⟩,⟨Z1871,Z6897,Z1871,Z1871⟩,(R u126 Z2800 126),Z4859⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6032,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2119 121),(R Z7294 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3048 121),Z5204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5263,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1067,Z6152,Z1067,Z1067⟩,⟨(R Z2187 u122 122),(R Z7479 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z309 7),(R Z5395 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1391 u92 92),Z6644,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2391 126),Z3708⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5585 u63 63) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1706,Z6811,Z1706,Z1706⟩,Z2657,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z5815 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1949 u46 46),Z7012,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2884,Z4921⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5307,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),Z6260,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2236,Z7606,Z2236,Z2236⟩,Z3385⟩,⟨⟨(R u65 Z422 65),Z5424,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6713,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2472,Z3756⟩,⟨⟨Z574,(R (R Z5637 u63 63) u127 127),Z574,Z574⟩,⟨(R u103 Z1802 103),Z6857,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u36 (R u20 Z2685 20) 36),Z4789⟩,⟨⟨(R u1 Z817 1),Z5850,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z7079 u80 80),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u57 Z2940 57),Z4972⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1268 121),Z6352,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2253 36),Z7682,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3471⟩,⟨⟨Z473,Z5474,Z473,Z473⟩,⟨(R u62 Z1507 62),Z6744,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u121 (R u114 Z2541 114) 121),Z3824⟩,⟨⟨Z625,(R (R Z5737 u63 63) u127 127),Z625,Z625⟩,⟨(R u36 Z1830 36),Z6883,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2764,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z907,Z5976,Z907,Z907⟩,⟨(R Z2054 u39 39),Z7223,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u62 (R u57 Z2966 57) 62),(R Z5032 u109 109)⟩⟩,⟨⟨⟨Z247,Z5370,Z247,Z247⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6468,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2281,Z7828,Z2281,Z2281⟩,Z3613⟩,⟨⟨Z491,Z5538,Z491,Z491⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z6785 u80 80),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R (R u114 Z2611 114) u122 122),Z3866⟩,⟨⟨(R Z675 u46 46),Z5781,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1893 u39 39),Z6918,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 (R u114 Z2809 114) 126),Z4866⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R Z6044 u80 80),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2151,Z7317,Z2151,Z2151⟩,(R Z3069 u127 127),Z5211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5267 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u69 69),Z6184,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2206,Z7497,Z2206,Z2206⟩,Z3318⟩,⟨⟨(R u7 Z336 7),(R (R Z5402 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6668,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,Z2401,Z3715⟩,⟨⟨(R u28 Z549 28),(R (R Z5607 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u36 Z1725 36),Z6815,(R u36 Z1725 36),(R u36 Z1725 36)⟩,Z2662,Z4740⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1957,Z7048,Z1957,Z1957⟩,(R (R Z2904 u24 24) u64 64),Z4934⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5312 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z6280,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,Z7614,Z2240,Z2240⟩,Z3422⟩,⟨⟨(R u65 Z430 65),Z5440,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1413 28),Z6718,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R Z2479 u64 64),Z3761⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5713,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6864,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2697,Z4796⟩,⟨⟨(R u65 Z845 65),(R (R Z5867 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z7154,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R u57 Z2948 57),Z4989⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z5342,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨(R u121 Z1276 121),Z6384,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2257 36),Z7798,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3505⟩,⟨⟨Z479,(R Z5485 u109 109),Z479,Z479⟩,⟨(R u62 Z1515 62),Z6751,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u121 Z2548 121),Z3830⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5749 u63 63) u127 127),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1834 36),Z6887,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2770,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R Z911 u84 84),Z6000,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2070,Z7267,Z2070,Z2070⟩,(R u57 Z3020 57),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5374 u109 109),Z270,Z270⟩,⟨(R u28 Z1349 28),Z6484,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2290 u100 100),Z7834,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3651⟩,⟨⟨Z514,(R (R Z5550 u63 63) u127 127),Z514,Z514⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z6789 u80 80),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z2623,Z3875⟩,⟨⟨Z687,(R (R Z5785 u63 63) u127 127),Z687,Z687⟩,⟨(R u103 Z1898 103),Z6925,(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u126 (R u114 Z2816 114) 126),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z6068,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z2162 u46 46),Z7328,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5283,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1102 u24 24),Z6212,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2213,Z7548,Z2213,Z2213⟩,Z3326⟩,⟨⟨(R u7 Z343 7),Z5413,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1401 28),Z6684,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R Z2425 u39 39) u63 63),Z3721⟩,⟨⟨(R u28 Z556 28),(R (R Z5616 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u114 Z1755 114),Z6825,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2666,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z777,(R (R (R Z5834 u63 63) u109 109) u127 127),Z777,Z777⟩,⟨Z1968,Z7061,Z1968,Z1968⟩,Z2916,Z4942⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u87 87) 88),(R Z6300 u80 80),(R u88 (R (R (R Z1229 u72 72) u84 84) u87 87) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u87 87) 88)⟩,⟨Z2245,Z7625,Z2245,Z2245⟩,Z3443⟩,⟨⟨Z452,Z5457,Z452,Z452⟩,⟨Z1459,Z6726,Z1459,Z1459⟩,(R (R Z2503 u80 80) u128 128),Z3787⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5717 u109 109),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u36 Z1822 36),Z6870,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2722,Z4802⟩,⟨⟨(R u65 Z853 65),(R (R Z5871 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z7167,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u121 Z2957 121),Z5008⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z5348,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1288,Z6416,Z1288,Z1288⟩,⟨(R u36 Z2262 36),Z7808,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3527⟩,⟨⟨Z483,Z5499,Z483,Z483⟩,⟨(R u62 Z1520 62),Z6760,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u114 Z2590 114),Z3840⟩,⟨⟨Z653,Z5754,Z653,Z653⟩,⟨(R u36 Z1838 36),Z6893,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u62 Z2781 62),Z4855⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6016,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z7283,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3033 57),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5380,Z293,Z293⟩,⟨Z1381,Z6580,Z1381,Z1381⟩,⟨(R Z2294 u100 100),Z7847,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3661⟩,⟨⟨Z522,(R Z5564 u109 109),Z522,Z522⟩,⟨(R u65 Z1689 65),Z6798,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2637,Z3879⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5792 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z6938 u80 80),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,Z2838,Z4887⟩,⟨⟨Z1038,Z6095,Z1038,Z1038⟩,⟨Z2171,(R Z7415 u80 80),Z2171,Z2171⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5234 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5258,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,Z6124,Z1054,Z1054⟩,⟨(R Z2183 u122 122),(R Z7465 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z298 u69 69),(R (R Z5389 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1388 u92 92),Z6604,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2386 126),Z3675⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5580 u63 63) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u65 Z1701 65),Z6804,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2649,(R Z4633 u109 109)⟩,⟨⟨(R u7 Z713 7),(R (R Z5810 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1937,Z6966,Z1937,Z1937⟩,(R u103 Z2863 103),Z4901⟩⟩,⟨⟨⟨Z35,Z5296,Z35,Z35⟩,⟨(R u88 Z1114 88),Z6240,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2224,Z7576,Z2224,Z2224⟩,Z3373⟩,⟨⟨(R u65 Z415 65),Z5418,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1406 28),Z6704,(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2459,Z3738⟩,⟨⟨(R u28 Z563 28),(R Z5630 u109 109),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1765,Z6851,Z1765,Z1765⟩,(R u36 (R u20 Z2676 20) 36),Z4782⟩,⟨⟨Z784,(R (R Z5846 u63 63) u127 127),Z784,Z784⟩,⟨Z1975,(R Z7075 u80 80),Z1975,Z1975⟩,(R u57 Z2935 57),Z4962⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5330,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),(R Z6332 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2250 36),Z7661,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3456⟩,⟨⟨Z469,Z5466,Z469,Z469⟩,⟨(R Z1496 u94 94),Z6740,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u57 Z2518 57),Z3806⟩,⟨⟨Z615,(R (R (R Z5731 u63 63) u109 109) u127 127),Z615,Z615⟩,⟨(R u36 Z1827 36),Z6878,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2744,(R Z4818 u109 109)⟩,⟨⟨(R u20 Z875 20),Z5964,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u36 Z2043 36),Z7215,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u121 Z2962 121),Z5027⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5365 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6448,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2275,Z7823,Z2275,Z2275⟩,Z3595⟩,⟨⟨Z488,(R Z5513 u109 109),Z488,Z488⟩,⟨(R Z1579 u63 63),Z6775,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R u114 Z2607 114) u122 122),Z3861⟩,⟨⟨Z660,(R (R (R Z5767 u63 63) u109 109) u127 127),Z660,Z660⟩,⟨Z1876,Z6898,Z1876,Z1876⟩,(R u126 (R u114 Z2803 114) 126),(R Z4860 u109 109)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z6040,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u121 Z2123 121),(R Z7299 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121),Z5205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5264,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6168,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2188 u122 122),(R Z7480 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1392 u92 92),Z6652,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2393 126),Z3710⟩,⟨⟨Z546,(R (R Z5586 u63 63) u127 127),Z546,Z546⟩,⟨Z1712,Z6812,Z1712,Z1712⟩,Z2659,Z4735⟩,⟨⟨(R u7 Z720 7),(R (R Z5816 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1950 u46 46),Z7027,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2899 u64 64),Z4923⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5308,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),Z6268,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2237,Z7607,Z2237,Z2237⟩,Z3386⟩,⟨⟨(R u65 Z424 65),Z5426,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1410 28),Z6714,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2475 u46 46) u64 64),Z3758⟩,⟨⟨Z576,(R (R Z5646 u63 63) u127 127),Z576,Z576⟩,⟨(R u103 Z1803 103),Z6858,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u36 (R u20 Z2686 20) 36),Z4790⟩,⟨⟨(R u1 Z823 1),(R (R Z5851 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z7146,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u57 Z2945 57),Z4975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5338,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),Z6356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z7769,Z2254,Z2254⟩,Z3475⟩,⟨⟨Z476,(R (R Z5480 u63 63) u127 127),Z476,Z476⟩,⟨(R u62 Z1509 62),Z6745,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u121 (R u114 Z2542 114) 121),Z3826⟩,⟨⟨Z631,(R (R Z5746 u63 63) u127 127),Z631,Z631⟩,⟨(R u36 Z1831 36),Z6884,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2766,Z4828⟩,⟨⟨(R u114 Z908 114),Z5980,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u103 Z2058 103),Z7226,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u62 (R u57 Z2971 57) 62),(R Z5034 u109 109)⟩⟩,⟨⟨⟨Z267,Z5371,Z267,Z267⟩,⟨Z1341,Z6472,Z1341,Z1341⟩,⟨Z2284,Z7830,Z2284,Z2284⟩,Z3620⟩,⟨⟨Z492,Z5540,Z492,Z492⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z6786 u80 80),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R (R u114 Z2612 114) u122 122),Z3868⟩,⟨⟨(R Z678 u46 46),(R (R Z5782 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1894 u39 39),Z6919,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z2812 126),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z6048,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z2157 u46 46),Z7324,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3071,(R Z5214 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5273,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6188,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2207,Z7498,Z2207,Z2207⟩,Z3319⟩,⟨⟨(R u7 Z338 7),Z5410,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1397 28),Z6672,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2402,Z3716⟩,⟨⟨Z551,Z5608,Z551,Z551⟩,⟨Z1743,Z6816,Z1743,Z1743⟩,Z2663,Z4741⟩,⟨⟨Z770,(R Z5828 u109 109),Z770,Z770⟩,⟨Z1959,Z7054,Z1959,Z1959⟩,(R u88 Z2908 88),Z4935⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z6284,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,Z7616,Z2241,Z2241⟩,Z3425⟩,⟨⟨(R u65 Z431 65),Z5441,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6723,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,(R (R Z2480 u46 46) u64 64),Z3762⟩,⟨⟨(R Z594 u80 80),Z5714,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u36 Z1819 36),Z6865,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u114 Z2703 114),Z4797⟩,⟨⟨(R u65 Z847 65),(R (R Z5868 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z7158,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R u121 Z2954 121),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z5343,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u121 Z1277 121),Z6392,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2259 36),Z7799,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3517⟩,⟨⟨Z480,(R Z5486 u109 109),Z480,Z480⟩,⟨(R u62 Z1516 62),Z6756,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u121 Z2550 121),Z3831⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5750,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u36 Z1835 36),Z6888,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2771,Z4849⟩,⟨⟨(R u20 Z926 20),Z6004,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2082 u72 72) u100 100),Z7268,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u57 Z3021 57),Z5052⟩⟩,⟨⟨⟨Z290,Z5375,Z290,Z290⟩,⟨Z1358,Z6488,Z1358,Z1358⟩,⟨Z2291,Z7843,Z2291,Z2291⟩,Z3653⟩,⟨⟨Z515,Z5552,Z515,Z515⟩,⟨(R u1 Z1663 1),(R Z6790 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2632,Z3876⟩,⟨⟨Z696,Z5786,Z696,Z696⟩,⟨(R u103 Z1900 103),Z6928,(R u103 Z1900 103),(R u103 Z1900 103)⟩,(R u126 Z2818 126),(R Z4881 u109 109)⟩,⟨⟨Z1023,Z6076,Z1023,Z1023⟩,⟨Z2163,Z7372,Z2163,Z2163⟩,(R (R Z3121 u92 92) u122 122),Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5284 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1103 88),Z6216,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2217,Z7557,Z2217,Z2217⟩,Z3328⟩,⟨⟨Z387,(R (R Z5414 u63 63) u127 127),Z387,Z387⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6688,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,(R (R Z2427 u39 39) u63 63),Z3722⟩,⟨⟨Z557,(R Z5617 u109 109),Z557,Z557⟩,⟨Z1756,Z6827,Z1756,Z1756⟩,Z2671,Z4769⟩,⟨⟨Z779,(R Z5835 u109 109),Z779,Z779⟩,⟨Z1971,Z7064,Z1971,Z1971⟩,(R u88 Z2917 88),Z4945⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5319 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u87 87) 88),(R Z6304 u80 80),(R u88 (R (R Z1230 u84 84) u87 87) 88),(R u88 (R (R Z1230 u84 84) u87 87) 88)⟩,⟨Z2246,Z7627,Z2246,Z2246⟩,Z3445⟩,⟨⟨Z453,Z5460,Z453,Z453⟩,⟨Z1461,Z6729,Z1461,Z1461⟩,(R (R Z2504 u80 80) u128 128),Z3789⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5723,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u36 Z1823 36),Z6872,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2731,Z4811⟩,⟨⟨(R u65 Z854 65),(R (R Z5872 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z2024 103),Z7170,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 Z2958 121),Z5010⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z5349,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u28 Z1300 28),Z6424,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2269,Z7809,Z2269,Z2269⟩,Z3531⟩,⟨⟨Z484,(R (R Z5502 u63 63) u127 127),Z484,Z484⟩,⟨Z1553,Z6762,Z1553,Z1553⟩,(R u114 Z2592 114),Z3854⟩,⟨⟨Z654,Z5757,Z654,Z654⟩,⟨(R u36 Z1839 36),Z6894,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u62 Z2786 62),Z4856⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6020,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2095 57),Z7284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3034 57),Z5194⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5381 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1384,Z6584,Z1384,Z1384⟩,⟨Z2310,Z7848,Z2310,Z2310⟩,Z3663⟩,⟨⟨Z523,(R (R (R Z5565 u63 63) u109 109) u127 127),Z523,Z523⟩,⟨(R u65 Z1692 65),Z6799,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2638,Z3881⟩,⟨⟨(R Z703 u94 94),(R Z5794 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1924,(R Z6939 u80 80),Z1924,Z1924⟩,(R (R Z2850 u39 39) u63 63),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z1044,Z6100,Z1044,Z1044⟩,⟨Z2173,(R Z7418 u80 80),Z2173,Z2173⟩,(R u62 (R u57 Z3130 57) 62),Z5240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5260 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1056,Z6144,Z1056,Z1056⟩,⟨(R Z2185 u122 122),(R Z7468 u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z304 7),(R Z5392 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1389 u92 92),Z6632,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2388 126),Z3696⟩,⟨⟨(R Z543 u67 67),Z5582,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u65 Z1703 65),Z6806,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2652,(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),Z5812,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1945 u46 46),Z6967,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R Z2873 u87 87) u127 127),(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5297 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1115 88),Z6244,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2228,Z7601,Z2228,Z2228⟩,Z3382⟩,⟨⟨(R u65 Z418 65),Z5420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1407 28),Z6708,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2461,Z3739⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u36 Z1773 36),Z6852,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u36 Z2683 36),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z811,Z5848,Z811,Z811⟩,⟨Z1976,(R Z7077 u80 80),Z1976,Z1976⟩,(R u57 Z2936 57),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,Z5333,Z87,Z87⟩,⟨(R u57 Z1242 57),(R Z6340 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2251 36),Z7662,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3469⟩,⟨⟨Z470,(R (R Z5472 u63 63) u127 127),Z470,Z470⟩,⟨(R Z1497 u94 94),Z6741,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u121 (R u114 Z2535 114) 121),Z3808⟩,⟨⟨Z620,Z5734,Z620,Z620⟩,⟨(R u36 Z1828 36),Z6879,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2758,Z4819⟩,⟨⟨(R u114 Z897 114),Z5968,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z2044,Z7221,Z2044,Z2044⟩,(R u121 Z2963 121),(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5366,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6460,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2278,Z7825,Z2278,Z2278⟩,Z3610⟩,⟨⟨Z489,Z5517,Z489,Z489⟩,⟨Z1580,(R Z6779 u80 80),Z1580,Z1580⟩,(R (R u114 Z2608 114) u122 122),Z3862⟩,⟨⟨Z663,Z5772,Z663,Z663⟩,⟨Z1879,Z6899,Z1879,Z1879⟩,(R u126 Z2806 126),Z4861⟩,⟨⟨(R u20 Z973 20),(R Z6041 u80 80),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2125 121),(R Z7300 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3059 121),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5265,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6172,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2189,(R Z7486 u80 80),Z2189,Z2189⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5400,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1393,Z6656,Z1393,Z1393⟩,(R u126 Z2394 126),Z3712⟩,⟨⟨Z547,Z5604,Z547,Z547⟩,⟨(R u36 Z1713 36),Z6813,(R u36 Z1713 36),(R u36 Z1713 36)⟩,Z2660,Z4736⟩,⟨⟨(R u7 Z722 7),(R Z5819 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1952,Z7034,Z1952,Z1952⟩,(R (R Z2900 u24 24) u64 64),(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5309 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),Z6272,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2238,Z7608,Z2238,Z2238⟩,Z3388⟩,⟨⟨(R u65 Z427 65),Z5427,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z6715,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,(R (R Z2477 u46 46) u64 64),Z3759⟩,⟨⟨Z581,(R (R Z5649 u63 63) u127 127),Z581,Z581⟩,⟨Z1805,Z6859,Z1805,Z1805⟩,(R u114 Z2693 114),Z4792⟩,⟨⟨(R u65 Z840 65),(R (R Z5852 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z7147,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u57 Z2946 57),Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5339 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),Z6376,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z7771,Z2255,Z2255⟩,Z3501⟩,⟨⟨Z477,(R Z5481 u109 109),Z477,Z477⟩,⟨(R u62 Z1510 62),Z6748,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 Z2544 121),Z3827⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5747,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u36 Z1832 36),Z6885,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2767,Z4831⟩,⟨⟨(R u114 Z909 114),Z5984,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u103 Z2059 103),Z7261,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z5035 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5372 u63 63) u127 127),Z268,Z268⟩,⟨(R u28 Z1346 28),Z6476,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2287,Z7832,Z2287,Z2287⟩,Z3645⟩,⟨⟨Z497,(R (R Z5541 u63 63) u127 127),Z497,Z497⟩,⟨Z1606,(R Z6787 u80 80),Z1606,Z1606⟩,Z2613,Z3873⟩,⟨⟨Z683,Z5783,Z683,Z683⟩,⟨(R Z1895 u39 39),Z6920,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u126 Z2813 126),Z4869⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z6052,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R Z2159 u46 46),Z7326,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3092 u64 64),Z5215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5275,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z6200,Z1076,Z1076⟩,⟨Z2210,Z7499,Z2210,Z2210⟩,Z3320⟩,⟨⟨(R u7 Z339 7),(R (R Z5411 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1398 28),Z6677,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2414,Z3718⟩,⟨⟨(R u28 Z552 28),Z5610,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u114 Z1744 114),Z6817,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2664,Z4742⟩,⟨⟨Z771,(R (R (R Z5831 u63 63) u109 109) u127 127),Z771,Z771⟩,⟨Z1961,Z7055,Z1961,Z1961⟩,(R u88 Z2911 88),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z6288,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z7621,Z2242,Z2242⟩,Z3427⟩,⟨⟨Z436,(R (R Z5442 u63 63) u127 127),Z436,Z436⟩,⟨Z1447,Z6724,Z1447,Z1447⟩,Z2481,Z3763⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5715,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u36 Z1820 36),Z6867,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2717 u84 84) u100 100),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z5869,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z7163,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R u121 Z2955 121),Z5005⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z5344 u109 109),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1279 121),Z6400,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2260 36),Z7801,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3519⟩,⟨⟨Z481,(R (R (R Z5487 u63 63) u109 109) u127 127),Z481,Z481⟩,⟨(R u62 Z1518 62),Z6757,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u121 Z2551 121),Z3833⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5751 u63 63) u127 127),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1836 36),Z6889,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u62 Z2774 62),Z4850⟩,⟨⟨Z943,Z6008,Z943,Z943⟩,⟨Z2083,Z7273,Z2083,Z2083⟩,(R u57 Z3022 57),(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,Z5378,Z291,Z291⟩,⟨Z1378,Z6492,Z1378,Z1378⟩,⟨(R Z2292 u100 100),Z7844,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3654⟩,⟨⟨Z518,(R (R Z5558 u63 63) u127 127),Z518,Z518⟩,⟨(R u1 Z1666 1),(R Z6791 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2634,Z3877⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5787 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1903,(R Z6932 u80 80),Z1903,Z1903⟩,Z2825,(R (R (R Z4882 u63 63) u109 109) u127 127)⟩,⟨⟨Z1027,Z6084,Z1027,Z1027⟩,⟨Z2164,Z7378,Z2164,Z2164⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),Z5232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5288 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1105 88),Z6224,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2219,Z7561,Z2219,Z2219⟩,Z3335⟩,⟨⟨(R u1 Z389 1),Z5415,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6691,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,(R u103 Z2432 103),Z3733⟩,⟨⟨(R u28 Z558 28),Z5618,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u114 Z1757 114),Z6828,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u36 Z2672 36),Z4770⟩,⟨⟨Z781,(R (R (R Z5836 u63 63) u109 109) u127 127),Z781,Z781⟩,⟨Z1972,(R Z7068 u80 80),Z1972,Z1972⟩,(R u88 Z2920 88),Z4949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5320,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u87 87) 88),(R Z6316 u80 80),(R u88 (R (R (R Z1231 u72 72) u84 84) u87 87) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u87 87) 88)⟩,⟨(R u36 Z2247 36),Z7628,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3447⟩,⟨⟨Z456,Z5461,Z456,Z456⟩,⟨Z1472,Z6731,Z1472,Z1472⟩,(R (R Z2505 u80 80) u128 128),Z3801⟩,⟨⟨Z599,(R (R Z5724 u63 63) u127 127),Z599,Z599⟩,⟨(R u36 Z1824 36),Z6874,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2735,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z5906,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,Z7175,Z2030,Z2030⟩,(R u121 Z2959 121),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),Z5350,(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u28 Z1302 28),Z6428,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2271,Z7810,Z2271,Z2271⟩,Z3564⟩,⟨⟨Z485,(R (R Z5505 u63 63) u127 127),Z485,Z485⟩,⟨Z1554,(R Z6764 u80 80),Z1554,Z1554⟩,(R u114 Z2596 114),Z3858⟩,⟨⟨Z655,Z5759,Z655,Z655⟩,⟨(R u36 Z1842 36),Z6895,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R u62 Z2787 62),Z4857⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6024,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2112 121),Z7290,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3046 121),Z5197⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5382 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1385,Z6592,Z1385,Z1385⟩,⟨(R Z2316 u46 46),Z7849,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3670⟩,⟨⟨Z529,Z5570,Z529,Z529⟩,⟨(R u65 Z1694 65),Z6801,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2643,Z4393⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1925,(R Z6942 u80 80),Z1925,Z1925⟩,Z2852,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z1046,Z6104,Z1046,Z1046⟩,⟨Z2175,(R Z7419 u80 80),Z2175,Z2175⟩,(R u62 (R u57 Z3131 57) 62),Z5243⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24132 ok24132)
