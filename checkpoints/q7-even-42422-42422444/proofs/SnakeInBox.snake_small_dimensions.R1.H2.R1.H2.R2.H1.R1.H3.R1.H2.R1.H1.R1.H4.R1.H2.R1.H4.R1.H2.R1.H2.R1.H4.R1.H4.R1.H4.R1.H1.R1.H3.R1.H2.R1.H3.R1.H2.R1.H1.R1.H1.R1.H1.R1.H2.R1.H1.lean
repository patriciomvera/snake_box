import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s32710 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 774704906270769180) (lf 548869) (lf 548869)) (node (lf 3825508361) (lf 954875279242330188) (lf 3825508361) (lf 3825508361)) (node (lf 114912724082885) (lf 1103500668310323256) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577650871) (lf 999903577189629974) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552966797) (lf 7822284272944942678060) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 126451891126374) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109380) (lf 84664140349448) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3309867) (lf 8781442903887011250214) (lf 3309867) (lf 3309867))) (node (node (lf 954848892909928580) (lf 1026919679140855860) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532537) (lf 1130496974890811412) (lf 532537) (lf 532537)) (node (lf 123160269275294) (lf 999900278654697480) (lf 123160269275294) (lf 123160269275294)) (lf 3375461)) (node (node (lf 6375858207) (lf 123151745499194) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 134704670638112) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 747678904554274836) (lf 15906676941) (lf 15906676941)) (lf 9329115194))) (node (node (node (lf 1335435) (lf 864776896402423836) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 8265105231896812109908) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 1130522266879852612) (lf 7449731147) (lf 7449731147)) (node (lf 794689) (lf 891797393312579610) (lf 794689) (lf 794689))) (node (node (lf 1695883) (lf 963864886311043116) (lf 1695883) (lf 1695883)) (node (lf 1387139475112869924) (lf 138000118136840) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122609976631495) (lf 765696601867108360) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522871) (lf 7674728336952530599984) (lf 3522871) (lf 3522871))) (node (node (lf 5972877321) (lf 864791191127326774) (lf 5972877321) (lf 5972877321)) (node (lf 69823350956087) (lf 16844587030) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 1071971067906097160) (lf 15504023779) (lf 15504023779)) (lf 3342703)) (node (node (lf 3422871587) (lf 963875879145504832) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 1130514568150859812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040960209) (lf 738671705165398036) (lf 16040960209) (lf 16040960209)) (lf 954875280248963148))) (node (node (node (lf 11074117765) (lf 954848890963263516) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 117656200626262) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 1130534361910591562) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293453) (lf 936856480001851424) (lf 3293453) (lf 3293453))) (node (node (lf 3288604689) (lf 7896026217641687826484) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 138003608223752) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 891802890870751240) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260743) (lf 7969930297422576746566) (lf 3260743) (lf 3260743))) (node (node (lf 50031738724379) (lf 1008906380545622070) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953509409) (lf 134704670638102) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676933) (lf 882782497342144524) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 55528894341157) (lf 1008911877701107776) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 1130517866820010022) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023669) (lf 7305658332095684329492) (lf 2023669) (lf 2023669)) (lf 9329115226))) (node (node (node (lf 352267) (lf 85770363666460) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 126451891093594) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 936825693675814920) (lf 5704933395) (lf 5704933395)) (node (lf 3326235) (lf 7305739405685070168100) (lf 3326235) (lf 3326235))) (node (node (lf 12013756563) (lf 98964100153396) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287311014) (lf 1103490769752735756) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1558297154224275482) (lf 882798990016725000) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391829)) (node (node (lf 1279038238836817932) (lf 6040387642) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 1130517866014703642) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 891789696731185164) (lf 15503777959) (lf 15503777959)) (lf 98965375369268)) (node (node (lf 88859811120685952352403462) (lf 116556688949320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1130534359763107882) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007269) (lf 855768595756695574) (lf 2007269) (lf 2007269)) (lf 126452897874022)))) (node (node (node (node (lf 548899) (lf 810733702887145500) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 112158239834188) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1103490773108179006) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007277) (lf 972885277557686294) (lf 2007277) (lf 2007277))) (node (node (lf 7527046286980976582794) (lf 864785694508711980) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460881) (lf 137998104625160) (lf 12953460881) (lf 12953460881)) (node (lf 1761367) (lf 93461307113480) (lf 1761367) (lf 1761367)) (node (lf 3522861) (lf 7674728331454972461094) (lf 3522861) (lf 3522861))) (node (node (lf 954862087519248516) (lf 98964100431924) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565532897460) (lf 1130507970007253012) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338129) (lf 909834881834975240) (lf 6510338129) (lf 6510338129)) (lf 3506533)) (node (node (lf 122058542669978) (lf 8456454202) (lf 122058542669978) (lf 122058542669978)) (node (lf 125908377182341) (lf 1103473179177041956) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 891794094777614356) (lf 69826438324327) (lf 69826438324327)) (lf 1026926277485690944))) (node (node (node (lf 1597603) (lf 963856087936204828) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 8412724220483030745172) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1130514570432561222) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 7010501423015074758682) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 94566053789740) (lf 1433759) (lf 1433759)) (node (lf 1387139475112755220) (lf 138001057775624) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1108004270019068102) (lf 96760244731912) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3473723) (lf 7969930285327948841008) (lf 3473723) (lf 3473723))) (node (node (lf 5972959253) (lf 100063611781174) (lf 5972959253) (lf 5972959253)) (node (lf 96114251522628260181950494) (lf 138000520839190) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 666609712812425228) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 12013838499) (lf 918839885556187200) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 1130525563267301412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941713) (lf 828743699054985236) (lf 1941713) (lf 1941713)) (lf 112159515148364))) (node (node (node (lf 13221798021) (lf 963856090218020892) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1026938371241181270) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1130534362850115672) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3244303) (lf 972886377069330464) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 98963160514612) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 1103466580496564236) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 1071946878649925640) (lf 5973385289) (lf 5973385289)) (lf 3457353)) (node (node (lf 85232590957989897477251082) (lf 1035927978309894198) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567408) (lf 138004682096662) (lf 12953567408) (lf 12953567408)) (node (lf 9003074083391570215076) (lf 6125012663782550487052) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 126452897726475)) (node (node (lf 99517413499013) (lf 1026926276613275712) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460469257547055112) (lf 1130525563401519142) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007219) (lf 7674674278363839266836) (lf 2007219) (lf 2007219)) (lf 1035951068658057312))) (node (node (node (lf 1400971) (lf 8264952087519248678956) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 8456699994) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 738671705165299720) (lf 14295916691) (lf 14295916691)) (node (lf 3178785) (lf 7674728330355460833316) (lf 3178785) (lf 3178785))) (node (node (lf 3557007381) (lf 918833288083767348) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 1130517865075179532) (lf 3825655861) (lf 3825655861)) (node (lf 53332690034775) (lf 828759092217905160) (lf 53332690034775) (lf 53332690034775)) (lf 3539285)) (node (node (lf 86321998758028) (lf 8456306746) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 137999849668640) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 7453223273088327909388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98964502642699)) (node (node (lf 1035923583015338118) (lf 7114276936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 1103490772168654896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523817079) (lf 101158828113942) (lf 8523817079) (lf 8523817079)) (lf 126452293746699)))) (node (node (node (node (lf 1204357) (lf 819740902544556060) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1008918475173527628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027648652) (lf 1130522266477199422) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523604031) (lf 936859778536783894) (lf 8523604031) (lf 8523604031))) (node (node (lf 647215) (lf 94566456295468) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 16844505096) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 107756703105032) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391797) (lf 7969930279830390702118) (lf 3391797) (lf 3391797))) (node (node (lf 2214780949) (lf 100061598400566) (lf 2214780949) (lf 2214780949)) (node (lf 12886417588) (lf 1130512368053829652) (lf 12886417588) (lf 12886417588)) (node (lf 123709958062288) (lf 1071964470836232200) (lf 123709958062288) (lf 123709958062288)) (lf 3359083)) (node (node (lf 4362346513) (lf 125352782102586) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 1103478676735262756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291535) (lf 999880487445118996) (lf 69826438291535) (lf 69826438291535)) (lf 105562176995392))) (node (node (node (lf 4630585349) (lf 85769960620060) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510409228) (lf 1026937271729553492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 1130522267014070342) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 747687700647411744) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 1026915281094344748) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 134703462531080) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 114354578259976) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277119) (lf 7674737348549831868472) (lf 3277119) (lf 3277119))) (node (node (lf 5972959241) (lf 954863184614424630) (lf 5972959241) (lf 5972959241)) (node (lf 105565935550622) (lf 138001460477974) (lf 105565935550622) (lf 105565935550622)) (node (lf 195719848542244) (lf 7010429357724455305228) (lf 195719848542244) (lf 195719848542244)) (lf 3408249)) (node (node (lf 15235080355) (lf 954868682575216704) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 1130500274633703462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857723101360) (lf 936830091722489876) (lf 130857723101360) (lf 130857723101360)) (lf 1008923970718318603))) (node (node (node (lf 319495) (lf 1008892086491807772) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 117656200757334) (lf 7449485359) (lf 7449485359)) (node (lf 15101206733) (lf 76967961526280) (lf 15101206733) (lf 15101206733)) (node (lf 3211543) (lf 6789149506826970382372) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 7527136372163099492404) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1130493675819008012) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 882796790993436680) (lf 8120901705) (lf 8120901705)) (lf 3342667)) (node (node (lf 85772310036618) (lf 954868679756480570) (lf 85772310036618) (lf 85772310036618)) (node (lf 4765294659) (lf 1130494776270176282) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 7305604284502109274124) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85771235835932)) (node (node (lf 810742502000967812) (lf 105561572851776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033081294923) (lf 1130504672948715562) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 7674728321559367811092) (lf 2023603) (lf 2023603)) (lf 123154363039840))) (node (node (node (lf 80999653353768227677749252) (lf 819749697295401004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1035951068054077536) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 828743699054886920) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326241) (lf 7969930278730879074340) (lf 3326241) (lf 3326241))) (node (node (lf 99516339626131) (lf 954862085505450036) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639543) (lf 137998641578004) (lf 8120639543) (lf 8120639543)) (node (lf 69825364451415) (lf 936845484885409800) (lf 69825364451415) (lf 69825364451415)) (lf 3440987)) (node (node (lf 2214846487) (lf 112158239719482) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 138001057775648) (lf 46734412161093) (lf 46734412161093)) (node (lf 58830516477995) (lf 7674638245168773726220) (lf 58830516477995) (lf 58830516477995)) (lf 100064887128118)) (node (node (lf 3288653861) (lf 123153758814280) (lf 3288653861) (lf 3288653861)) (node (lf 113263322349706) (lf 1130522265537675312) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800679) (lf 765702099425329174) (lf 8523800679) (lf 8523800679)) (lf 8456585227)))) (node (node (node (node (lf 1204359) (lf 85770363158556) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 1035940072937799756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1130512371275055172) (lf 6376005711) (lf 6376005711)) (node (lf 1040481) (lf 765696601867157530) (lf 1040481) (lf 1040481))) (node (node (lf 1433745) (lf 918828889097732140) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 134701180551176) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 118753161560072) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522869) (lf 8191264189316566958122) (lf 3522869) (lf 3522869))) (node (node (lf 2214780937) (lf 100064014319670) (lf 2214780937) (lf 2214780937)) (node (lf 1414162721943142426) (lf 1130525562193559572) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101264080) (lf 1071965570347876360) (lf 15101264080) (lf 15101264080)) (lf 3506539)) (node (node (lf 1335331) (lf 8053932090) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 1130507971080994852) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911055) (lf 7010456383720266088468) (lf 16040911055) (lf 16040911055)) (lf 123154362794056))) (node (node (node (lf 2483200005) (lf 918820093944234012) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 116556689129556) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1130534361642156102) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 792724797103849504) (lf 3178765) (lf 3178765))) (node (node (lf 5435957261) (lf 94566456573996) (lf 5435957261) (lf 5435957261)) (node (lf 1098977826827436180) (lf 138002668584968) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288983) (lf 765702099425329160) (lf 6510288983) (lf 6510288983)) (node (lf 3178821) (lf 7674737355146901635140) (lf 3178821) (lf 3178821))) (node (node (lf 1269787) (lf 100062672404534) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 138001997414422) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 7674512144379207122956) (lf 15906676963) (lf 15906676963)) (lf 3506553)) (node (node (lf 1351717) (lf 105560230543424) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1103490771497566246) (lf 48933703852103) (lf 48933703852103)) (node (lf 811091) (lf 6789140490831622602772) (lf 811091) (lf 811091)) (lf 117656200593419))) (node (node (node (lf 139273) (lf 1035913684256079900) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 123153758814298) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 828739301008310280) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3522841) (lf 6789194542823244169252) (lf 3522841) (lf 3522841))) (node (node (lf 5570256915) (lf 8486367063997741006900) (lf 5570256915) (lf 5570256915)) (node (lf 855785096552530086) (lf 1130504670935449612) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15034163414) (lf 972868784883023880) (lf 15034163414) (lf 15034163414)) (lf 3178833)) (node (node (lf 18143888236557) (lf 105560230330426) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644359235) (lf 1130507970409906202) (lf 6644359235) (lf 6644359235)) (node (lf 16040911047) (lf 747674506507845644) (lf 16040911047) (lf 16040911047)) (lf 85771236081692)) (node (node (lf 8412526040113556504708) (lf 112158642372680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 1130514568553513002) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 8191246162823429537812) (lf 1859795) (lf 1859795)) (lf 125353386246244))) (node (node (node (lf 95118293082253) (lf 94565114003500) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 1035953266674679908) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 936830091722391560) (lf 119311307530437) (lf 119311307530437)) (node (lf 3408169) (lf 6789194543922755797030) (lf 3408169) (lf 3408169))) (node (node (lf 117108525670533) (lf 98964502954036) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 137998641659924) (lf 66524816023605) (lf 66524816023605)) (node (lf 123710025162959) (lf 891813885987192840) (lf 123710025162959) (lf 123710025162959)) (lf 3162463)) (node (node (lf 4228112411) (lf 117653784674362) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 138001997414432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630361895557480490) (lf 7305793435686459179020) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126453166161978)) (node (node (lf 3288653833) (lf 8053932104) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 1103486374658949176) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 792726996127137814) (lf 7986798647) (lf 7986798647)) (lf 9329164408))))) (node (node (node (node (node (lf 548871) (lf 7084360458003596869660) (lf 548871) (lf 548871)) (node (lf 3825606665) (lf 954875279644983372) (lf 3825606665) (lf 3825606665)) (node (lf 114912724082829) (lf 1130522266074546232) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805122822326) (lf 891820483057057814) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6346382602072256233604) (lf 8265006130714777223212) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 126452293779558) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109332) (lf 2147663880) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3326251) (lf 7453313359374526644262) (lf 3326251) (lf 3326251))) (node (node (lf 954862087519248530) (lf 1026919679543509044) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705081) (lf 1130500273425743892) (lf 8120705081) (lf 8120705081)) (node (lf 122609909481630) (lf 1071957873766367240) (lf 122609909481630) (lf 122609909481630)) (lf 3391845)) (node (node (lf 12819095707) (lf 126450683035706) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 138003205521440) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 792714901499068436) (lf 15906676909) (lf 15906676909)) (lf 9060728890))) (node (node (node (lf 1597579) (lf 8412580074508629049372) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 963886876543598676) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130525565414785092) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 936833390257373210) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 963864886713696300) (lf 1302663) (lf 1302663)) (node (lf 1387139475112869908) (lf 134701985955848) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076798002144061571270) (lf 855768595756695560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3359035) (lf 7969876242132420296752) (lf 3359035) (lf 3359035))) (node (node (lf 5973155863) (lf 864791192066850870) (lf 5973155863) (lf 5973155863)) (node (lf 69823216705591) (lf 137999715434518) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 999917870841004040) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 6644097059) (lf 105561169920064) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 1103496268921569316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958097) (lf 747678904554356756) (lf 1958097) (lf 1958097)) (lf 1026932874287022156))) (node (node (node (lf 13221601413) (lf 954848891365916700) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 1008923972329013334) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 1103500669920936016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326221) (lf 972885277557686304) (lf 3326221) (lf 3326221))) (node (node (lf 5436088337) (lf 8412535051706494795828) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 138004682096648) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 909817289648668680) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293511) (lf 8781587038866296668234) (lf 3293511) (lf 3293511))) (node (node (lf 50031738740763) (lf 1026920778652483638) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 138003205521430) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 909804095509020684) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 99517413499043) (lf 1008911878103760960) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 1103500667102363686) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 7674593213570546450452) (lf 2056437) (lf 2056437)) (lf 9060728922))) (node (node (node (lf 614411) (lf 6715425585324827770924) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 126452293746778) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 81365337014280) (lf 6107619411) (lf 6107619411)) (node (lf 3375389) (lf 7674674287159932289060) (lf 3375389) (lf 3375389))) (node (node (lf 14161240211) (lf 98964502806580) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 1130512367516958732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224209946) (lf 936842186350477320) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424597)) (node (node (lf 86322065875085) (lf 123151745351738) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1130525562596212762) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 936825693675978764) (lf 127008828350631) (lf 127008828350631)) (lf 1026919680415924276)) (node (node (lf 127005875298467) (lf 1008923970718318664) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1130504673351368752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007253) (lf 999883785980035094) (lf 2007253) (lf 2007253)) (lf 126451891093515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733703289798684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 112158642487372) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697860) (lf 1130512370872401982) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16779215084) (lf 999906875724562454) (lf 16779215084) (lf 16779215084))) (node (node (lf 7527046286980775231620) (lf 864785694911365164) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864788446912544912) (lf 134700106678280) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 96760244649992) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211569) (lf 7969876236634862157862) (lf 3211569) (lf 3211569))) (node (node (lf 3691241495) (lf 98964503085108) (lf 3691241495) (lf 3691241495)) (node (lf 105565532897460) (lf 1103489670777962516) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332689952801) (lf 936856480001851400) (lf 53332689952801) (lf 53332689952801)) (lf 3539301)) (node (node (lf 2214846493) (lf 123153356161082) (lf 2214846493) (lf 2214846493)) (node (lf 1026937276964839618) (lf 1130494776941264932) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076833871) (lf 909808493555531796) (lf 61030076833871) (lf 61030076833871)) (lf 105562176946240))) (node (node (node (lf 7158066364012550996100) (lf 85767947354140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1008922872817385556) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1103496271203270726) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 6272640667264605274138) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 8412724198492798189612) (lf 1695903) (lf 1695903)) (node (lf 101716973740197) (lf 138001460477960) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568621101254) (lf 101158828113928) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3506491) (lf 7305793459875714990136) (lf 3506491) (lf 3506491))) (node (node (lf 3825377289) (lf 100064014434358) (lf 3825377289) (lf 3825377289)) (node (lf 106115691372719) (lf 134702522892310) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 6051198665889813790732) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473779)) (node (node (lf 15235063971) (lf 7896161332227578953792) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1130534359360454692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941681) (lf 855765297221861396) (lf 1941681) (lf 1941681)) (lf 1026937272333533268))) (node (node (node (lf 1105927) (lf 963856090620674076) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1035945570093285462) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1130534363252768862) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260687) (lf 972891874627551264) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 98964100038708) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1130488178260787212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 765703198936973320) (lf 8120901717) (lf 8120901717)) (lf 3490121)) (node (node (lf 85232590957989897410068490) (lf 100063612059702) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 134700509429786) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 6272586616372495335436) (lf 1892455) (lf 1892455)) (lf 810733704162213916)) (node (node (lf 125906229502117) (lf 1035933475465379904) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460473106039095304) (lf 1130534359494672422) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2056439) (lf 7969822183543728963604) (lf 2056439) (lf 2056439)) (lf 123154362990688))) (node (node (node (lf 1663115) (lf 810742498980167724) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1026943868396666976) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 747678904554258440) (lf 14430134467) (lf 14430134467)) (node (lf 3211553) (lf 7969876235535350530084) (lf 3211553) (lf 3211553))) (node (node (lf 5704491029) (lf 918833288486420532) (lf 5704491029) (lf 5704491029)) (node (lf 66524279136309) (lf 1130525561656688652) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034767) (lf 882802288551657480) (lf 53332690034767) (lf 53332690034767)) (lf 3424599)) (node (node (lf 10537304204) (lf 954875276826345530) (lf 10537304204) (lf 10537304204)) (node (lf 15235375299) (lf 138000118136864) (lf 15235375299) (lf 15235375299)) (node (lf 1892581) (lf 8781388846397831544844) (lf 1892581) (lf 1892581)) (lf 918834388870463542)) (node (node (lf 1035927981061849222) (lf 8053801032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 1130512369932877872) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 108856349032470) (lf 8121147495) (lf 8121147495)) (lf 8053932043)))) (node (node (node (node (lf 1335429) (lf 85766739279900) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 1026932873280389196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1130525565012131902) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 972891874627551254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 7822338316140471222316) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 137999044263944) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 108856348950536) (lf 65426780905495) (lf 65426780905495)) (node (lf 3424565) (lf 6789194546121779052586) (lf 3424565) (lf 3424565))) (node (node (lf 1543675913) (lf 1035927976698921014) (lf 1543675913) (lf 1543675913)) (node (lf 34638576050203) (lf 1130514567077117972) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101313240) (lf 936857579513495560) (lf 15101313240) (lf 15101313240)) (lf 3391851)) (node (node (lf 6509830161) (lf 126450951569466) (lf 6509830161) (lf 6509830161)) (node (lf 8412670172895966150788) (lf 1130500274499485732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503516619794991923246) (lf 6051225691885624573972) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105561572507659))) (node (node (node (lf 1409392645) (lf 85770363273244) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1035944470581657684) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1103503967784779846) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 765702099425329184) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 1026915281496997932) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319140) (lf 138001997414408) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106603593) (lf 118753161641992) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309887) (lf 7969885253729721565240) (lf 3309887) (lf 3309887))) (node (node (lf 5973155873) (lf 954863185017077814) (lf 5973155873) (lf 5973155873)) (node (lf 105565935485086) (lf 134703328296982) (lf 105565935485086) (lf 105565935485086)) (node (lf 1603336999258325028) (lf 7231790286609372577804) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424633)) (node (node (lf 12013887651) (lf 963875881427320896) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1130504672680280102) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 972858889278324756) (lf 974947) (lf 974947)) (lf 1035945571099918422))) (node (node (node (lf 581639) (lf 1008892086894460956) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 117656200872022) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 738667307118723080) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227927) (lf 7305658340891777351716) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 7822284277342989189172) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 1130494775330652172) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 891803990382395400) (lf 123709622509781) (lf 123709622509781)) (lf 3391821)) (node (node (lf 86871821664394) (lf 105559156588602) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033730115) (lf 1130496975293464602) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 7674539165976971395084) (lf 16040911075) (lf 16040911075)) (lf 1026906486276390940)) (node (node (lf 1026919682631049378) (lf 105561572966464) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 50032947060803) (lf 1130507971483648042) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056419) (lf 7453376399873705295892) (lf 2056419) (lf 2056419)) (lf 123153758814219))) (node (node (node (lf 81000833945388945089052676) (lf 819749698234925100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 123153356243040) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522515988) (lf 882786895388639240) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227943) (lf 6494019617145101828134) (lf 3227943) (lf 3227943))) (node (node (lf 117108525670547) (lf 963869284357554228) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639543) (lf 1103466581033435156) (lf 8120639543) (lf 8120639543)) (node (lf 69825364451359) (lf 972874282441244680) (lf 69825364451359) (lf 69825364451359)) (lf 3473755)) (node (node (lf 4228128799) (lf 112158642372666) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 138001460477984) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098570) (lf 7231952416195958210572) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100064887242806)) (node (node (lf 3825524773) (lf 125352379449416) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 1103503966308384816) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 792723697592205334) (lf 8523800663) (lf 8523800663)) (lf 9329164394)))) (node (node (node (node (lf 1335431) (lf 864776895194464284) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 112158239965260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1103496271069052996) (lf 7449747535) (lf 7449747535)) (node (lf 1040449) (lf 792718200034033690) (lf 1040449) (lf 1040449))) (node (node (lf 1695889) (lf 918828890037256236) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 137999715434504) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 122052099096584) (lf 122610110881991) (lf 122610110881991)) (node (lf 3359031) (lf 7453313364872084783152) (lf 3359031) (lf 3359031))) (node (node (lf 3825475607) (lf 864791190053584950) (lf 3825475607) (lf 3825475607)) (node (lf 1564735) (lf 1130534358286712852) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 936859778536783880) (lf 6913040483) (lf 6913040483)) (lf 3539307)) (node (node (lf 2617548835) (lf 8456585274) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 1103489671851704356) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911023) (lf 7231817312605183361044) (lf 16040911023) (lf 16040911023)) (lf 125353386082376))) (node (node (node (lf 4630683653) (lf 918820094346887196) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 116556689244244) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 1130517869235929162) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 972878680487821344) (lf 3195149) (lf 3195149))) (node (node (lf 2214731785) (lf 94566456688684) (lf 2214731785) (lf 2214731785)) (node (lf 1098979476296204436) (lf 134704670638088) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882121) (lf 792723697592205320) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162439) (lf 7969885260326791331908) (lf 3162439) (lf 3162439))) (node (node (lf 50029859676187) (lf 100063611928630) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356162593) (lf 138002265882646) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 738667307118805004) (lf 15369789637) (lf 15369789637)) (lf 3539321)) (node (node (lf 3557138469) (lf 105561170067520) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453641) (lf 1130512369261789222) (lf 44535120453641) (lf 44535120453641)) (node (lf 811059) (lf 7231862348601457147924) (lf 811059) (lf 811059)) (lf 125353654517850))) (node (node (node (lf 598025) (lf 1035913684658733084) (lf 598025) (lf 598025)) (node (lf 7449468967) (lf 125352379449434) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 882782497342062600) (lf 1728595) (lf 1728595)) (node (lf 3162395) (lf 7305703376888051138596) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 864790091615698996) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1130507969470382092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034163412) (lf 1071947978161569800) (lf 15034163412) (lf 15034163412)) (lf 3211601)) (node (node (lf 15944730714125) (lf 105561169854522) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1130511268944838682) (lf 13356277955) (lf 13356277955)) (node (lf 16040911015) (lf 765688905285763084) (lf 16040911015) (lf 16040911015)) (lf 85771236130844)) (node (node (lf 1026919682631049348) (lf 963886874261880904) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979607107) (lf 1130517867088445482) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763)) (lf 125352379449355))) (node (node (node (lf 112710479126669) (lf 94566053527596) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 125352379498596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 972858889278226440) (lf 119311307530389) (lf 119311307530389)) (node (lf 3522857) (lf 7305703377987562766374) (lf 3522857) (lf 3522857))) (node (node (lf 117110136348821) (lf 8412724202890844700724) (lf 117110136348821) (lf 117110136348821)) (node (lf 466997) (lf 1103472078591655956) (lf 466997) (lf 466997)) (node (lf 123710025162911) (lf 909828284765110280) (lf 123710025162911) (lf 123710025162911)) (lf 3277151)) (node (node (lf 6375596059) (lf 1008923970718318650) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 138002265882656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941733) (lf 8781559983183671934988) (lf 1941733) (lf 1941733)) (lf 9060565050)) (node (node (lf 3825524745) (lf 8456585288) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 1130507972423172152) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 909820588183601174) (lf 7986667575) (lf 7986667575)) (lf 7084324429206577840156))))) (node (node (node (node (node (lf 286739) (lf 7527082315773431414812) (lf 286739) (lf 286739)) (node (lf 1333096278577676296) (lf 963882478497087564) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 130305886871749) (lf 1130525564609478712) (lf 130305886871749) (lf 130305886871749)) (node (lf 1693419988264353848) (lf 909834881834975254) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 7526974222789667537028) (lf 8412580083304722071596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460909) (lf 126452293894246) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 90162369576968) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3440941) (lf 8781478932684030279718) (lf 3440941) (lf 3440941))) (node (node (lf 954862087049461892) (lf 1035926878395613236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 991289) (lf 1103483073708097556) (lf 991289) (lf 991289)) (node (lf 1843297) (lf 972881979022753800) (lf 1843297) (lf 1843297)) (lf 3424613)) (node (node (lf 14966579355) (lf 7114276922) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 138003608223776) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 828743699054903316) (lf 15906480301) (lf 15906480301)) (lf 8456192011))) (node (node (node (lf 1335443) (lf 864776898415689756) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 116556286345300) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130534361507938372) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 6272631660065350516762) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 1035922479141044268) (lf 1433735) (lf 1433735)) (node (lf 11363446580124630417428) (lf 138000520839176) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 999917878962176198) (lf 90162369658888) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3391803) (lf 7674737344151785357360) (lf 3391803) (lf 3391803))) (node (node (lf 2214764553) (lf 864791192469504054) (lf 2214764553) (lf 2214764553)) (node (lf 96111964126363120197550110) (lf 137999849668630) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 1071975465952673800) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 11208532131) (lf 105561572573248) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1130517866685792292) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958065) (lf 765693303332274196) (lf 1958065) (lf 1958065)) (lf 1026932874555457612))) (node (node (node (lf 11074183301) (lf 963856088204754972) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1008923972731666518) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396576851988690042896) (lf 1130525566220091472) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162383) (lf 999906875724562464) (lf 3162383) (lf 3162383))) (node (node (lf 5436219409) (lf 819754096281436212) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 1130484879725854732) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 936838887815544840) (lf 6510288981) (lf 6510288981)) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 1026920779055136822) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624272048) (lf 138003608223766) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369543845) (lf 936825693675896844) (lf 15369543845) (lf 15369543845)) (lf 3408255)) (node (node (lf 125905692565667) (lf 1026926275271098432) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1130522264866586662) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007267) (lf 7231889370199221420052) (lf 2007267) (lf 2007267)) (lf 9329164378))) (node (node (node (lf 1155211) (lf 7084360466799689891884) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8053932122) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 693635708220506120) (lf 14430150867) (lf 14430150867)) (node (lf 3440925) (lf 7969822192339821985828) (lf 3440925) (lf 3440925))) (node (node (lf 945853788618653843) (lf 7822338320538517733428) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1515577) (lf 1130514566540247052) (lf 1515577) (lf 1515577)) (node (lf 1558295504352788506) (lf 972870983906312200) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473749)) (node (node (lf 10537353364) (lf 7114129466) (lf 10537353364) (lf 10537353364)) (node (lf 14161600707) (lf 1130534358689366042) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 6493992581253686394892) (lf 131407143297191) (lf 131407143297191)) (lf 98964099989515)) (node (node (lf 127005875364007) (lf 117655797940296) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455107) (lf 1130507971886301232) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007221) (lf 91262015504406) (lf 2007221) (lf 2007221)) (lf 126453166309478)))) (node (node (node (node (lf 1106053) (lf 819740900128636956) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 8412724216084984234060) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027697804) (lf 1130514569895690302) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735135) (lf 936857579513495574) (lf 8523735135) (lf 8523735135))) (node (node (lf 385041) (lf 963864884029227052) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 137998641561608) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 101158828032008) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309873) (lf 7674737338654227218470) (lf 3309873) (lf 3309873))) (node (node (lf 5838921751) (lf 98964503199796) (lf 5838921751) (lf 5838921751)) (node (lf 12416630964) (lf 1130511268542185492) (lf 12416630964) (lf 12416630964)) (node (lf 6510223393) (lf 972885277557686280) (lf 6510223393) (lf 6510223393)) (lf 3408231)) (node (node (lf 4362346525) (lf 123153758814266) (lf 4362346525) (lf 4362346525)) (node (lf 954875284410613892) (lf 1103475378200330276) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324303) (lf 936830091722407956) (lf 69826438324303) (lf 69826438324303)) (lf 105561169854475))) (node (node (node (lf 872488965) (lf 1035913683047874588) (lf 872488965) (lf 872488965)) (node (lf 1351106279510458404) (lf 1008922873220038740) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966989007) (lf 1130517868967493702) (lf 14966989007) (lf 14966989007)) (node (lf 3285391) (lf 6494019610548032061466) (lf 3285391) (lf 3285391))) (node (node (lf 1695919) (lf 1008900882584829996) (lf 1695919) (lf 1695919)) (node (lf 101716973740181) (lf 134703328296968) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 107756703186952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522875) (lf 7453367412465659838520) (lf 3522875) (lf 3522875))) (node (node (lf 5972860937) (lf 918834387595395126) (lf 5972860937) (lf 5972860937)) (node (lf 106115691372703) (lf 138001057775638) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 6124985642184786214924) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 11476983971) (lf 954868681233039424) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575395639430) (lf 1130496976098770982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906513073) (lf 882786895388737556) (lf 15906513073) (lf 15906513073)) (lf 117656804606038))) (node (node (node (lf 73735) (lf 85769960767516) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 1035945570495938646) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 666609712007053320) (lf 14027448525) (lf 14027448525)) (node (lf 3293455) (lf 6272640672762163413028) (lf 3293455) (lf 3293455))) (node (node (lf 114361021636748) (lf 98964502691892) (lf 114361021636748) (lf 114361021636748)) (node (lf 93696104730989123407855638) (lf 137998104789004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 792724797103849480) (lf 6510288969) (lf 6510288969)) (lf 3195211)) (node (node (lf 711654513434574986) (lf 100064014712886) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953518256) (lf 137999044313114) (lf 12953518256) (lf 12953518256)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231)) (lf 819740903416971292)) (node (node (lf 125905692565637) (lf 1035933475868033088) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460473106039078920) (lf 1130500274902138922) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023651) (lf 7305793440084505690132) (lf 2023651) (lf 2023651)) (lf 123153356161035))) (node (node (node (lf 1155085) (lf 810742499382820908) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1026943868799320160) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 765693303332175880) (lf 14430134419) (lf 14430134419)) (node (lf 3244321) (lf 7674737337554715590692) (lf 3244321) (lf 3244321))) (node (node (lf 5704687637) (lf 8486457135990288580660) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 1130534357749841932) (lf 4362543159) (lf 4362543159)) (node (lf 69825498701915) (lf 891809487940616200) (lf 69825498701915) (lf 69825498701915)) (lf 3359067)) (node (node (lf 1302559) (lf 1035940071326974010) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 138000520839200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1884388) (lf 7231889365801174908940) (lf 1884388) (lf 1884388)) (lf 100064886997046)) (node (node (lf 1035927981531652230) (lf 8456454216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263389532298) (lf 1130514568956166192) (lf 113263389532298) (lf 113263389532298)) (node (lf 8121147479) (lf 118753161642006) (lf 8121147479) (lf 8121147479)) (lf 9329115242)))) (node (node (node (node (lf 1597573) (lf 85769020981276) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1026932873683042380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1130534361105285182) (lf 5436465227) (lf 5436465227)) (node (lf 14093884494345342271550) (lf 738675003700281370) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1187979) (lf 7896125292435443646508) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 16441933832) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 111055640641544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473717) (lf 7453340383171314171946) (lf 3473717) (lf 3473717))) (node (node (lf 3825393685) (lf 100062672142390) (lf 3825393685) (lf 3825393685)) (node (lf 1414164371814629418) (lf 1130517865612050452) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101313232) (lf 972886377069330440) (lf 15101313232) (lf 15101313232)) (lf 3441003)) (node (node (lf 6510092321) (lf 126451891093562) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276964839556) (lf 1103483074781839396) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503584176538449985582) (lf 6125012668180596998164) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 112159246352456))) (node (node (node (lf 2483134469) (lf 7896125283639350624284) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1035944470984310868) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1130525565549002822) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 792723697592205344) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 1035922480349102124) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319124) (lf 138002265882632) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882133) (lf 122052099178504) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 7674755362948341383224) (lf 3350935) (lf 3350935))) (node (node (lf 5973155849) (lf 963870383869182006) (lf 5973155849) (lf 5973155849)) (node (lf 864796144030826654) (lf 138001863180310) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 7305577262904345001996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251)) (node (node (lf 15235113123) (lf 963875881829974080) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1130507971215212582) (lf 48933166964805) (lf 48933166964805)) (node (lf 974931) (lf 6125057704176870785044) (lf 974931) (lf 974931)) (lf 117656804851798))) (node (node (node (lf 1368199) (lf 1026906485001322524) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 1035951066443415642) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 765688905285599240) (lf 14027432081) (lf 14027432081)) (node (lf 3277079) (lf 7969741127546529169444) (lf 3277079) (lf 3277079))) (node (node (lf 1812127763) (lf 7896071253637961613364) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 1130496974353940492) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687700) (lf 909818389160312840) (lf 123159866687700) (lf 123159866687700)) (lf 3457357)) (node (node (lf 1286173) (lf 1026926274868150330) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1130500273828397082) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 8781343810401557757964) (lf 15504007367) (lf 15504007367)) (lf 85771235967004)) (node (node (lf 1026915284114751620) (lf 963882476215304264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829040083011) (lf 1130511270018580522) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056403) (lf 7674737328758622568468) (lf 2056403) (lf 2056403)) (lf 123154631475296))) (node (node (node (lf 81000834017446539126980612) (lf 819749698637578284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 123153758896224) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 891794094777597960) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260711) (lf 6789167522324991524902) (lf 3260711) (lf 3260711))) (node (node (lf 117110136283283) (lf 963869284760207412) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 1130488178797658132) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 1071953475719790600) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490139)) (node (node (lf 6375612447) (lf 116556286296122) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 138001863180320) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098538) (lf 7453313345080875483148) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9328869434)) (node (node (lf 2617548809) (lf 125352782102600) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 1130525564072607792) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 828752495148040214) (lf 8523800631) (lf 8523800631)) (lf 9060728952)))) (node (node (node (node (lf 1597575) (lf 7822284264148849655836) (lf 1597575) (lf 1597575)) (node (lf 95669055742090) (lf 112158642618444) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 1130517868833275972) (lf 5302214727) (lf 5302214727)) (node (lf 991329) (lf 855768595756744730) (lf 991329) (lf 991329))) (node (node (lf 1302667) (lf 918828890439909420) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 134701314785288) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 84664543035400) (lf 135804653084887) (lf 135804653084887)) (node (lf 3408183) (lf 8781478938181588418608) (lf 3408183) (lf 3408183))) (node (node (lf 5972959255) (lf 8412580088802280210486) (lf 5972959255) (lf 5972959255)) (node (lf 35738356244535) (lf 137999044263958) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 972891874627551240) (lf 7181475939) (lf 7181475939)) (lf 3285391)) (node (node (lf 2885984291) (lf 8456699962) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 1103490771363348516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 7305604288900155785236) (lf 131407076245678) (lf 131407076245678)) (lf 9060679752))) (node (node (node (lf 4630814725) (lf 8486457122796149047324) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 117654858448982) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 1130522267282505802) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244301) (lf 999900278654697504) (lf 3244301) (lf 3244301))) (node (node (lf 3288473609) (lf 7084369478396991160372) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 138003205521416) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 828752495148040200) (lf 5973401673) (lf 5973401673)) (node (lf 3211591) (lf 7969930296323065118788) (lf 3211591) (lf 3211591))) (node (node (lf 32437539397651) (lf 100064014581814) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592305) (lf 134704133701654) (lf 4362592305) (lf 4362592305)) (node (lf 15369789605) (lf 765688905285681164) (lf 15369789605) (lf 15369789605)) (lf 3187075)) (node (node (lf 6778363941) (lf 105561572720704) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 1130514568285077542) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 7674584206371291693076) (lf 679987) (lf 679987)) (lf 126452897726554))) (node (node (node (lf 106507) (lf 85769960898588) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 125352782102618) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 891789696731021320) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 7453277329477995986980) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 864790092555223092) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287311026) (lf 1103489670241091596) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52232909840411) (lf 792726996127137800) (lf 52232909840411) (lf 52232909840411)) (lf 3342673)) (node (node (lf 18143888187405) (lf 105561572507706) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1130512368456482842) (lf 13624713411) (lf 13624713411)) (node (lf 16577781959) (lf 855760899175350284) (lf 16577781959) (lf 16577781959)) (lf 94567329103916)) (node (node (lf 1368103) (lf 116555346772040) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1130522265135022122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 7969930269934786052116) (lf 1728691) (lf 1728691)) (lf 125353654681700))) (node (node (node (lf 112711552868493) (lf 94566456180780) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 125352782151780) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 999880487445102600) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195179) (lf 7453277330577507614758) (lf 3195179) (lf 3195179))) (node (node (lf 117110136283269) (lf 1008905280631341108) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639541) (lf 1130493676355878932) (lf 8120639541) (lf 8120639541)) (node (lf 123160269340878) (lf 936849882931986440) (lf 123160269340878) (lf 123160269340878)) (lf 3318163)) (node (node (lf 4228112407) (lf 117655797940282) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 134704133701664) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941709) (lf 693635708220522516) (lf 1941709) (lf 1941709)) (lf 9329000506)) (node (node (lf 3825606693) (lf 8456699976) (lf 3825606693) (lf 3825606693)) (node (lf 1495239061920104516) (lf 1130512370469748792) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16577781975) (lf 972878680487821334) (lf 16577781975) (lf 16577781975)) (lf 774704903854850076))))) (node (node (node (node (node (lf 548883) (lf 8486313007608072929308) (lf 548883) (lf 548883)) (node (lf 1333096279248764936) (lf 963882478899740748) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 112713566560397) (lf 1130511271360757822) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 936856480001851414) (lf 2056429) (lf 2056429))) (node (node (lf 7527046280383705464964) (lf 864785693569187884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 8456700010) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070629994644) (lf 91262015422472) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))) (node (node (lf 7822230220957683957892) (lf 1035926878798266420) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 1130504671472320532) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018385) (lf 891820483057057800) (lf 53332690018385) (lf 53332690018385)) (lf 3457381)) (node (node (lf 14966841503) (lf 8053801018) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 138004682096672) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 882786895388655636) (lf 1957999) (lf 1957999)) (lf 9329164346))) (node (node (node (lf 1597587) (lf 864776898818342940) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 116556688998484) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1103492972668338246) (lf 7449862223) (lf 7449862223)) (node (lf 3219847) (lf 6493992588950267789338) (lf 3219847) (lf 3219847))) (node (node (lf 1695879) (lf 94565114265644) (lf 1695879) (lf 1695879)) (node (lf 1387137825643986964) (lf 134702522892296) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568621101266) (lf 91262015504392) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3440955) (lf 7969885249331675054128) (lf 3440955) (lf 3440955))) (node (node (lf 3825475605) (lf 100062672257078) (lf 3825475605) (lf 3825475605)) (node (lf 96114251527134608588390430) (lf 138000118136854) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 666609712141336588) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 11476967587) (lf 918839885153534016) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1103500666968145956) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040730801) (lf 792714901499150356) (lf 16040730801) (lf 16040730801)) (lf 112159515033676))) (node (node (node (lf 13221666949) (lf 963856089278496796) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1026938370838528086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502292496) (lf 1130534362313244752) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3211535) (lf 936857579513495584) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 819754096684089396) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 137998104707084) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 972867685371379720) (lf 66526426865737) (lf 66526426865737)) (lf 3408201)) (node (node (lf 85232590831888008332066826) (lf 1035927977907241014) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567416) (lf 134706147213334) (lf 12953567416) (lf 12953567416)) (node (lf 130307497435301) (lf 6051225687487578062860) (lf 130307497435301) (lf 130307497435301)) (lf 123154362793995)) (node (node (lf 125906229436579) (lf 1026926276210622528) (lf 125906229436579) (lf 125906229436579)) (node (lf 12101460473106039095364) (lf 1103503965637296166) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007251) (lf 7305703368091958116372) (lf 2007251) (lf 2007251)) (lf 1026943869403299936))) (node (node (node (lf 1269899) (lf 810742495758942252) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 8456585306) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 81366008102920) (lf 14295916739) (lf 14295916739)) (node (lf 3490077) (lf 7305793448880598712356) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 7896125296833490157620) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 1103496267310956556) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1071950177184858120) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 10537353356) (lf 8053653562) (lf 10537353356) (lf 10537353356)) (node (lf 15235342531) (lf 137999715434528) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 6789140486433576091660) (lf 135805189808295) (lf 135805189808295)) (lf 98965375615028)) (node (node (lf 819750800901554310) (lf 117656200593480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263389532354) (lf 1130511270421233712) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023543) (lf 96760244731926) (lf 2023543) (lf 2023543)) (lf 126452897923174)))) (node (node (node (node (lf 1138821) (lf 819740901202378780) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1008918474770874444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 1130517868430622782) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735103) (lf 972886377069330454) (lf 8523735103) (lf 8523735103))) (node (node (lf 253963) (lf 94566053642284) (lf 253963) (lf 253963)) (node (lf 3691421747) (lf 16441851912) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 104457765568520) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375413) (lf 7969885243834116915238) (lf 3375413) (lf 3375413))) (node (node (lf 84023517546408279781031942) (lf 864791188308705334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12886417590) (lf 1103490770289606676) (lf 12886417590) (lf 12886417590)) (node (lf 123710025179345) (lf 999906875724562440) (lf 123710025179345) (lf 123710025179345)) (lf 3424615)) (node (node (lf 6509830173) (lf 125352379449402) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878448541828) (lf 1130496975964553252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324271) (lf 972858889278242836) (lf 69826438324271) (lf 69826438324271)) (lf 105562445381696))) (node (node (node (lf 2483101701) (lf 85769021095964) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 1026937271326900308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 1103500669249847366) (lf 16040730831) (lf 16040730831)) (node (lf 3293443) (lf 8191210137324945391642) (lf 3293443) (lf 3293443))) (node (node (lf 7600842271574581133446) (lf 1008900882987483180) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517816152213) (lf 138001863180296) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 108856349032456) (lf 1777753) (lf 1777753)) (node (lf 3244351) (lf 7674728341350577111096) (lf 3244351) (lf 3244351))) (node (node (lf 3825475593) (lf 918834387998048310) (lf 3825475593) (lf 3825475593)) (node (lf 105565935550638) (lf 134702925594646) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542276) (lf 6272559594774731063308) (lf 195719848542276) (lf 195719848542276)) (lf 3375481)) (node (node (lf 12013854883) (lf 954868682172563520) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575865442438) (lf 1103478676869480486) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1712305) (lf 891794094777696276) (lf 1712305) (lf 1712305)) (lf 1008923973335646294))) (node (node (node (lf 188423) (lf 85770363420700) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 117655798104150) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 693631310173929480) (lf 15101206735) (lf 15101206735)) (node (lf 3326223) (lf 6494001601647080685604) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 864790089333997620) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 1103472078054785036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120967257) (lf 828753594659684360) (lf 8120967257) (lf 8120967257)) (lf 3260747)) (node (node (lf 86871888846986) (lf 100064014827574) (lf 86871888846986) (lf 86871888846986)) (node (lf 1597507) (lf 1130493676758532122) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 7231817308207136849932) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 918820090991050759)) (node (node (lf 125906229436549) (lf 105561170198592) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1103483075184492586) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7453367392674450538516) (lf 2023635) (lf 2023635)) (lf 123154631426144))) (node (node (node (lf 42334217805837) (lf 8412535047308448284716) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 1035951067651424352) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 792714901499052040) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293473) (lf 7969885242734605287460) (lf 3293473) (lf 3293473))) (node (node (lf 46732801187861) (lf 954862085102796852) (lf 46732801187861) (lf 46732801187861)) (node (lf 466999) (lf 134700106694676) (lf 466999) (lf 466999)) (node (lf 69825498701911) (lf 909823886718533640) (lf 69825498701911) (lf 69825498701911)) (lf 3391835)) (node (node (lf 2214846491) (lf 112157300195386) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 134702522892320) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 7453250294686092181516) (lf 61030076604459) (lf 61030076604459)) (lf 100064618692662)) (node (node (lf 8486322024707295297670) (lf 123153356161096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112163810721930) (lf 1130517867491098672) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147447) (lf 122052099178518) (lf 8121147447) (lf 8121147447)) (lf 9060728938)))) (node (node (node (node (lf 1138823) (lf 85769960505372) (lf 1138823) (lf 1138823)) (node (lf 96218878664867) (lf 1035940072535146572) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 1103490773510832196) (lf 5436465223) (lf 5436465223)) (node (lf 1040505) (lf 747682203089240090) (lf 1040505) (lf 1040505))) (node (node (lf 1302673) (lf 8412634126500250615852) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 16844587016) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 114354578178056) (lf 122610110882003) (lf 122610110882003)) (node (lf 3506485) (lf 8781505956480817807402) (lf 3506485) (lf 3506485))) (node (node (lf 5972877333) (lf 100063611666486) (lf 5972877333) (lf 5972877333)) (node (lf 1414164371814629402) (lf 1103500665894404116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709958062288) (lf 999907975236206600) (lf 123709958062288) (lf 123709958062288)) (lf 3457387)) (node (node (lf 87046201075363972919820304) (lf 126452293746746) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 1130504672546062372) (lf 1630279) (lf 1630279)) (node (lf 13503584176538181550126) (lf 6272586620770541846548) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 117656804573256))) (node (node (node (lf 4630618117) (lf 918820093004709916) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 116556286476372) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1103512763877933126) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 882795691481792544) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 94566053920812) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 134704133701640) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 747687700647411720) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 7969930289725995352120) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028833030733832) (lf 963870384271835190) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 105015575691422) (lf 134703462531094) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848296484) (lf 7453151215494289850380) (lf 195719848296484) (lf 195719848296484)) (lf 3473785)) (node (node (lf 8338730055520019054755) (lf 1035933474257322048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1130511269750145062) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 6493992585651732906004) (lf 974899) (lf 974899)) (lf 117656804900950))) (node (node (node (lf 1630343) (lf 1026906485403975708) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 123153356161114) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 792710503452475400) (lf 15101206673) (lf 15101206673)) (node (lf 3408153) (lf 6494019616045590200356) (lf 3408153) (lf 3408153))) (node (node (lf 3422773267) (lf 8412580087702768582708) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 1130500272888872972) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564376788) (lf 936839987327189000) (lf 14564376788) (lf 14564376788)) (lf 3490125)) (node (node (lf 18143888236565) (lf 1035933474257109050) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 1130504671874973722) (lf 5570617411) (lf 5570617411)) (node (lf 15504007335) (lf 738667307118886924) (lf 15504007335) (lf 15504007335)) (lf 85769960259591)) (node (node (lf 1026919682161262724) (lf 112158239719496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 1130512369530224682) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 7969885233938512265236) (lf 2056371) (lf 2056371)) (lf 125353654567012))) (node (node (node (lf 81000834017453136398098442) (lf 864785690750566444) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 123153759010912) (lf 4362477613) (lf 4362477613)) (node (lf 1531272257522401300) (lf 909808493555515400) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3309863) (lf 7453250308979743342630) (lf 3309863) (lf 3309863))) (node (node (lf 99516339626117) (lf 98964100300852) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 134700106776596) (lf 4362543157) (lf 4362543157)) (node (lf 105785658223678075989245982) (lf 882806686598234120) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3539291)) (node (node (lf 2080595991) (lf 116556688949306) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 134703462531104) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545428901930) (lf 7674674273965792755724) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 126452897726522)) (node (node (lf 3825606695) (lf 126451891093576) (lf 3825606695) (lf 3825606695)) (node (lf 44535388921869) (lf 1130534360165761072) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 882795691481792534) (lf 7986798679) (lf 7986798679)) (lf 8456699915)))) (node (node (node (node (lf 1204363) (lf 7896071240443822080028) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 112158642733132) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 1103500669115629636) (lf 6375989323) (lf 6375989323)) (node (lf 991297) (lf 882790193923620890) (lf 991297) (lf 991297))) (node (node (lf 1433739) (lf 954857687458938924) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 137999849668616) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 738675003700232200) (lf 135804250415303) (lf 135804250415303)) (node (lf 3424567) (lf 7305793455477668479024) (lf 3424567) (lf 3424567))) (node (node (lf 3825393673) (lf 8486367065097252634678) (lf 3825393673) (lf 3825393673)) (node (lf 69823350956091) (lf 16441933846) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 999913472794427400) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 2886000675) (lf 954868679756546112) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1130512369127571492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 7674539170375017906196) (lf 1958125) (lf 1958125)) (lf 9060728904))) (node (node (node (lf 10000375941) (lf 954848890023739420) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 117655797973078) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1130525565817438282) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 891820483057057824) (lf 3260685) (lf 3260685))) (node (node (lf 5435957257) (lf 7527091336166825705524) (lf 5435957257) (lf 5435957257)) (node (lf 31339772698647) (lf 134705073340424) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901719) (lf 882795691481792520) (lf 8120901719) (lf 8120901719)) (node (lf 3227975) (lf 8781623064364780814404) (lf 3227975) (lf 3227975))) (node (node (lf 50029725442067) (lf 1008906379203444790) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592289) (lf 138002668584982) (lf 4362592289) (lf 4362592289)) (node (lf 125909316706469) (lf 792710503452557324) (lf 125909316706469) (lf 125909316706469)) (lf 3219847)) (node (node (lf 6778429477) (lf 8412724209487914467392) (lf 6778429477) (lf 6778429477)) (node (lf 48933703852101) (lf 1103496269055787046) (lf 48933703852101) (lf 48933703852101)) (node (lf 1666396739890462770) (lf 6494001592850987663380) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9329000538))) (node (node (node (lf 221195) (lf 85770363551772) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 126450951569498) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 909804095508938760) (lf 6107603027) (lf 6107603027)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 864790092957876276) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 1130511268005314572) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1558297154224275530) (lf 828755793682972680) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375445)) (node (node (lf 1279039888305635348) (lf 112155286896698) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 1130514567479771162) (lf 14161584323) (lf 14161584323)) (node (lf 16577781927) (lf 882782497342226444) (lf 16577781927) (lf 16577781927)) (lf 94567329153068)) (node (node (lf 6912663591) (lf 116556286296136) (lf 6912663591) (lf 6912663591)) (node (lf 99740291179273090748661770) (lf 1130525563669954602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056518695862450) (lf 738675003700232214) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125352782102539))) (node (node (node (lf 112710479093893) (lf 7527136367765052981292) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 125352782266468) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 1071938082556772360) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244331) (lf 7969786164642314584102) (lf 3244331) (lf 3244331))) (node (node (lf 810733704834072708) (lf 1008905281033994292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 1130494775867523092) (lf 8120639541) (lf 8120639541)) (node (lf 123160269340830) (lf 972878680487821320) (lf 123160269340830) (lf 123160269340830)) (lf 3514795)) (node (node (lf 6375596055) (lf 117656200593466) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 138002668584992) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941677) (lf 81366008119316) (lf 1941677) (lf 1941677)) (lf 8053538827)) (node (node (lf 3288637449) (lf 8265096220299510841420) (lf 3288637449) (lf 3288637449)) (node (lf 1495237412451287052) (lf 1130517868027969592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781943) (lf 999900278654697494) (lf 16577781943) (lf 16577781943)) (lf 774704905868115996))))))
set_option maxRecDepth 524288 in
private def p32710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4645934fdb9f8e07e454b4fd987da3ecc1f9802d00e53f5e0cf854d03c13f5639686729fa72c9c580811315413f460f881f915353f3e1158227171d3f360928a929f972ad47748ab29f9302f454f4fc780063f165928b6902322a7a7e1c56f17793f0621084251f7f2ef47748bba9f0b013c0498f85021d3ef61508f0b062d3eee3a186a29f730d742084fb7817a02dc7b68f3915113ed605583369f6701ac77483ed15c6100c6164fb1818202f454b4faf939e3eb630b89d09f5705c40bb8b4c9f5308945684fa7977a15346144fa58e7e18ea7d1cbc11e722b4a7d0cb5116be15347748b5c9f3f185c4cc4f3b8a6216fc79d87008c1b18345334f9d8082020a7cdc16f02b23e6604980731f2f191439e86389e7310a479c4f958842109461446338d8a024c319864e9f2718ac7c8c64901253e3e049839f0c923e3639686be9f1701440298bba9f1306641104f3980ca3ce27c3c5d70b960b7c1a6832e9f070d5424883a29f0300941104f7d82e22ca256cc421084a1ff65f68ee917d50d067748c348007000c7aa8f331e7a1ff41a08ad89e97033c06a8f4116a52b665e88b6b02362c9a1a0cf3d00061ff47aa826d1e960d34199818302ce2b641a087fb9f0e2cb21a0c2271ee62c8458e834102b21fea7b9c11b1f112b6656c8acd02362b1a7b8cf8108362ae27b4c4131efd3d2e79e80031f061ff67aa8f3304da0154168833703ce0274055816d030e060c0148199034a059c1f88f4b1ed22db45aa8ad717262f345fa8bed02b2137411487fc9ed3013c7b48f731ee208941138ad09ee7013c7b98ba09ed3059c56a8b8f16a62dac5ec8bdf0456056426e87fc9e9702747998f69164d000e1368055000606947a58f7c9f13047c54b4f8796e204645544f858ca61cb43244f7d9f063df47c28a9702362aa27c2c20302322dc27c1cb6d1652046c5f14f8184a23db47bfc0930c9a09ec346c6310d193df6596820315213dee7bd8b6302fe2c727bdc17702f62d127bcc56f16753dde02f806116a53db606280bd1571000e001826d00aa3dd40f382d11ed93dd65918b6702322a6a7b7cb6d165204645524f6b8922043a7b2c26d00aa3d2e16881e68007181c13680651ec6090479e8013004a00a47a08f6f012e02ac0b68187010e020c1f883f302aa3d940128f410332181c1368f630482018412b8f6b009e000c7b98b5517ea2fb406a842709ba15bc1f08f4b028d197e38e865e9ee707fc1128ab51ee3095c03084210ade229c108867d0c4e191c04980c1169a13745c2400397262d3c5b38ba91742035406080029edf09b419b82d11eda2e4c5cb820315353db67b68aa504022f8a7b6c1ff03fa2aa27b5c60704da3d8c1208f69066e0b445968b2903fa2c8a7b4c0251e8200a4055818707e22ca45918b1d16762d14112856f09ba229a7b2cf65164d3d9e04b8f1a9ecb2dac5e68b5317be2f64060825100be0354001c42709ba000a7b1c1ad04413d860ce80610812100c6128c41007a0d4c0054f5f86863d76168832e9eb70ce415e832e9eb309b416f4f578e7e19727aac6071ea7090c123806904d23d3a7a8c2471e9f069c11046238c461b642224ed387e63ba42038403187230946238053082e0d441d986cf189610cc28085030a0a12247694f4d8e7a1aea367c41700a605ec04986450c92188c31586d90d7e110c274839c8c5b1cfc3234003828e197432f86270c5a191c367809300060f727a5c65f0e3a1b3a7a4c067029d3cbe797815900ca2bb27a3c32f066e098c1a64f458bae172c02a82df1e4d3d0e04b828a9e83060c78a4f3f82322d2279ecb49170e046456146558caa1c7433a4f3b8e861c92799c0691e653ce620183ec9db701ac76d4f378c6219da389c7410e253cd633b80930c621932799c26904393cc62288c4683a7074c00981da9e5f05540ab815916362bb4796c03f01053cae211841f1e5330e47748c409e4f028c05283369e4b025c04c83369e470154790c26d1e3f06940f34f1d80aa09b40d281e89e370d341994f1980ae0d6c1984f17802a00a40e84f1580ce054a198c5d50b960eac1d68437094d0cbe19880a9065d3c4e138859d0d4302ac19946378c6e1a82785cf0b0d4506be0d781b10bbd3c4639886918e821a42787c5e5052a0ad2786c1a900551a6e3a1869a9e171d0c3474f0988be11ca783c10d05991ca639485be8dc71cd43714f05808a0752781c4e1062e1bd637a86ff0d553c0636f86ed8e861bb2375c5c10c1518d637584df0c6a1bc277fc0e905451a4e39a86929dfb0d2477dc289050202ba77cc46309c13bde2cf860a8a570094013852a9deb01ec0b34495821a12522e2c5d30b8a182a10cc26904313bce133821a9de316041c1840a9ddf11742384eed8022009c1c64eeb855e037407f4ee980d610c41b183f09dcf03fc01281d68d831b0438e86549dcb0eac771c5550aba177a770c0a1014e00aa0d4c1a90356177a76fc05708620ea276ec06b15823b6e21983f09db310ec0574ed78b9a17642534ed5882a111a37cc73d0df13b4e1ce844309571aec39e86d8894b12ac2e784a49da32ad426e8ac087d301ac1ae83e89d9f10ac27fc05706b60eaa27ec4ff015613f21f4c40108520fa2766c1cf038e00aa765c5d50b8e182a2bbc3d70aed3b2639887038e821c0a763c5850c153b1623384690055) (ReplayFast.packedGroup 6 0x49408c8af1202e2ca47fc80db05c6054c13080971ec60a2c12281b916852e0e03385d70b96181c5b68b2102262be47f78ff901b60b8c0a9805504c2025c7b1828b048a0694158804503d215ac0eb493f83fe2d0c5908b67022624fc57c4b43824a0464578893f16452bd65ab812f16992af635f839e8c871b7435a86429507031c11c828a927f0ac4188490b80ca031c11c8f9c9193185c485483f85a20d22313c1ad04ce0882085c0e901da20fa047c627011e2324085808f0c4e0444464462f8d02002c37e862e924f2d143098b489193406457847ef84c2079a377cffd150d189e047901c8b8705ac0a8408f811e170c377888720220c6c7f280671ff2036c78a80a9030a1fbc464811900b62e14493894d1272184c2768627170d249e19189fa9193221c808831b0692181c54488c9058a2a7c1658f6315362a841228229201d2326560888720220c6c4a689390c2613b456186278c4e24fa3f7ca9100b627ec19189268ef71dec590813115211dee090811d152d1dbe5a18b8302322af2377c7ef06461dba313c3490b4e14522e1cf9f13350b2e1308f1e82172be408c8a8c811f0b2c48a85c305de023c1868bfa811f0b2c2e188c9122a0bbc3bd877d065e023c3138183066e09b4131810b15063c9c5f181f1172d042e16589150b860bbc464832f0efa1dec047810b0c4f2bd40b280e91029023e3038fef16ae3ef45aa8627169e06ec0f8808f16a209041368f628c4f3fbc7de8b551e421bbc5a845c3859624542e185d70c4e0acc15a9025204e0bb45ac8a8312b13ef61a1832e8c4f401c31382cb122a0cbc0858fcc85970b2c4a6861712950b2e8118293059606e480d832f20520b948108fbd11b540868148b310562408280dc2cb20362a0c814c2ef17f53c9e1778bb295073c9c1a68f4704c6060c5ab8b1d057e3c7c5a846ef83f22a4a351c06702a6053c012801101b6074411c816a85970b2c2eb85c3200e0ae2165c2ef05951a7e3a086ee85972a0c2fa82930c2e40a418b86a30d4e1d0c39a868f0d3e0a8416581bf03be29ec2b58a80a0532a0c30b890895070a4c81189d1150e17bc178902912160c5c35186a70e861cd4347869f05420b2c0df81df14fa15ac5415029a04a406e8038fcd0216189e8108b3082170d0c0c1833704e2406c0858ff50c4e2a9280dd01b16413f3657a8fcd1699401e073902716b2405c8038b4ca04f3fbc80650258b86175c5fd8b571fde0ad2811c339065e0c041878bfaa0432c240888b728e671cd4399501f8c9a024a80ecb2115f2044c54b501ba02e40660928a90a02f2c747f78af08dc31d04370501585220a8a806cb73201a2cc2809c291062d403608c8aaa92430fc4606488786722484806899a90f321e445c831f110d40464908958a01f21e445c832310e12486490831d06462742490c94d063e2482806c3211229402e303900988a216c2803c1191525401614882a0a00730342108c149fff019c7ff500183060cda7ffc21f043a00940548f149ffb187453a4ffb8c3e2a1a7fcc06701b6058c0a84ff785260c8c18b4ff58232044c57c4ff196a615bc5af4f1b84ea3c6c0018ff103ee080c54f4ff184ea3c6c001808f176607e45544f879da22a4a78dc2711f0e023c13a8f1a9f0f09c40478275015616742ad8f869f9312447dfc0d51f093dae125824d17593d2e0278bdf17ae3d2c0bf8f6a811f023c7f8808f04ea3f1c7fa82711f563ccc7bb832f066e0ce405581870b3a156c5928bad1f922f24027824b1efe108c20f8fbe9feb09d47e3827103063d0419b8333004a00441688307153e07447f9c1ff17153fc61688fc49fcb2a4c7f28b4c9fdf036c7a04fed834a3f9a7e7c097013a3cb2562cfcf1fda2b140ab8aca9fdb05740ac8af49f9f2be45a6815b1599229e40086170ffd023e04781f91fa22a5c548804503b70444546408f9e663f3c7a08f77011e09c47d888a7049a01440fc8fd1152e2a440888a8d0562076c18883390ad63da67b4859c9fd72a847f4cfdd16d53f3e2eb85d5004a3f3c0c180e51fa23f9e15881d09f9f009404782711fd1229e047827102da0cdc19983071f563c5401280111fcd13ce1488fbc811f3ea4047816d049a01447998fcf114e21e445c81f91fa2050c2798aa11526067c78a8211004a004401380cf01b619fc0ea8edd151a1cb42a28ab50c522abc1a9803b00153f3e7d4816d1e7a3ccc7ed8fab00ce3c547e78025002202b47f4c33706660c1c7f3c1d11fa13eae7d58b1d02de2c827edcb6b02e22c9a7e7c56f03f205b45488ab502ee0fc454980271e293ea613a86268b2301443258675012616440f04f5b842218b6049862d0cf918c630f888a8c573f3c7d48ad48c4f3cf47e381f90c4e10842128fca8c4f3cf47e38fdb03f2030402882511fce2a8403080930c8e192432686270c5618c433e86cd0ce61c7c7ad8feb044e2a240328fe89fd7014479e825100c2024c324862b0ce6191c313867d033e08442b78fcb0a9a078415e8f7f06720cba7f4cfd100c2094430380411fd22ad42b785930a96153455980570b620324215808707560fcc1a783de9fd3181c79c85b09eb7067c030805104a2088c7aa82110ade2ad47e58f390a9a3dc47ad81e09fcf01a4134821d1eaa08dc7e84fe582322c727f1c11916753f8608c8b389fbf2f647748bd69fbb)) (q (ReplayFast.packedGroup 6 0x1c9c2df462d867240a408c81ef0bae172c18d82c505c6414c443905f169a418402f825902da025c054804d03f207d45fa8ba90516401c54185a5044616bc5ef8aeb189631140cf83130166106c316820ea0c30b1412c90611ff941a60cf831320cf088c107506181aa017c8308b7920ce2dfc0fc85af16d9419e0b6804d017e0eec20b80931f0a1914244873d09fa1b64832c5050891418602f816d009a3ba424d8b7b09fa0f641eb85050a1e2dfc05f80930c8a1cf436c805b0885417e18d81ef09ce062282ed053063a0c844c4491b923626f41918952a08b0a141a44f2b86260c925a1c4890a0a13f257cc54b0b390f565f09007175507be1ea81ef205207bc0c2900f20ba1ec47958af88f63172c2ea806100ba018c5b58ad517b23f7c7748f39092212b428a8bdb0a161ec257cd00f03de2be408c8b6a95f307bc0c1816d013a0134822811f168604645b88b7320c22be412a802d01b6024c0a8864502aa1cf431c8071044608a482f8b66a08b02ec7d880b3208a2db2831c25504962f92830cacd1ff22be2822c13909d602ec05f8b7f159a3ce48228b7aa0bf06942e18fe6a0bb07bc0c2903ca0b702ac054841d084230d462585658aca167282cc56f187d3cae213903f1e55415e12e8be0a08b15bc2d38b86a08704645bd41ef87aa04e42758185030605b40268b2516422cc45a2900f01764104593806104aa024c324872d0d7e410c15e81ef167615bc82241ef815602a4051809d009a3ba41f88b3900520d3c1ae81ef166a152c82ac3b7073d41462a581e8a08706145a2904103062cc41ea8b25201e2c9c12a8b21017605b402680610126192c38e86b120862ca419d83270c26411681f8b48a08706145a2904103062cc41ea8b25201e2c9c12a8b21017605b402680610126193437e871f0152028c8218b23034a07a42a590450ab62d22827c50b089141163098596a08706145a2904103062cc41ea8b25201e2c9c12a8b21017605b402680610126192c38e86b1027213ac05580970152027430381b9207e2d24309856f064e2cec19c83ed07e20a2c01382450102054281fc0ab0152162e2ad859c87ab04e42758185030605b405580a9013a01342eb85cb03ba0b8c81f858b16422cc45a280bb04b241048279043208a024c56386450c8e1924016873d0e7e1cb431c86250ce607d45919007164e067c1ea81e102a2152c0aa859d00e22d2410586131231413e2c581f91651412e05d8fb116d9162e2c581f902322db281ec11917093c862138f2a8b1704e4275818303ea162c790904b17313c86054858b03ea3c9c81f81830bae172c0ee82e3027213ac0c2903d00c2067c790856f20a2413c5418ba89e4304647905053927a0c7c488505183ea3c9c09c84eb0156061481f81830bae172c0ee82e3207a067c030809d0c0e15bc8278c3f07da0fc42d78fb8a09f096481f816d009a109c04986490e5a19cc0f0854d023241365bd8ee916f140f6824904f175216942d78bab209a2e922c5c1f51e4e40fc0c185d70b9607741718339207a162c8249051171e0a147ff5051830a413e8038bdf0b4a16bc5f08bdb209b1454309850b128141265b5900716cd3c9e05d80bf0b5e2dfa2c5c259207e04e4275818502da02ac054804d0b161c74358832702323c9a81fd03f2091412e8038bd3015602a404e8607150616942d78c150ade30341f68fb907e141260c1904903f219d2824c185168a41040c18b3104b22c8405d813909d605b405580a9013a013482180930c8a1cf431c9045158e00b45a18af101b605440aa807300e20fcc11183ed1ffe2cec59383f70ade2cfc2d38b48a08f0ce4111828a87ab2c84055809d004e033c06d83f100162bc459d83d502ba01ca822cb211ff20494578504380c201745939023158d410620f842316763ba459c503f83060b1481d503d830640ee08c8b728ceb2f941628b288b17094c0cf80610c9619d404981e10a96162c2ce8f2b189540e61319000a06f221c4ac46818dfa1a025c9cb93179a3d3e0348f4ea06b2dcc1a18311056240ce5a18af8a05f40bc5b25007834e401a818c73d0db21122817c31317c12c0e0898b02a05b069c121502b84be2eb2362c6b50d8940a608c8b68a04f05bc5b4502380ca08d410e50218c2e20ca788cf11200940767cb8092a037010411b81a703a140665e6831317c9403e0348626a00f01a4119821e9687044c5a14f65834a3d927fec77b0edd3fd618981449f9b044c5834f9f817602cc5b68b6712162b327cec61d13e13d8e02a82ca9e3f060c5f1c263066524fe030820e829f019c130828b012e031c0a787f19e2a036c0b545c380ce004402280410b851ace3038247048a190612f822089d701347f28067011e0af42eb85cb127e0ce45f180a9015605b40c1818505c63d8c02c8f1f14ce1fc4320812502322bc45988b45164e036c12a8151064e055435986fd0c9a19bc04984eb032d1906026806716422dcc5c28b6b0226095457c832701b61acc0a886fd02aa193432080930832107c2118fd916f53c7e0c18349030a3c7c5b98f27970a184c790c5a5170d3c7e0c18349030a04645988b450c2616945a44be397063f92352c7410d492e0e78a80db1fea2bc45a1c125164124fe7f2808f0bae172c49f82dd05be060c1368332927f3f9404780670bae172c303893f1706) (ReplayFast.packedGroup 6 0x4f609e8adf20fa41cc0f78591201e3ddc0b6804d166a423c04990a5212b0e5c2e585d5095a425479e508f95be0cf40f78591201e3ddc0b686470e7e19740a380d516622c847af908e966b41f483981ef0b22403c7bb816d009a2cd48508092a14b061c851cbd304ae3052850c591201e427e79e82571fd12cd656f8b35030e3e5482f4b35867a16440f781891ebe2dc408c907d0b2202ac05480a3013a2d1426e8b3b07e241fc1ae8b34a13b07bc2c8900f1eee41f40b6804d15be41cc60a8bd304ae024c05580a90146027484dc3f120fe0d74603413d827a248284ac257164e2f7c2488a3d0b1e2902490c921067a1644848cf5f16e20464847c12f16592dc65b8811f164124860aa8adf20fa41cc19e81ef0b22403c7bb816d009a2f4c60a8b7304ae055c0ac809316122b6c323890b1f9e1cfc5cc82230c4a19f44904adfa0fa41cc0f78591201e3ddc0b6804d20ae024c56f8fdc924f3ddc847898902960354493508fa05e0c4c5938bdf0c26124427b4fdda0fa41cc2c881ef015602a4051809d210e0fc483f835d16b52b7e2c8900f1fba2b7c84881ef0b22403c7bb907d02da013483990570126191c39f867d0cba0c4c0a28007000a03541078223211e424e1dd8b3ea08f11fc26d50338b22403c7eecfdd16d52c361f983ec95bf07bc2c8900f1eee41f40b6804d20e6415c04986470e7e19f432e833d012e02a4051809d02aa40cc56f8ac521260c4c823814b000a034c1078b0d0446010c041509396d6055c5804adfa066055484881ef0b22403c7bb907d02da013483990570126191c39f867d0cba0cf404b809d21360c4c849814b212a001c0028adf041e088c041908f07762ba284dc155212207bc2c8900f1eee41f40b6804d20e6415c04986450e7a1b6404b809d17b62dac1dd815915aa00fc04283f3031e110a84bc3f3088540ce2c8900f03de3ddc839905720fa05b402680930c8e1cfc33e8141067a424c84a8155212e40cc0ab811915e1425e0f78591201e3ddc84c8119159a2dac84b8b66a1332c9c5638b23212f3f3c833c19d20cd42560ac8b6b16ce0674114820e95bf1644807907320ae41f419e81ef1eee05b404b80a90146011c01f8ad5208e2b7a849c1550b220c6c0f780a90146175c2e581a5121607a40f38ac5008a15ac0eb82b105b942462d7833ca11f07bc2c8900f1eee41f40b6804d20e6415c049864b0e3a1ac4324872d0d7e0cf404b80a901460e7c846c54b064b07b414582bd06720c92823c04d0126192c38e86b10c921cb435f86470e7e19f41db8351073e152c0f481ed03320af410790470649422e00981e8a113175427385cb072e12b44c4897f09ba124459d50878b22403c0f7908589d63fc45b2508395ca2bb426e83e38ade0f8a7eec591201e3f72840c61309ba213a82bc25520ad41fe324872d0d7e0d3c014804d076e41441cf507da0e6109479fcf3f170d40fe1f88bd89027056440948778ade183c4cd43db84aa0c4c003800902960f6c10a433d867a2db408c8b28867b164481f88770b22000c5b9833d0b22403c001907110ee07bc7bb816d009a2e1c79380930c922d345b583490e5a0c4c4ae89590d7e15bc83e433d8b2221dc001833d16e541f679380ab013a01342c48b7b1dd20fc45bc834f06ba0e7c1db8b74a0f73ba461f50798c36299a7f6c4911f0924862c8900f17a607bc7bb80ab013a0134017819d001608441a7856f124121de0f78591201e3ddc0b680a9014601343039073000616c41a4907110ee088c1208243034a3ce40f4856110f23dfc19d8f9582322cc243ccf9518721074620487783de16448078f7702da013408c8b31164e21dc43c82251fd921e61138877867621dc43c8f7f111616345b250778c8a024a7f6cfed0b2141d679c8c0c9fdb0464092812f158e2c8c5788b2d00823fb243bc33b062621da839d03f0b2141c6831824f17a541be2ac8beaa0db0eec224505586262602826d04d04b609745da504d9796096460a4341868230fa820c5af17b540d602f8bb715a600c40ac8072a053153482a4abd8ade26122c8c591015202745928abd164e08840d381f516452af62c88b25157a2d240fc85a516512af62c88b2504a62af45a2904103de2c748148b3b09ba18362b7860ca05307bc58e805f02da02ac04e804d1dd20fc459c834f06ba153459a83b7073e1afc3968649012602ec5904abd8b2207bc2eb85cb030e0b8c5988b1d164a07e40fa8b291646401c59383130b4a2d2455e81df1232162448a4abd8b222c940fc8b290b4a07bc58e8187166207d45919007164e0c4c316805f04b22c8405d816d009a40d48148abd132d40d65a485d30b9608544c9867d0ad21cfc7748647167610840494abd8b222c940fc8b290b4a2d240f78b1d030e2cc40fa8b23200e2c9c02f8259164202ec0b680ab013a01342b7858d1676024c2d78ee907e2192459f8b39069e1cb41dd8abca053174c2e58b490ad215bc7748b3a8c5b02a404e8199033e088459345918bae172c08c90290c5a40d418d82e30b213c9e2108425209916460f78b4d03ea07e4162825902da02ac054804d00be2db47939049033e0c4c48c83250d5e1ac4396871d0ce616440f08af9170d41ae2b78bd2a0c30a14799505f830e2dca316c62d206b40a408c81fb03f207d45b88b6d206a2d9a829c7410e4f))) (q (q (ReplayFast.packedGroup 6 0xccc77d9033179a156c7b55087811a30345ec833300d2189c10e8bbd050a07e45f641ef814210d40f78bd89feb168c7fa507580d641661f8801d20b140f60348221003641d27fac08d0c0e3fd412a903d00d63ba421a83ed07e216741f98029003a00541a7835d015e104403e855b0ad6075484a8fdca07b3fd412a84dd02f6005c02f804d0c5230ec06a80bf0832024c32286470c921cf439f872d0db2197433e86bf0ce6051481e859d0a96424c6148565177a0b140cf81e0a07b30ec20c80bf0142029c04d843918520eec8289087041d3fd626e903d1fea01ac21a801d07e14166035905907d941d63038069043a088405781a720e942568198ba503ea2f02849c419017e01341dd844909d20e82828c04d033200240cf839f20a22ef2843c1550c0e088c84380830112010c205508798761064303840d15ca01bc4b984ed08853cb60aa809b0142055c0ac8b131e5a2b927fac4dd207a41cc7fa8fdea07b2f64417c06903df189c0f74017802e40f2367c01d015d005e2d1801700be181c81d806b086a0fb41f883f3069e0d74208806d105e092413882cb0d9e2b7a417c607207601ac21a83ed07e20d74208834f002a007401483f320e63ba400b808d0b3a02bc03e80c700f615ac0ea8fe920fa20bc5d28c0f207e2fba83ecadf173e2fac81fc2251e3540ee26e90430c51005e26e83132076006c00b801d014a029c110903e905f05041dd9033041a20ba82cc455015d40ee26e831320762484034862704d608840d3907320b141d60648246a0e701a41358221005210d41f8505981222ef281dc3131feb168c26e808d0c0e3f84035843507da0fc41f98029069e0d74208806d1fea40cc09e826b044140ce02f86cf817e0eec3674ff58492093c0578221018e2f327f0cbd900d2189c13581ef84422ef40d3809183ea2e82046c1ef012202f405980bf011a2d545658b611e72169c8434fcf8ac20eba7cfc56517d6169c6164b75989612445a44b718baa172c1cb84ad17a62c9c5ef8be10922184c520462f95d63ce4622459195da3ce462342cb9826303c56d84dd20e904f65ef8ad517b6137479c8bd8811b024405e80bb0b222db40468f5f16e1023604880bb01662b3405f8b7f1e722dec2c8900f16d641cc5c3856f16e602341898353130a2dd41e9840912dd023604880bb01662b3405f8b7f1e722dec2c8900f16d641cc5c3856f017a2db404681ef1eee028c2eb85cb16e60c4c59080d5027a3e7c5b38165034a08e402082cb1fce0b7209ec04d005e06743178214812316440f780ab015204f40488b5d1dd215948434f2f98262cd63068c0c867b0c4c0a54091812204f40f78591201e3ddc0b680ab0152013459a81870cfe41cc19e8fe11dd240cc7e7865d0e7e191c79780929f9f051c0a480d506262cc219ed073166a061c048813d015640cc19e8c151dd23cbe5789003062626244c2858d02322e1a60acc3916f221e420d81591f650cf68199073015202ac2c8813d166a061c33f8091067a07bc8078f7702da025c02680930c8e1cfc32e867d0d9a3cbc60a8ee91f2a03540a5831320753e565988b3b07b60f8a60acc0b06263f3a59ac591201e41cc84f90730b220cf409e8b35012207bc8078f7702da013404990910c961c7437d86470e7e1b3433e865d1eee05b405580971f2a05240a380071fea0c4c6058c151dd20f8c6064ff58c961c7437d86470e7e1b345e98fdf16d62f7c5f083dd0c260fcc27a85050a1611645ed4f9582da025c04e81551f2a3cbc7fa8c0b16e63ba40ab8159181a2c2456d856f007e0f841f980849feb0c4c7e78989130a3ba47f1c61320b13cbe5c38c151e5e0c4c111814b000a083a7cacbd316d62f7c5f08613031e13d2327c64f01253d863098329057a07b42a5859690ef0c4c43b4629968a137459d4091827a164405580a920fa061c33f80911fc23ba42b28af1023218a2578cb4908422cea33fc67f04aa095c6058565182919fe8078bd317ae159482b4091812241f40c3813d03de16448078f7702da02ac054804d0126191c39f865d0cfa19fc774856520662bc40a2800501aa08547bc8b4895e341f4819818706263e545b9467f96722f5c60580d51fe902465789073012218a67938b8681231644807813d20ce0cf40f78f770156025c02681590122106c2108fb31fc502460ac8091027e05047948f2f15da10541ec83d1044608e4623896f04262eac7b0867f0e5a18a2833cfdf08422f82578d07d030e1644807907315e2417e82b90a295e341f4839814102aa04f419e81ef0b22403c7bb816d012e027402680930c8e1cfc32e867d0d9a40cc7e78ee915e22e1c82f8b7b07b615bc1ef821307e601bc111808915992bc60a08155067a07bc2c8900f1eee055c0ac811915e22b1c48590989f9f05545bc815702b22c44571890b1f9e419c5cf508fa01e3fa283ed07d207b40f45a2507d89ba3f84774905b9fc62dea7f0c13d1fbb3f845bc4b35815602a459a8f21186a416c83d4b358aca169c61a841918592b7e6058c131dd2137460649219fbe13745ef413d83de16448078f7702da0134839907d027a2d945a98fdd04ae024a09ecadf20e61644807813d166a2614490818717a6305484e856f1819248609e8b3520fa41cc19e81ef0b22403c7bb816d009a4254049908f124203542d7909312c1) (ReplayFast.packedGroup 6 0xfba586cf2104aa013404986450e7a18e43038bf7210e01ac2c88c4712ff089c2148963961a42b209ecf21009a024c32686fd0e3e192c38e86b100aa3d8404689211e420134049864b0e3a1ac4324872d0d7e191439e86d900aa3ba461c8c47027a0ca415e86530a9607b2329c04d0126192439686bf0c8a1cf436c90928c5701dc81d80170c56194c4b180bd016602fc165826312fd258e00b903b00ee18ac3298f3d00d602b41f8835d069e09247748f2102f6017c02680930c921cb435f896304c641d484a854d1f8d258e00b8f3d009a2b7c5da9029180d194e03580ad07e20d741a783ed07e609242e58ee90ba615a41048f2102f6017c026831b062609cc3298093016602fc7d985910c26265c2a68fa28ca709242e585d30ad205ec325871d0d62194c3098329132e258c0ef85af1781194e325871d0d62192439686bf0b96174c2b48f21009a2f2c61c8c250ca60edc278839c8c5740ec046862b017602f405f897f171724845bf462b80ee005c3158f3d04ae40ec774806b1e4205ec02f804d01261914324873d0e5a18e43398bb320ea42ac5c58f3907d210a41f683f107e60d3c844854d206a2da2855c607210f10fc2d8507597763e4e0fc8bea9767005c790805f02f601dc3158f3d04ae013404986490e5a19cc35f86450e7a1b642e5903b1dd2174c2b4808d1242421c8538bb3132e3e4c255cb790a2a12aa5d9c05f02f6095c0268093028241d45d950a79dd2023409e90a598160ccc1a18bfd96f204bc5fe5087971630b283ac6450e7a19a404690750f071e0c2858b78976702345da833306862da40978bb2a0eb193437e871f04ae429a490c06b12412e2e12b808d009a2f04607819f0a9a0cdc15e81e08f07302c1998339032e2de2315c0170b9640ec77485d30ad201dc0bd805f011a0c4c12a8b8b0c26265c7ec8783017e18aa3c1c6130c0e02347ec85b11e42013404986450c961cf438e86d90d621e0c1944fd9885241d23c1c6130f0601ac04686071fb20fb41f880af20ea41fe1ae9033818e10427ecc6130b963ba42e98569132e3c842148fd90a9a3e4c5e04fd983be2eea7c9c54d07763d2e8278b6897172e2c05980bf0b212e2e5e582550b963ba42e985691e42013404986450c92192c39e872d0e3a1b6435f86b121523ba461c806b1e420234329813d188e248621480cb0d9f1b3c1f8413d809a0eec09e4653932e077c194413d80d613c4276839d08860d3c1f983ee80ef423c03b813d0ca609a412f8bb503f22f92329c13d002e3cf481d806b011a42bc11081a70ca64134128825b06662ec45c5834304022eca329c06b044200a41f783f307e210a40d3821d04463c840bd805f009a181c04986450e7a18e4855462b97821534616413d80ee40ec77480171e4205ec02f804d17c22eb45e9825b0c5642bc7c9813c8c5701dc5e98263210d04f6329808d066e0af47a58b2680ef40ec03580171e4205ec02f804d0c0e41fc056824907da0fc41f98029002a0d3c1ae8077201e09844908bd5179a40cc01883b7017a04f4049806d0c8a090c39e86390d7201d41bd862b0a5a075203bd03b00d641fc05683f100520924852825f043e01dc56bc0bd017e25fe56b8f3917dd01de11180170b9640ec774806b07da3c840bd85d52152184c85b843f1e7201dc228898d09d212b44bf407780be013404986450e7a18e403583ed07e6050403b8fd915a6153485150b78c0e16c2854cbcb03f22fda852d03b00d641fc05683f1069e0fb41f98249002e24845f09033215202cc09e507fa07601ac00b8f2102f6017c02690af214a0154807892120ae024c85a83e908522f5483f83f0a16b403c5ed83bb1e42017c0bd804d20ae024c32686fd0e3e191439e86d917c2184c2cb854b00aa01ac0f4802921670fbc858c3f3088942be035808d016202f405980bf027a088400d80af08522fbc8118ae8a14b005c18d904d207601ac790817b00be013430380930c8a1cf431c90a52152087411082230052069c1f883ef08520fcc855c5b1204642ac856c02d00e942ae56981f515a142a630980171e42017c0bd831b209a0134049864d0dfa1c7c4908bad214f15342cb50a580d6017c0468be1043a08841118029034e0fbc5d583f31da600bc03a8aeca147024c32686fd0e3e165a850cc410ba6172c2b48fa7132d12ae285898c802f023400b90a100d63ba421a83ed07e230d41f9834f06ba308c1db84ab188a428c82cc06b086a4162255c4ab214709941378bf503f22f22255c417017e16742a584450956427a850c0172131427620a804d06aa427284fc04d213b0eec1cf5099970a04643144ba98c4e08845e481a703ea2ea200bc5a3002d425602684231f26422256bc0bd01662b5a844c04d0d7e0e7c1db8bb703f22f9a843cbcd20fb07e45d64017802e09bc1328249015a027c26e81ef1dd20fb41f883f3069e0d744b18ff5978225ee0fc8bee92c705ec02f804d017e10648198093183219141e0862283df2fb40fc8bbc802f168c7fa8017011a181c0f7897b0b3a40ec0358ee907da0fc4014801d002a0d74057841100fa031c28a856b03aa41f44b183bb076e30724b1c96909da258a4bdc01709ba172c2ea8439086a30a4256862921121244276851512f507be26e808d03de1674843806b07da41cc1f883f317b62f4c7ef801d069e)) (q (ReplayFast.packedGroup 6 0xe5c09f825500be05e402680930c921cb433986bf0c8e1cfc33e865d062602342e985cb0ad221dc5de90a11f4e067c0f087770ef2083c0fc832104462fb44ab85af1df630ec5bd909f1e5a001c0a241ef802e07bc1098c410efb10ec7d14213827e095402f8179009a024c324872d0d7e191c39f867d0cba005c04683db042602b413785030a0212241ce83bd07762eda0f7c77d03de04fc12a805f02f2013404986490e5a1afc323873f0cfa1974322873d0db20c4c104831b002e0f6c5ee8bd504e6410e2d18ff48efb04fc12a805f02f2013404986450e7a1b6400b808d208609841098c410876168c2808c3b0a0a41b2109c055027e095402f8179009a024c324872d0d7e191c39f867d0cba191439e86d90626005c04683db17aa0eec84e83d3073a152c1f983d707ee1224845877d0426140c111809b0876021c5765043a08616946205043827e095402f8179009a024c324872d0d7e191c39f867d0cba191439e86d90626005c04683db17ba2d0c5ea85030a0209942448c47073a143c79fc3bd18912f76046804d07760f4c1ce83d709120854281819f08762f2a5eac08d009a2d0c281850109120e741d183bd0a9616745dbcc470a1e31225a1c42d0876311a1e9c04d07760e745a18442827f05e400b805f027e01ac774843307e200a41e9881b0c4e41cc110825f20ea1094854481b80d610cc1f8835d011a0f3c18d81391fbe2f542128417076e2f845ed8f3920b22b540b3826516d60d240ac8bcd0676206a1e9c08d0866140c244806b07e20d741a780291dd20c6c02683d30c4e41cc110904d04be024c324872d0d7e42a483a804d073a0e8c1db854d176d0f4e04684330a02141403583f106ba0d3c1f683f3079e01347ef8bd507a60edc35d86bf0e7a1cb436c86490886024c5ed824920b2415a09fc0170c5e3cfc09f842120862bc209fcf3f04ba05e400b805f011a013404986450c921cf439686d90d7e04fc8078bd920ca2f5c21b8b270a06126c0908bdca0cb403c026835520ca0f4e046804d0a061404244839d077a0eec1e95065885a2f6c1dd903b873a122483284fc827f3cfc12e8179002e408c09e813f002e40ec5e2c08d177610dc5928503093604845e2503b811a40ec05685031f26126c0fc8bf197e20484594503b811a3e4c21b85030a0240f47f9c49b0a3104fe12e817903de017c02680930c921cb435f808d06aa04fc5d8897b015a140c2808489073a0ef41dd8ba1978a143c5e0497b80d208840d38ff2827f0d5402680930c921cb435f808d0a9a42741d184890a0610b44bd413d80d2017c0268093002e023412f90070956087411082230036066409e8ad1027e30a2568c4370a061404057849b0196146209fc6470e7e1894322873d0c72017c0268b9f15c600bc09f413d80be013404986470e7e1894322873d0c722b4401781f5177a2b4c1aa813c95a3191c39f86250c8a1cf431c805f009a2e845688355005a04f609e8070a047097402f8179009a024c324872d0d7e02345ec8bad206a2f5c21b9023164d40d6046804d06aa15341d1909d09122f6c814c42d0a053cfe00b862f1e7d408e28180d5058a3f862448f8487ab2f840348627179607d41ea462f887618bc7d1c26f0b1518be046843b0a0616944bf862f1846126c4b18f6197ba04845934c2395be30a420a85a318592b7e20e84171327168c61d497f849e09645d8462f811a16940bc805f009a024c324872d0d7e18bc83a843b0a0612240bc805f12c62eb403b8b2692c709ac2ac859c8c5f023421d8503091214040268fe106aa0e8c1ce854b077a0eec2ce826b07a72f6c2878bdc80ef03541628f84802f005c03b896312fe0ca460982cb87a60b2c56f43298c5e017c0bc8313065118be05980bf0c5d0ca662582571dd230d4212806b009a024c322873d0c720ca45fa90ab188a3ce4214878315d50ca67748993189630d42128257009a024c322873d0c921cb435f867318460154325871d0d62191c39f867d0db202341308921188a3d8484f854b03d207b40cc82bd042a16241944f6180d60d3c8594c239896095c61a804d1792067c2a681e1058a2d124bfc07712c62f7c0358627179225fc56fc1f917e9264e7748c35076e0eec61183e9188925fe035825f1751258e03b90988c5715344c944ab84be408a1e9cbc900063d7c602812f17090b2e046826306660d0c0fd8c04827f42b403883d3027b04fc0054077802e023481d80770c5604f425580bb016602fc165826d1716000a255c077002e40ec315813d1e7a095c0358f2102f6017c02680930c8a192439e872d0c721b6435f84ab00062f9456f8ad7181e25fc1654783844e258a255c0171e42017c0bd8077207618ac09e8f3d04ae013404986490e5a1afc322873d0db2023413089210f063d8404689211dd2429c2558ad780d6013456b4bb3877601ac0268bb28f070234130892100be05ec12b81410f063d866078f5f17162ffe0978bfe8f07098402680930c8a1cf43348ee9011a1e0c0268b0d8126191439e86d90c921cb435f806b15af0eec224844509d20fcc1ce834f07dd04f60bd805f062604f41308ad700d604f405683f10052098412a8f21009a024c586864b0c9a184c38e86fd0d621c7c1948597057a01542a581ea827b016412a808d027a3f6485b4bb3a13e0e841a784e9212e) (q (ReplayFast.packedGroup 6 0x1cb4324809302de2db40fc8b688b2304ec01690428493303c2878c10828707e45e0413b805a005c046813d0a0214142818489027e42ac1dd8417009a04ec138863b073a0d3c1aa8ad5181900b61cb8017011a04f4280850300be01342e585d5005a264c0a185a51e7a21e41f382570c56024c2c88249187516462b785908c5704e47d5459186aa098402a8489011a013432386490e7e1cb436686bf07be0e741d183f3076e152c0f48013004200a444380cb0a323074269838c87cf403c28085030b9617545ed82498a1e12a20a1c02d04c2023400b813d0a02264c80785050a06122409f805f009a105c1dd813b1e7a050c6068bd9066e095c5bd82bd02de3efc59d4143809a04f400b808d0a06122428085050776105c31e413b882e16742a5896c805b04f409f801700be023402685a51e7a10941f382490db61afc3968649012605bc0168b7b16e6098c5c5402d827a169479e842500be02341f38249009a005c36d86bf0e5a1924049813b028605bc35d873d0c7204e41e7862b0b2201b4016807307ae059c40a46db884a0e5c04685030912140402686db069e0d5456a8fa704260e8256ac06b07e10926124825704b641341998bad17820d0c03480cb12df3d1405746db884a023428184890a0201341ce83a3077a15345d043e7827a169479e8425002e023428085050a06122402f804d07761b6c1f3896f0a9a2b5412b9027012525be026813d002e023428184890a0214142d28f3d077625ba56ac3971f4e153403583f1175a00a4320496f884a25b631d83a087cf10941cb86450c921cf439686d90d7e110c1ce83a107e60d3c1f38fa68db70eec09e85a51e7a109400b808d0a0214142818489009a18f61aa839d0c7740c435d413d802e181c216843b0b620234056813f002e10dc8528017087610b430385b1011a02b409f8017085a04f4607833306862ffc5bf413d802e10cc82d863d002e10ec79e813d077618ea31ec0170866416c209805f002e10ec79e813d04ae01340a180930c921cb435f86450e7a1b641dd8355207518ee2b78964827b005c21d842d0c0e04f42d8414584a2096c5d8413da11e04fc00b843b1e7a10cc21b842d082602b4050805f011a01342e985cb0ad2051431e863b027a12ac5d6825b206a3f6c319413d827a05bc566463b8c0e01b41fb840d0c7518f65ec8c0d043a0a14199463b92de25cc2c4896c828b04fc00b8413015a017c0468143028218ec0a2813d09562f4c199834316d604bc5e8413d802e10ec79e843308262b5409e8ad28c77005c21d8f3d0866104c5ec8bbd027b096c09e4145805a0d541fb80730c7a18ec396873f0d7e1b6c1e9413f802e02342eb85cb063604fc05880bb017a02cc05f8b6d0b220c4c5668065028a25644438fb316f62da42d282e316422e1c5bcc2c5122b15bc48a4959885a10dc6164145827e02ec05980bf159a019405e8b6d0b220c4c058808d028a221c3158f3916fd221e02a8261015d051600b8433028918ae1cb85d30b9616942b48b7b170e2da42b7862a8b232dac2558acc842b2ba42558bda828b04fc05f80b3017a005c2168b4318762fbc57484ab10ee2f6a09fc017011a181c09f8209062605141e7806b1dd210cc1f68501042a1644443899317d62edc7d9895916f201b41138f290b1a090c43e4bb788363e8c7944887802e10cc774808d0a022eec44385a51f25221e035843307da3ba41e78f29083611446164591842a005c0a28433027e0c4c12a8425082e16447d1806b0866023428083ed0b4a11447fa4813877a0edc610459180d6005c21983f106ba02341f6805f027230947698591076e2e1c0b38812842b005c0468145086614042828503091201ac1f8835d069e0fb41f98ee9027e09540bc805f009a024c32286490e7a1cb431c86d90d7e085460c8031110e2f144c98beb176e3ecc1138074976f0f04221499380d60fc41ae801d07da181c1308921206602ba443c14500d6005c21983f106ba3ba4046850107da0fcc1a78503091204fc12a805f02f2013404986450e7a1b64324872d0d7e08541e8c0771671085602683d3073a0ef41db8c210a1e30720a2c017011a05142098503042a0f44614849b176e2cea2b2c26f0ac90f4600b813f028a085404684130a020c4c210841507a20f644b788871e6225661378992910f0c6c2eb85cb110e16945a48bcb058a0b8c48a48878636175c2e582e3110e0d244ac4b7986362fac5bc834917bb0cec4ac49938b3a11442ac8c2c842b0e5c20e8417132621e20a2c13f002e02340a2821510ee30a421b8b3b0a06126c5dbc121187908560a2813f04aa005c04681ef0a0612243bc8fa3178a085403b8b3a8ef302340f7850318722d2424d81211891085600b808d03de14042828503091204fc12a805f02f2013404986470e7e19f4322873d0db20c4c5e2819f042a0f5c03b8b491daa168c59f477783f241ba03bc17900be01da0f7c437087630e20a2c13f0626005c04681ef10ee051428082130c1e25a2109c3bd077630f42878c3a828b04fc12a805f02f2013404986470e7e19f40f78877042601542c386490e5a1afc18980170c0e02b42168c3b0776414410782230b62026c056805500be05e402680930c961c7435886490e5a1afc323873f0cba0514846909e828b017c00381451e5a2dea109c1ef0b0e) (ReplayFast.packedGroup 6 0x5e402f804d0126191c39f86cd0cfa197400b8c4707aa3ca40658313033e0f6c1ee87750292083c1f9806f02aa088c0448aec8277005c04685d30b9615a45cf813b0a9a1ef44c18a630626184c5cc8bde827b00b400b85a5209a0f4409e842b188a2f04623861313120c4c5ed900703ea2e921e8c17900be0134049864b0e3a1bec00b85d30b960e5c2b483d117922f2c31dc61309ee298c1cc89ec87a305e402f804d012619243968673015a028400b813b0a9a260c53183130646184c5ef8f8903c104ee00b8c4b07aa02461898611131100b61e88091176a00b40468a550a0614042d284890a0a04ec1dd863b0735295600b805f086e10ec2198c0b1e7a30342a68355213a2b4c35e896f8e7e1b32048c09107a3105c20d84150b4a3ca2048c02d087e023404885030a0216948268ff307a11126034825f015d0f4604685030912169402f8179009a024c324872d0d7e0e6c1e88bba87a701ac1f6439b809a0eec058409182f200b400b805f009a10dc21d8433209a024c32286470c921cf439f872d0db21b3435f809117762ef45e5835507360f4a048c05f02f2013404986470e7e1b3433e865d0b9610ec2e984370ad210cc00b8091185229544b783dc8123017c0bc804d0126191c39f865d002e0244189814b130603542a68b488123017c0bc804d0126192439686bf07aa408c2a69007213a0242016c43f002e017c026802d0c1a11246098bb5181605ec7748c0d0b4a413479e80930c8e1cfc32e86cd159a2b4a306c419082a0d02224c1790c1a00b400b805f011a01342d2904d0126192c38e86fb173e2b8c02f8179009a024c02d8ee90c8e1cfc366801700be11245758313131204fc1f18c1095d73ba4323873f0d9a005c02f83d515d6184c4f644498c8e1cfc32e86450e7a1b640bc8448973f30d461c861313121f0c1898bd71733097c034821d14170a1c057460d805a005c02f804d014202b42098a0b1826302c0bd8ee9087230348268f3d01261914323873d0e7e18e43668ad300022e643068bd2973312ac10e8adb04460fdc03a4ad387c60f745e983f709562b6a566cee9181a005c02f8607069e001c1a98147180e07d40aa8b990a8a0124485840d071d282e209802d002e017c0268179159a413404986470c961cfc38e86cd0df604f47748b9f15a62c8c5d48a0b06260f8c4c48c118c2630fa505c43f0c0e2bac30984f508820f745058fdf09561032575cc3f17be0f7425583f715d52ea6016804d002e2b34209805f02f241340498b23027a191c39f865d0c961c7437d8b9f0c9a1bf438f86490e5a19cc053834f000e00240a58ba909120eb42a581e10646165a5d4c179082601dc27b8b449647191c39f867d0cba05e402f8f2907aa0f6c5914b9f82f2104c571cbc916e62f2a569cee90c961c7437d86470e7e1b340bc8413002e2b4c5918ae316e7184c284c50909e92b8e20980ad0142005c02f8ae29647191c39f86cd0cba05e4209809b0142005c02f8f2907aa0f7418983f307ea0fdc0a48c2515da0554021808495c72ea461f83e317bd13de30984f695a7191c39f865d0c8a1cf436c81790826112600b805f000e052c0a381f5062641240c78448827b005c61a8bbb1872184c4c4831302792b360bc8413015a028402f8435087230a45dd825901261914323873d0e7e18e432e867d0d9a29541ee800107b62f5c255821d15c6088c03a4a5584b2026c050805f07e60fd41fb8c1915c612ac0218bd720d2021a4b7c17900be0f6c09ecbd703ea401c5cf402d802e017c02685d30b960e5c20b83bb005a16948268569027a304c5da8f3d02f615340498a630c8a192439e872d0db21afc22484ef016104f601685a5209a105c02f804d02f204f4049439b87c60fdc5d684ab15a509263098a62827b013420b83bb072e1694324872d0d7e02c4323873f0cba191439e86d902f2172c2e98569027e04f403590b107d904f621f85150776105c09e909f0a9a3d2c5e4413f887e145400b8c4b170e0f542859054827b005c02f800706aa0e6c0a38b7b031e2952058c397073a0e841a7835515aa3e9c620402d8776105c1cb801700be01342e985cb005a304c5da817b0b4a3cf482685690a9a024c53186450c921cf439686d90d7e112427783a0805b105c1cb843f00be01340bc85a5209a10f4049802d00be05e402680930c961c7437d86470e7e197405680a1002e04e44938ba9200e124459181f5164900b6324872d0d7e191c39f865d0c8a1cf436c817901420eec20b801700be01341ce83a1069e001c1f7814b028e0fcc189844307aa063c2a68b68802f023400b813f005a02c405d80bd016602fc5b98b6d159a098c199806516fe0d0c216896e805b09240168017011a04f4280850317fe3fcc6164bff8a1e3ff24b6c08d17fd092609e896d1f4630440018248982304f400b808d0a061404016896d1f463cf420d900f087e122402f826104920cdc15e862b0a32126c5eb8b3904ae3efa4b6c43f011a181c4b682490b622ffe2eb85cb1743098c199833717170d0c16f496d827a16940168249102b09c42ce863d8ab241bc2c8c1f9177509260168017011a04f4281813f0277302c24d8b3102423042016c017011a04f4280813f005a04ec2c88fa3000609240988b728b2304ec016813d002e017c02685911e7a109436d81450d7e))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc09e8fa305a20f6a09ec02d027a163c40a413d97d610e42b2881481af0f9c00b80d7201e3e8c21d84390279035e06b80d982f205dc59840d787ce15c40a283e70ae2161c016801700be013412780930c8e1cfc32e862b062626144c4814b01b2035c31e89830a3e17c42a78727a0a61c32315c02d07ce15c42c7907d12c641d22c7c4390b2115c62c3802d002e017c0268be517d605e4774843912c62fb42b28bcd20322ec44bf898513121ddc04985711306191c2f8873f0a9e1974386814b0e82036406b872688930e5c2e585d30ad22f945d88bf717ea184c2a68a6287cf0eec00b89ed0c2e27aa1eac313028b07e45da413b80be013401690630126191c39f865d0412005c80c814b01aa2ca2048c1451e7900b600b808d04ea00b402a82610122104c09d83e71f3e3cf421083d5019602bc3e2858d0f7d0f9e09d841304c20e5c20e83d51242169c43c43d5932630ea09dc413082e106c20a8f290aca264c61440918c5604ec0168261201e015413a80170272023404883e71f3e3cf47f483d50196248405780650f7e059c2b7875116f6056457243e787aa10ac7ee43d596fe046459f43d192b2083410982cb07a20cf433f43d1981e10ac605433d8626184c4c442cb841a311c2158c3884272f6c2158bd6841b10bc21c8c2c812304ec0168261002e017c046839701220cdc15e820d0b4a3cf41e880d504260b2c28183e70912095c7c2420d812200b40468261066e0af409d900f002e017c026820d1e7a0f4410982cb085a10cc5ed8c3b04ae0cf2192c3250125084e1cb85cb0baa139c256821287a300b404682610276403c00b805f009a2cfc593892104ae2cec19ec09307420c964b786468427017c06a8491147a29042c78f84841b0e5c02f85cb0baa10ec217813f0a2a12b45ed8b3f064a03542488a3d041a3e12048c13b005a0984807801700be023402680910b4a417c04986470c921cfc39686cd0d7e1de41ea833d065214044c983d104260d541d08bd487ab00b4130813b0122169402a8017011a112418989890eea184c05780cb188d024609d802d201e017c0268091027e417c04983d5181e10b460943d58c8e1cfc366813b027e00b4807801700be0f54194842d08662d0c1d08c3a827f10ec2178c44812304ec0168261201e005c02f808d009a04fc82f80930c8e1cfc36680910ef32f4c6078f3d12420e846064091802e0244224c13b005a403c820413f885e303c0488bda827718ac09d9091005904ee09d802d04c2015400b808d089204fc7d187791e7a304c6058ee915a202c4606477984c2403c02a8017011a19fc281877913261ef418989850eea15bc5688c288f7b2f5c24d8f608cff30d45ef8c4b1dd20c4c55e8c3e827f017c026813b005a0984224867f0126403c00b85a5027e2f4c79e8c0b1dd22cd2224c13b005a403c00b805f011a01341dd84490b4a417c04986470e7e1b3419e8bd31e7a0e844c98c0c867b192439686bf0c8e1cfc366865d005a403c00b805f011a013419485030912264c1ce83d1000e0cf2194c01700be312c5ef8329074230fa224c13b005a09848078055002e017c02685a520be024c323873f0d9a04fc5e98f3d07423034035909a827f192c38e86fb09ce00b48078017027e184c4c484f50626142c5b5413b805a424409d43db88722ff21d0c35507c50c964c4898109de25e209dc325074205e409d843718150e86192802d201e169400b83a117a6302c79e8ee9086e3cba1d0c02d201e169482f805f009a024c325871d0df60c9400b8b2316e60e841898985131215bc2c489830ac230d42198c2887432f7c21b8bd6864b18ac016900f0b4a417c00b805f009a024c1d086470e7e1b341928c131e7a10cc606835515a50c96016900f0b4a417c02f804d0126192c38e86b10c921cb435f86470e7e19f432e83a10136098402a801707aa0c4c0a58007000a427c107854b04460c921ead00f17be10cc1e8c6490e5a1afc322873d0db2403c8328bd887430eec2d2801700be013404986490e5a1afc1e88f3d09ce0e5c2e585d5095a2cc42488a3d0742162452043d1887e0e5c273843d0776005c1e8831312c10f4621f802d04c242d209ecc0b17ae024461a413b82f205ec609402d811a175c2e58ba1005902c6034906b0f7d00b601680b10b5e303a058c02d002e02342eb85cb016204ec2d2813d042a3ba41718af10ef23f04162893d0b1a24e210ac413011a140400b813910f230b479c83e90a1e059c60c8c1518620f0c415413d88260234280801702720e5c2128879188e24841f4850f04be204c81789608277104c2d28f2118961094210907b173d02c60bc802d00be013409d813d0b4a413404986490e5a1afc05886db178a04ec016813d011a169482685010a06122403b8bff167d02c60468503091214040268c470ef2143c79f80b0827b005c2e985cb014202b42168437087610cc5a18959178230ec2b4854d14be260c531856f063e408c4db8285043904ee0168017011a04f42d2813b17922f045e58613019626243e187c5015e0c4c815413b805a04f42d2904d002e04ec1cb8ee907a2085418989851fc6262210acee9072e015c04683d5042a3f7c12f882e87ab31145ef80cb0891085602b8017011a184c3e28215015e097c82042158272032c063821516fe059c0ac908087a3) (ReplayFast.packedGroup 6 0x7a42a5820f08660f9c1ea420f8b4a08540a280a7014202340a98025072e02b40f4854b0442415c01383bb017e10fc209804d016210f41f783f3074210fc1cb843d016202b4050808d042a054c012822120ae036c05f8413009a083c03080930c8a192439e872d0db21afc5d98340841f02b4050808d042a054c012822120ae02fc20980b10baa172c1cb84ad17c22f7c593861309221ee43294145815a02840468153004a088406d800509d6083c219814507cf05f45a48b3b07c715bc5934145a0ae001427583d5067a05142a683e196920f6e0898b1a87ab02fc209801707a32cec0898b12841f175c2e582e3072e02b4050808d02a60094110905701b6009c1dd80bf087e104c02680b1087a0fbc1f98341041e0e865b8806100590d065a281131631083e82b80bf009a083c19e806116190cf65f0854d1759083e1cb85cb0ba615a482b80bf009a0924030820e84932f845d68b270c260b144a44215817e104c00284eb009a2d9412e8215201e3ddc7f8843301622d8c04986130c8a1924325873d0e5a1c7436c86bf0df62b5c2844215800a2d941cb84eb0ba6172c2b48b510a9a0cf47f8843316c60854124433d800a0ca680381f5169d08560028b6516a215341cb85cb0ba615a412e80bf087e104c02680b1087a2d8c30987e9041f024c32286490e7a1cb436c86bf1765050e0338f4902a6006406d8143015d052e05d80bf16fd05260898b1480b3001421d80b1086a104c050808d00b22d7c61f8bbd02a62cec06782c51fd9050e063816a8277044c58040d7800a02345ae8bd71f02054a02cc00509d60f5c02c40b182fa06045a2405980c60eec026802d8126188c3224017809a018c319909c800b01640168005002e02c479e8003027607e47e040b18b4600b406b800508262fbc7d18142802f001401680170162052409d814b062626144c4858d06922e1c106c33b12a5052e00281491e42035c8018f3d18263ba421282148293168c05880050826035c00b85d70b96303c7d1831317822cfc16282e3122104fe82e891a8163001406b802d002e175c2e580b11e4204ec79e84250842419c0348627068208541a48f271dd20b8c606833b123504ee56c8bf6816300140588bd302763f7c1e7841f0c5e2f7a09dc42315be206c5ef40b1882641cc4b18c22800b00b409d800501620f6a09ecee90ad102c6002813b01ae023413883370162092c1f385a3057a017c5e08fa3167e083409f80d502ee3fb2058c13b01ae168c5ed80690c4e050a002c13b01ae00b400b805f009a036409e900f20e2024c323873f0cba19f436683d508920ca40028c0f1e7a302c7748c0d016215bc1f183e1000e00241f9814704220554111822715b60324044400587a241c406c805f06261dd40a58149216e001406980d502aa083c1118227044a3ecc7ca854e865311241ea80d701b2017c026813b005a04f480790710126191c39f86cd0c8a1cf431c80170652303c79e83a1181a01ac79c84290f062b6a194c44907aa036402f804d027600b409e900f20e2024c324872d0d7e191c39f86cd0cfa197400b808d062626144c4877502960524003800501a605541078223044e089485b84f70a9e0cf42c4832907461224281454f96362bb45d580450ac913de00b83130eea262402f809b085a10a419490830c26020c58d8045175511261ea80d701b2017c026813b005a04f480790710126192c38e86fb002e2f4c22483d117ae13dc02a8fce89ef2f8400b84890f7a13dc33f4449889204f48078bd307aa036409d802d20e2005c046854f0ae341741a4891a8a9f403c02f82bd16e22c9c28180d51fc1112609e900f01ae2f6c5e983d501b2017c026813b005a41c4049864b0e3a1bec323873f0cba005c09c842d124d0f5606b80d900be013409d802d027a403c83880930c8e1cfc33e865d04de11242a783d5181d153e06b801700be0c4c3ba814b029200140698155041e088c11382250b462c545748ba51f46011404d8082889309bc8078bdb07ab10bc2c541459f862f2a09ec13b028a0f5406b80d900be013409e904d0126193437e871f0c961c7437d801707ce2f2c5dd8bc51782015c215844917910f5609e813b072e153c1ea85cb0ba615a40168017130a26244c185892151159606480828a9f04ec0a2801701ae04f42e585d3072e15a406c805f009a4134049864b0e3a1bec324872d0d7e04ec1f38bcb175a153c36d863b1791153e056897a87cf07e409d413d8b4604ec06b81428277035c0168017011a2fbc09d83e717ee04f45f587fd0856153c5e6856f00b627a22a7c269207904f60018bb117ee174c2e58607072e15342b48a5f130607d409e82090ade082c5f688a51e72090a09ecbcd04d22e4a09dc0d7005a2fbc02f804d17ca05e41f38bf704ba024c325864d0e3a1bf437d871f02762fac215805717ca2fdc12e8179002e04f45fa844989ee184c24485970a960eba09dc02d17ca05e402f804d07ce2fdc12e80930c921cb435f80d7002e1124807813b179911265fb8bef089210b436d43e7805a035c2d18bee81af00b400b85d70b96035c2098417083610543068f29176e20543fe854f1dd230345de83e70c5d153e20b859087cf0b8c59d8313058a244206bc43f005a181c06b85b087b707e47e3413d811a140c24d8bf081af0f9c04680d704e2)) (q (ReplayFast.packedGroup 6 0x249203bc97f000a2a7c79e817900be03040288421067600141a08503091201da1a0c069000a02b4216821d04463dc219ec08d069208340028ac3152e3e1c560833b0c2626f2194c0690c0e3d4410e4215811a0d24106824904290b2e21685b0849300145618aa1152e15bc1898bdc842b2f3443b8bf6841b0234106806904d608840d382139ede083e0028fd1153d083604685d70b960d241718feb0626001454f8aa5152e2a4419d82c5121d07be0028ab480ef01dc5484145800a2a845528a971f0e0c4c106408d9fca00145558005156a169482685d70b960b8c04690070956059c02f8005153e2a445618a9715362a2402882c5084200d40ac80b5101e3e6c1eb880c811b175c2e582e30b4a02320a1c31312290236002808d1541032e065842d015d035e80e8074811b0c4c0028a9f15222de456140318b5e146200bc005152e030c55c4005802e00c406b8fef002e0234136833705a2001408f8fcc800b005c046826d066e0b44002901702562cb206bc01700620234136833705a2001457a40599e3e2e2c81c4031841e07bc4b68017800a005c5988b5900ce02340184017802e016406b900f029204ec1248ee900d60014046860702862d740a98027028a0fc20a1c06b011a013410981532096009c06d83f107de104c214843307e6050c0498061164e1ec45ef41438c8a1cf436c814307761112109c005011a01345aa8b1d1eee2d9405e84250126192439686bf04262b541a7835d16b60edc1ce84890922140c5b142138c0e051621485b0827710d47d140d780b23ba40358005011a035c5ae815301b60f9a06bc01700b2035c774806b011a175c2e585d503de054c171802707e205142148433167e2f046238c45095a0b143098491126d035e002808d086a2b540138f1501ad016602c8215201e084c033808d02a6036c1e88059042a403c1098067011a054c06d800509d6403c09d4215802e07bc033808d02a6036c16581f904290b2e5818b2882770b1c09d856f07b50b1e1f18b4885832fb45e6856f17ed01661078058849305f40b98b20842b2c940898afe841f02345c1405980b23e8c00b81ef800a035e5aa800503f22d4202cc017011a028421c80d702a6036c1f38017015a028404680d702a6009405380590297156c0f44149a0c641c45e640598142023400b80d702a6036c21780590287052459f4059802e25fc217814b015a028404680d702a6009411080db1fa601842eb85cb05c601642b840d7800a10ec058842f029610e4209804d16aa2d7c5b08b6316ba093c03183bb0126191439e86d9209e2d3200bc005011a005c5ac8b3100ce00c60a980db02262c2200bc5a5011a181c06b8017201e09840a1833d042610fc03583ed07e241fc443401781ae00140468017006201ac77483f116ba009c0a94031802e169406b800509d60234018806702a6050c06d825f07c20e845ec8067011a054c06d800509d615bc7e94031800a02345ae821300ae2e6200bc5a5209a035c002808d009a005c281848903de0f3c03583ed07e20fcc0148027069e0d7478a8b5b16ca2d447d08031076e10941d186bb0d7a1b0c39e873f0dfa1ae4312867706f60de4320800509d614740268f7716a6067c7eb800b03ea0b1c16084611e7507be04685a5170607ba00bc5cb0b4a174c1cb8569209a035c002808d009a02c400b83cf00d60fc4013834f06ba3c545ad8b6516c63e841db84250c260e7c3f486bf0e5a192404980b302963ce456540178b9616942e983970ad2413406b800509d602342eb85d510f2005c10a814305c612b412f820f00c20b2c2b78fa7187e2cec30982488597019c0468153019e02c45a48b7517960b147c280bb170d08562e585d3072e15a4002808d16c22d945a88b630426032c309854d00d2097c3f380ae802f16941cb8879000a02c482680d709d6023402685d70b9602fc00b806702a6050c17180db04be083c1a080610126192439686bf07360f842488f78802f02fc1cb8879000a2d945a88b5f0a9a005a109c0052109035e2d2800509d6023405680d7065202c410a900f20ae0f5416582130ade1124614842b18750f5605680a70b4a403c19e80a1011a054c01280cf0652104c1cb87ef057a0f54490814b188a2cfc5ed849100c23e121eac5af08790cf600284eb011a2d845b289211fe1085600280d7065202b405085a5011a085419e8153004a036c11083d508933ba44908c2c867b2d842158b5c865302b4050800509d602342168b4308662d8461d81530ade00941108bda842b172c2d285d3072e15a406b80ad011a175410a8921188e2f04622854d0c262cfc25682498922293210ac5a5015a028404681ef02a6009406d822107a9083e2e585d3072e15a45ef833d049107be00284eb16ca2d441948ff081af02b405380a10b4a023410780d7016207bc8079057042a054c01280db03d2112421f8561087907be10780d70162169482684f681af02b405380a1000a13ac04681ef15a210cc06b856f185113de05680a1011a08540a9802501b608841ea84499dd20f9e59c811316210f5600284eb1fa60f841d0c56f07a1085605f8413015a028400284eb009a2d745b28ee91fe22d7c80384ab043a018c5a78acb0446024c01783f71f2e01d2107c0ad014e02842d2800509d6023410a8153004a036c1109057028a) (ReplayFast.packedGroup 6 0x43a369c5e50bc2075a368c6d11d4e0f0c74f46d1876e0ef475146cd8b0a103a365c0e102991b260e981d5052e0ad2361c5e30c151afe03281688d7715fc30546b786ce0d942ef46b588560eaa358c2630515137e22f84de8d5f0a5415946ad804a03fa351c5ab0c150996132828a8d3302b422c46898b5a182a343c57f0489032e1318187019519de0c386768cff040408480dd05650e761a8839c8cfb15f43054445888a164a33dc35f072119de1388ed88ceb10dc1bc467385220c52333c02903ad19762158378828b15640a2465b8856116232cc5a90c15194e04c809706651936014838e83b300940ec464b82ca020a324c2bd1f09191e1f7868e82a7162c0a9439f86a20e7a221c6d90885191628284da8c83032420480868c7b0d6c1c8435f86c20d7c2ef463b8d361a3a170c5430c150b6616c85d105c1035e02e80d68c6702d47cd462f80ae3b92316c275215518ae20f8f828663015c1984629808a3b9a313c05d215918960028f868c4701147f3460d81323d9a2dfc0051da101d602e807484230184108414780be051a1cfc053073d01c602e807087bf018c1ef439d80a60e721d1c0530745078602881e0821f013c08743dd80c60f72039c05d00e5165e39a87288b2b1cd438745918e6a1c122c7c7410da5162e39e90768ae31adc35645658d6e1a622a7c6b70d11152635b867a8a131adc32c44f78dfe1b9a275c6ff0dad12ae37f86ca890f1bfc33344858e461c5a241c7230da9120639186c888c31c8c38343ef8e860fba224c7430e21111635a8720887b1ad436e442f8dfa1c7a005c73f00150fc639585be87df1c942df400b8c4a002a1f6cc2310f10fae02a87ee87cf01a4779421980d208621f1c0451dd5022e032808a810f019404342b78bca0ada15cc5e50571079e02a81e687c301ac1f543db80d60fba0f5c05503d507a602a81e883db01540f6422180d2088210dc06904350876034821c843f01a410f43d58bc6120a1d5c05707550216032808481070194041408980ca02221e8c5e10a910ec62f18486875f178c24043ad8bc6121215ac5e505690aee2f282ba85671794159414d80ce05320a8c06702a10ea602b83ac8743015c1d7437980ae0ea201cc3cf00710d060028fca867f0d8c76f433d800a2b0219dc00515710ca60028ab28613001455742c7800a2a42160c00515190afe0028a8884bf1a54124c7230d0d076e2c0860a8323161412041538db2111a0a2c057076101660fb805880ef19cc39686ae80b307ec67740398012175c2e58059001201dc197906100ee00e40a280091f7a24e40a7c00515222aa415f8a9e828b3f94004826300ee0cdc0c38fbd0c5213745c2811b1809024e35a86d080ef172c2eb82df057a01dc004826306860ccc0c380051f0e051203bc0770012098c1a18333030e3eac0318039200e12ac7998223000a2a4c54b8f8715362a2406a803502b202d403881470c721cf432d4039800a00e203bc00904c60d0c199818701563eac0a58b25163a2c843168b450c52107c0498077028b41e44dc40938012098c1a18333030e2c743148b210956059c56381591042186c427407780c62c9c16382530b4e167459f854b01863cd40f0400980ee0024049834500ce00145558aa51552051431381f7153d024e0028aab0012024c807834900ee05160028aa515222a5c19d81db000a2a8455286071ff2036c54482431e2a089c0c2888b0c222b02049c5d70b960b8c0048349000a2a7c5528a91152e3f440888a8d05620c22004c005155601dc09c85d70b96002416e8092801301dc09c80090127023c0a2900f000a2ad401ccaa10b4a15bc5614009828a0984807805500ee001455a8a9715222a840318173009e09542d28ac3084215bc004814f1582184c01c89d10b2a1c7c37e864d0322024a01cc42104aa0014548804f152e05cc03180390126044405a8a8d1ff22a220a7c067030a032a004c005201e2a842b7842104aa2a440278a9702e6018c13080551572005c04986470e7e19f43668039029e088c1088009033a0f7c54d83f715062a2201cc64b0e3a1ac4323873f0c4a09540028a91009e2a5c0b98063057a019c19c8307064e184c560818515a2054c3518ab3019e036c54d8355151a067401c800a828b403403b85d70b960b8c0a2414b809e014459241458272023c0338005153e2ad454b8a9100a209640318173058a169456184210ade2a847ff90070956097c110822315362a2401280b5006a035c78a83d7030a24f43098ac080ef01dc7f24143834a09bc02a814a80ef00145558005156a01dc0a18349028908560d281d4841b10542108c46828b403c0028aa5028a1df41244143a01a07bc2d28077201e00145618877154104fe20f8421189501de7f2807720190236135859c80ef07bc03b80a9013a02341a4820d028608741948237027e2da45b681f116cd04fe11185d70b960b8c09f897f02f2017c10a833b018240441ec82c1164a013c7bf42c180a23dfa10ac5d70b960b8c5d88bf70cea0cfc1a041438bae172c171834912fe08541608b6916d62e1c59082c502850b0609f817900be0cec060901107b20b1c02780930c961c7435882c10ade0de45d642c182f22f2c5f082c51e5508561609019206d01de0028ab5011a083410a8f6f067a01dc1cdc005152d0de616283418c1e))) (q (q (ReplayFast.packedGroup 6 0x745744aff803a003458083910bc22bac57f4b0195d6178c57fc60b15eb029c051850106792bce0df900495e32bc46338c4d02b23192578caf118a2056c64e4af182ba055c6274aed8c162bae00e800d0afa15041c74ae98afa0f82572cadf19f12b8e142834c95bf0eec1e08eaa95572aac3054ad980ae2b6456dc3bb0782373256cc05715af31d41d98c7295a72b343054ad1990e046c65346bd8d7a01ca566c01d001a15041c84acb8b06182a564c0ed08ed2b1e02b83bb1587383c08c8e48957b394c0ff8e7a8f33015c02a83b9078a334a3a8c1f103ea33ca28dc7510a351e5e3cc87af099a1e5a3ccc4b9097a1e62091cc83024632aa08ac12b022a2af4560cc710236318a55ec1271573044464641158256320c6338115195504ae095812f023204946c2412b825636a408f8d7e8257044c0958de8956b046471e4ab3823204946c64aaf93064052555c58503a92aa60fc81f51cb11d0e2c181cb0e860aca552c43907552a8604d80990b39164e203835d07c111160d781e6821f05dc06a810e885f0dac2ef427980a61534031856f033e09e410884450d0509e613c842f0b251fc63f881668de712143794a9f88921a3a54dc5650e76181254bc4650c02177a549c3751523147429749938b6a16dc4c94a8d86e614ba544c16702ca00fc0434a5f89d61c2252ac29901ea0ae24c0c5850102090a4bfc043011525b673a8e830ade3a1249cc51d124f14c43a8c7510e151fce03280690b06072c12247d78ade3a023eac5e30cf91efe0de85368f771eec6a283f51a811eee1fb83f91c0d1e9e162809f013a0cdc1a347738c2e1f523afc4f708e10b163b982c50ee2185c3af46d38afa1b4a3d2c5310f0f118434a477180ca01a4142896c8edb0a3c77f476b851e0a8a162c773058a185c3c3476180de0f5c6b4475b89a61cd2217c42f203d1d566d081591a551d4e19b83488e971a4480246d380d60194228840c8c7706f44b142c58ee625ec3a6863b058a1d6c369820b013e027419b8771124d1b4e03487f30da605640ad8da48da71fcc03280691a5e055c6ad463b801e01a4010860b0bca18ec369874b0ea61d843b587be8e97003c01086d30bca01a43a587550ed706ec1058b8c8ea70194033814115922bcc0ae8b4a8e9b027c04e806b066e0022162c0210446188c04f81e700ca019c162874d0eda05042be876b00de26046a342c58042088c31182c50b562952162c0210446188c2be80e700d601a43a983430af61e943dd82c50fad1d4e2be834906360194033875304161d543d3893900de25fc4c0cd4903ea313a3a9c293062a1aac243857b0ea61eec0348067028205844c0897e94ab01a40de897f1272082c72b8cb903f2393249cc9390ea928f627b87390c09282e2bd860a93d31474105857482d3019400f800f00ce04140b449b98bf63c1a3c0c45d096e11ca3b9c7810ee625ec3ac81410f8126de00f800f02010b1610583d71d2a37ec1628e76932711cc4c2c2a3130715943744981845638b24bfc06500d2019c6a38e25044e389a3b9c7730eb225ee032897980ce059a3b9c2e512f21dcc4bd81b909e61d9c15887ed04161fca4bdc77312f2027c01081e700ca01a4033897b1a8e38a46ef8e25193e089c1a181191c3525ee03480670fda082c65081f51c551dce4bd877292f31dcc149875d12f225ee19187f892f301940348067062e1a9c2c88979048608fc2c181b90fba258c3f649798686378470e8119194525be2a985de92db15fc12147f380ca01a40338d4b1c3205746cb47718ee20c8c3f949638a3a14c249cc1410f7d249e03280671272249c6d5815b1ab91d6e30b875a927324e470e46378c6e1cea4acc5e50c1518ee00f800f0bca178c08342cd8bde0a4c17582a30c760b324a9c15d02ae354a49ccd9902ba3532493c15702b234c2490c267035a07a2487c261121d246e0218086922b10dc31741b5836606d42ef491180c2092c80f490f834a07a2202c4050c15229621c83a0910f009c3f78ec5020121e6269870588ca1c123d1c51d0a691e6e024867a8f2b1e6c3ca83750f451e6e1bb83710f3521de1fb83f51a6520be37187149043015c252481b89ba0f7240ac3c507823822409c04502090f7e2b783de901f01a413480ae901b038478a47fd809200aa3f7c527064f17fc2ef407784aa067c16281e100ee0c9a3f4c3d10b02160c04547e7893610dc1d0477d88621df23f1cd8f1b22126c6c447bd818e021a3dcc08102d51ec613183368f070d3406585188a37146c298410981b60532081c1090022040a3bec36307551de62c887148e1f06f411743958e1e1f8a1c5c38b002a0e523bbc0c9010d1dd6021840706ba0e323a8c56505411d0e2ed83d08e831b84381852f0b7211c239fc60109591cf630082dc8e6b11941ea472d87060f42395cf0b20291ca621f84af0a211c9e13483328e4b03e41d647238a4a148c015472184fe282a38fc0fb05711c7614285b08e2f0a4418c471180c60184383470f8c2e1fa2383c51d0af11c1607d83d48dff117c27246fd84d2400237dc01103a11b9e1ad83788dbb1c9c2a846db8086021236bc3d31f722b5236ac2b1008a075a360c6d502ee1b0236ac6d51bc205fc71746d582fa05e40c08de28d8305ec0bc8e008d7b3e9435e40bf817e02cc05e8d708c57013c248862b0d82) (ReplayFast.packedGroup 6 0x15c194860a9417139c05380a3003a00642d187b70cb22b5478a8f7b00123ea47b747b3800e139c410805718ea318c63d8491076a31cc3cb805518d6015c63a801d001a11442d1838f18fe15ac3d9435986b216bc02b8a0b1556375c1e28dd495570ef41dd8ddc9417015c57a8c748f6715343d9496f87763ada3dac3c51d610d663db83588f3330ac1e08c1686b31ed435141a389ce20846598d1d1932142c24887ae800f068c1ac80070f311f660e087cb85521e863c385368f330edc1de85930f3214e22c9c279183d14e61de83b7077600146218aed1d790d6600381a300ae0d6429c83c50242383229cc057000a3b0461783c115da3aea1acc1a3000e015c56181a3078600142c9800500ae305c32c41a3800e015c0d183590a721e8468a8d13077e341c02b8ab115d91e860d183590f422aec68e83b315da34323d0c1a306b20ee41da8d0b156e2bb229cc00703460d6429c859384f2196229cc65900ae2aec55883b515590d6605380a300ae17542e584a90a050d5e3da8f6e84f3007400685e30bc20e420d1c0571a2e348c1dc82791a3d001e0d18359000e143c13cc33d157e196210dc47f04f1001e1ac8007003a00342c9821b067a347c1d983571a1d086e00383590b2614e41d9801d001a1e8410d87fb06ae33da3d0c055003a00347e2835719a109e63e58b128437029c052801d0032003400d821b04f211fc0828b1305622b543da8f750442002412087a10fa340fc7f542798f6e0c24305421b882e1f2c6488cad02e2086c67082530b3e2ba42d58d111a1209e4675421b814a006c2bf821a8f9711fc56647b7803200342f285e302091ed60538055003a2b543d5c03903dd1e867b78aa30c151e5668d83f918c114e61ac8007034633f429c84d3014e028c2814539956e0cec00c800d020a135c30582ad093a125c56685df1a1614e42be87950f420dcc3d5459386b2015c0d18d17000e015c67c8ab10652029c0518019001a140c26981050c160ac4660805700aa334c2d581f119d90d660d1859306b11e6600286588b270edc1e0800500ae14342878c330cb1143602b8e0d0232391a1acc00706b2068a249ce3f077639021abc47f06ad0d66002801d001a0d6423f8391071a076e2f081da86b3015c1ac83bb16210d661ac848f9c0e046472043598a1e382c08c8e4486af0e441c6858116250b262f18a0a834714343e586170fa1068602b80551d1e1e647464007800e015c63a8d89023236ba003c007076e068458282c10cb106861db8b0507763744160801d001a006c5554007834231f42868007076a31cc0d184d10f95068e54582c10eb62b4a003c48915160b0463d8497093a001c3ad850f18f22b4c56c400780aa31ac63182c100961d1c3e58b1d18f22b6420b81a305920b0c63f80070a961694637805518d615b40f8854518d1001e3a380070f910b260618c668347318c0b88c66800f0d5c02a8c6b18c62a2c160804b0586001c63f828d12dd068663e81a10f2e136463d41a180aa31ac63180a70096319c08e8c7b0a1e31e456c84170766030c1648399091e124c0d08357034601740318c4d0b2631da1abc05518d6096c1268c7f0b4a31ba0d1c171203e3cdc1ab41a180aa31ac0cd81a3034231a4380872f0a8a14cc30287d886af04340f041a1834606841f742c98f6e1ed2003cf911f1a0e8c003835906ae3e141648b028587153412d8f911f1a0e8c003835906ae3e1416482c3160718141f7872e95eb31ec1dc8c788f6f185c3db450d8a0a14345818af5161631e458ec5a91516182a585c505164614345818b0b15ea003400d8b1d156e331415882e103ad2c6e2d48b1a964714345818af5154e196467e4b218bb217342544b0b96062c2c58ec5a915ea2c6e5898b158bc61962589c019001a2564082473989561ce2585c50d156e2bd458586a319e12c2e02a81f119ad2c0e2868b0b1606411c26d8b13076e2c6c58a81191c0d18ce02f86329637136c2f1904715ea19647204b1389b62c4c02b8e4709b62c562f18af50cb12c4e2f18af50cb2015c08c8e0c9607187458983bd076e2c2c581850d00aa006c58d87e1162a2c7458c85450da92c7675e85a31d7d2c6e02a801b0ad61b5458ccb1903ea07fc74885af1cfd2c6672a8e7103f216bc72f4b15877a2bd402a854d178619647484b13899a143402b80551d823a3c2d781f91d4d2c2e2868b0b00aa015c6e08dd50b5e07e46e34b0b8a1a2bd400e800d00360edc58286591ba22aae585838f16262aac6de4b1380aa07d46e14b0b80aa370c2a281f51b792c1600e800d0bc617841c88b0a9607143457a8b031b922c1432c4b038a1a2bd42668b031802196475b4b0395ea015c26d847f0bc619647588aff876e3aba563cac71c42056c6b04ac782ba055c6a8450d958e14341e083c515fe2bd402b84d9185e3aec305857d00ae0154747801d001a0e3c2a281f51cdd2b1e28683c1078a2bfc02b8b03158e411c588ce03023238fa586c5e114152c0e28683c1078a2bfc57a8057161a044c59b8e0f1c06136c23c8b02961b2bfc28683c515ea015c56c8dd9161e375c24b84db16072c0c2a0860a8fc7049408c87e29613015c6f581131b5d2c0e2f18af5003a00341d6860b0afa0e3a286c05715fe14346574b018b0a02042084aff87660eec05380a315fe14046874ae9814e)) (q (ReplayFast.packedGroup 6 0x2f2628e87a4930b26143c045098dd2142409b4bc588a2144246cc8d911bd297e1ff8a5f15212f0e2c385b09783010404542eb851e0bac150442f8c2e20221b4c369085d2ef645d8619115927661ba89d88f5f00a400a87ae975b02b404d8bac9777147c2c48572976f01bc1ff4a978c3a2a5a5dac61712052c7630e8b1c941f283c30c8a1e976729fc30c8a6a975b0a2c05247af86d60d743d74bab871a0f425d4c04101092e963c382a697272e4c5a4c61f169123662c488d8974303240424b9f89ee11da591cb230c32187451d4b998c3229ca5c9c8610c3620925c6c9a70c36287a5c5c8610c32214247ec90d0c3223f2052c42901492e1e21483e0970b0ddc777443186c610c41f04b8384e216c25bfcad508521042392c3850e492dee38a859115212de607f83ac96eb2dd430d861713752dd64de861f14d11bd637a831896532dd430d8b2896eb26c430f8a3a96e73ebc30d8ffa8c4318845b8c61d0c3e185c4e1462196e2186c3108a7696e3274c30c89c096d32da45b5c61f0c912da6486861b11b92d9e013801502092d9600a81d696c7039c1514b6188d600aa5afc36b15a92d76785867296b713dc3844b598de613925aac03301ad2d4e39886910dc20a8c2de847296a302e406b4b4f8a16054a5a6c46d0bbd2d2e22f86ff1e0211c25a4c617104d1cfe236873e968b03140164b43889a029621a85b08037006c0528220967f186c30f899c964b1eb4592861b11fd1c5e38b8f0b20092cee175876a96730e1c59ac1cd07a12cc622885149317263430b898a965b0dd43d14b298c2e26ba593c61713912c96310861911bd12c626084c309622792591ca2b0c2e28b258ec61710a52aa647e8a978c2e23fa3f1c5e90bde231a3d6c8dd0c93185c46f462d8032182a315c1310fc501de0be80768c4f05fc315460d83f62aa2283c0510a0d123e2f18a96883b161c31643958066123a059c0b30c4d0d5e063860c814f001476e40a380be018c5af8ee916ba01845a9900f16a241cc5b285d30b960e5200ec151004e3d240558ad50306002200cc01b014a088400c80a31e2a3ddc1638fe501aa015c194801d014e2b540f7841d06ae01547e2824d0f5a0cf4281848902ee00247d88649066d038e0c280e29637017c030871696272c4c66181f91cb92c4e0f881f519dd2c4621983d2872b15342b48394961f10dc24d86e696170704117478181da1e02584c7150b2218ea582c26103d919e638186789607009400881d695eb177416f4aed81920222575c43b15d3061c2804ad9808a041a566c3770f4517de2fb85ed0be62a12561c6010bfe0ea2071c0e31e292af60d381d4955702e420d80d6927f14a4015491186b61972410c55915490f9e0d683e68e8f2af40fc87468fc3010c041450d98f6047c6c74359896e12e413cc4bf145506860928dec800f001c0d083590a1a0edc13c82c70cb109e613c8b328a1b001c16381a1151e1434305479789ba3252286caeb0a190d6600381a106b22bac0d0800706b209e4163860a86b320841db83bb1c0d064e2f184da800f001c08983590f2e001c088839b03261f842878cb5152a2b0a3f0c00706b2044456c47c98b8e1704256419389b2039c0c984da86b3001c088839b06b11f1e22f84708f5f07441e84681927e1a044884797800e044c003811715761dbc0d087971a1a0ecc32c8d1c8f2f2bac56647498ff6182a0d0c0070e92039c58481a08e93001c09281a08e8f07d472d448f82ba123a283c061033e002a247c0b500e5086e30082e28343001c02b8c93022232ba025c5d90759003630287390791001e00381a10436123c3cb804b0b52003455587ad16360b0e26d84d9032711941d6404b8436123c3d787970342001c273805700aa012c26d84d90a0e11ec56c84ad0b9617f457481931a32341c6698d13084e096c061850b0e8e0b243e3837302a5064e10d848f0f5e068400384e700ae1e5c26c84db08f612b42fe8ae915b2122428384af00aa108c41081930766142c6688d110a9a1f220c9c0550096335c690854d0f921f843a4819305852ba605380a50b392b6602b8ad3995a32c41d98cae8f2f123c003800d0f2e015c1948ac389ce196428a4797800e139c3cb8ac28da309343684ac3800e1eb4247800d0c15208664887b38766325a3d7cad918f11eb627380a70146015c00e80190baa172c1638ad51e2a12b424886250f59003600c800d0bca178c0828a8a8f2f16a428a46d184a63372286c2c7151e32441d98659192d123e247850d000a015c3688b0f0c151b4600287b70c15164e76583ac8a1b164c1e0848f0b5214322c9c48f0436015c71f80570232380a247c3bb076e086c2478005160a19646e8448f87760edc002821b1636123a245c5450571086e0d0800709ce015c245847f09ae086c29cc5d50b9612b210dc1a10436122a283c17502fe320a245c2c106b110f621e844686b309e457641a38dd2159415441a1800e139c1ac85930342122c28385110345141e27388210a221e5a245c05709ce20846898d151926141c24585110f5d068602b853903421b441e281f91d491b4602b8ac28b271b443d983bd0b251b463d9800500ae01543688bb90cb11b461ac87b3000a015c56986d117d22bb2569c1f90f65164e00283b70b261962566cabb14171dbc30547b3800e1ecc1ac8a0a9557) (q (ReplayFast.packedGroup 6 0x383c7768081043e1f42067c8d9067215ec2f080412036182c2a2839b0ff63fac2b580cf00c2058c7f2816f061a204c01281d1058e088c142804f1ede0d241258fb11f520cac7b442118ade0842067d01b00820ce42bd85e10c160c243fd8feb058200ec70d81d104460204142871d1ede00240f7824b1eca0d4c7e281651f623d0413d80cf0a0e1a2a70dc1651c1f00a40128f151e8202ac705cad50011236646c857b0bc2382c30585d307a2383c1588e1987361fec08d82c69c1f0b041cd8111058d382e17a8e089a63025c6984e098af6178430583110ff5381e22887769c0709b40f444a38efa2d2c2514e0184e216726ffc437075537066e088ba9a3f267418e894e99e333c475083b71d492f9668f8be5144937ee05283d291b315ac46c4deb9d9a0a646f54dc78bfe30b42ef4da99b52371a6f5c0f10569378e1ad82989877257410589d0985306ec38b460d987632f43068e50899f133c6144de1837640126efc8cb041624226e0ca870416267246cc8d9008637040638087080e0a2c13087ab03b537763008b4c9b9b03c40154dc191b237041ae84071236026c56a4dc9861e0aca14cc297053200aa680c3811a0130b614d8c2c9b832364320857b11bb23742d84ce9954216c2320c0430c8123762bd85e10b6a182a17ac2f50c2e237261dcdc119d123662a288d8985b0a7401545b59e260022238c5b508e123660408c1d008630b4032857b0bc230ec1c0860b00323cf468083110ff6237417f830111b1340607d88da956b340455a8dfe9b8f256c19189229877010c040857b0bc20e340148c3b048208843058269001130ee13f81e90f56182a277c4ef147d28ae15d82b9052a0c3a258c4b1187628aa46dca5505720a5c01548d991b2236a6e1c9990b1226526e0c1ff03e2333a6dec0fb057530b62bd8c2d0b4a0902616c57b0bc2023405584350e4e002430549f18c0211b414e85de89873b1401580f307a91306260835989860d6210dcaeb043613f217cc08108190bd64f882f905ea24324f8c9d305fe237a17cc2f9185913064fe8a3b098229da261c4c7098627c2674ce790c1a33a246ec2fb11b936ae18082ef124536a6190831f122d1e7e30b879e81bb037406f85de9a6717a46994da5815e01e43f84a4d89f612b24d5c5eb149922f617f88bc934301e41418242933f267c26489a0933f26ac25e899e934312dc4d04a239446132425b89e49b33114428c46d7881a1b5c1f28eda93bb132c26889dc911b12fc268888c9b2f13244fe4a23944612f44ef47a18f420a82463c2f3118d32467038c910776380a31ac2e7129d12562fd846307ae13c431a8494951b30345464d8d8a3a2a326c2c209079e15e26b8c89b038223a2367c4350d9d35a61eb8a048f3b001c3ce449589e2125219ac263066935863988604892b118c24a4d2f86ee34ba6aec61b134d356e32c85189aa7190c2234d519112186c45d4d4d93fa186c4d14c9d993a1f1a6a2c6f10b22258a6a0c2e5056534ce2f985f5126934c604d85029a5f0dd44eb4d2b86e61efa68fc45f08c6288a225c453089602ba650cca105412e960e08ba50f45308e5888c229a373bec1a646f38ae61bcc2714d198bfa177c49fc527127d345e608802a9a230df41d64d0f80920e3c679c02903a90bd617a89d291bb0c0446e4cef8afa1042670c46b0fdd2dee5bd8c4a8d03067c12586809307260c23a4c35986a1a3a651c1c118a12d6e5ad8acc99431e1c3d14c9d96b61e8a3afc37708ba1d7c56646cf80d61b3a643c5ab069931ce09c81649883016c62087be98a306fc4364c4f80da059a625c51d0ae9312622d9052988f070449c46578d22195a1b4c43506d22b5237fc6ff0de615ca622c47516b62a421fec3d707f9310638484ab079930fe5ad8536987b129c25484370a0104160b28167007e041261dc4cd13bd30e623585de885310a41e94c358dda13825f0c28f03762f824c2c0ed130930ce1eb8bba969710cc1f04a2d8ad629c2510c01300520e324f1c3d716950c9e2f08521064d22f617983031179131677484a28967160400a807f070e2d8a258c4c5099227ba1acc4cf145909e613c84b1099e0d64511427984f2278c259427984f228824f1c4b5098e278a5bfc2ff05ee2dfa259c9ef0966290a618c4d9075d30b618188de985312fc26889e28d7f019c35f4c258a4a06da611cee909592dfe173892296c72dfc207445b88b616f45b183ac984306ec1504c1d86ba0f6a60cc03f0105305652b861914d1304e013801501fd30462ff85290bbd13b627884ed148504de02d8136980317642e78c00981f01fc1c284109803078c2b445358d2616441538c010a693036764860498170d74023838e980f26a4037888a943317a42f58a18980b17f42ef4c0186de039c1d64bff8f4a0aa25fec7150b2a15425fbc049008a0eb23d7c57b0f5d1c762bd83d307b610a421a871d0f5d2fd62bf871c97e3161c13a85b097db11741ba8a930ebf1d7c3844be588ba28fa5a5c371169526fe30e861f137d29b630e8a6c97c30b9c150442f885e202a5efc9fd17bb18644f748fd952e23f25edc42917b52e6602483908e830ddc3a046ef8dde185c5cc4bdb88a20f4a5ecc875021a228a5ebc09b015a0a2a5eac0eb08e52e7e5cf870897a70ddc2974bcd91d6185c4744bcb8bfe0b7a5c5cb1d1715) (ReplayFast.packedGroup 6 0x9447bf4ab3940a284c0868d7d060e35c40e98c68951b0574160860a8a5f046455983bb1b110a8e0ae851908fe0b042f1860b0c2e146423f815d190e04ac28c84d306de2a342d985b70bde17b449b830711ea0a8c34a84610a8214bc5244a8d8a3212bc1b78a8c829b0534133c01104cd2a362bf857d0af630340378891116622e428e8a8c981b287450a851d181a14ba632cd9d1b3e0eec6324c8785ca321a738c293062d360e6c1848b18dd35f6439806f12592b066be811918c904ae0958ac09a97018402f8d4a84cf009c1c741ad835a099c0f34e6f83a6085472ec295060e011415a4e5b9cb6270c0c788269cb706540c6885296970d745a54e598afe090272bc0ef0ed5394e07d8f0e8a13142423b4e518bba17442534c718bca31c2726c32d0695391623684a89c7f0c1c7874e3d860e1aba713c51d08c212147138530898b3b6c2624e2f809209ea716c41f0832109c76140d381a605bc0a34d83824a04646c1462d8b3e18b2715c139202538a614883ee9c4f312c0dc8209048138962f185df08f60ae2710c0810d992ce62c28b388e5b160439648879dd20022141c029110d09f6141827d015d38762f686049bd72a6c80a4d01808e3bb40804c8b8732016c68a4b8381d240525a8c7030a6d2be6231814109c10e36023838c94af098c5c147af80ca01ac207478f895237fc2534727985a3772245c1250222322a13fc61b0f1d095622f8474819f061c199401b8af6033c2458af914ae072c2b582451242006c0e5857b048e09fc1f982450ad6088c2f08d691bd600943d785af0b4a1df405584130866256478a8727067a3dd48268f8b057e0cec7f2817b006a2d4200dc0cf0af62be452b81cb048a1fcc13f825500360e246804e1b88d23c5252bc48b05ea295a704c59b044137ae20680db0d11295e2458e0889df13b42778a569a3f347c4e94db381561ace1e9800884ab09fc2bd824500d2178429d82550d66182a6c7c52504a930e6235836c84ff15ec122824707a209fc29282209357180461c45f78bee26aa6b4c245048e09fc1104d41839e37aa638c2950fdd2eb622886d70a212d3630b861f09a22692116c20b04592ae60958cab157231c257cc57b15f2122c0678b4d08a21044206837f175a2b525a6c5e10af6122c067860b169a00243468b4e9757016c1e44a9f8416378454f8574969f3dbc33682be969b0f4c5eb8dfa960b0e0423383ac95f3122c3104a3f8bfa2d3212ac57b04a909ee035827a91b33dbc00488c58fa23dd2145c095013e0a2a3d7c57b0b5e2b541e9837f08211dd63d783e08df7082c18a420784ee081a358c0a91e851a3632986b084cb2a84132448b819e15ec0b3816b09163fbc822466d9e663c6c1138fea8917178430585d301b6122c1e84623834e087a245c16702d6383c7f78623068d0bbe17782fb11890fb601286fa86af28fc6b48a4e81b700640b3816b00ce383c06d8fef008e002413dc35d0055095600980291755058e0b18db318f604646c741a1850a091a067c57b0bc2019446c80cf04f6095430581a1003201040e58e070a2a146426b84fb09f23bec68d83490b620c1c138833684f715ec2f080fb0c1617542eb848b0759095606782550af61784305839b09b61dbc13d81330ff509ee2f0857b0c160ac409482c084ab033c46c81a18af61784305827b0bae35020b1c10503423262082c111022632ca067c8d90af61784067860b0ba604141e8872d00861c7400481630d1a3dd41a18f6f0fa219bc70781651f5611fc7d485a30a31058e46c85e10af6033c30585d3020a1cb438e88d90bc215ec30580090ba60f44021872d0d1a23642f0857b0c1607bc03180090ba60f441c08f750ad60ce41a18f6f1f621f4411182410cde24847078fc504aa3eac0a58331049a0fb47bf410591b217842bd80cf0c162c14082835711b217842bd860b0736141480d8feb00c2175419c815506863d947b78fc51ed63ec4028819f0eea058c1868fab057a0cac7d481970cda19a47ea858b03c2104c57c4b0591b217842bd860b160a0b941a3835786ae406c7f5806100820e6c571834d03a2021c01481a51c1e0fcc7e287ab1fca01441298f3915aa029c0b7833b002e104c5a74b0591b217842bd80cf0c161fec08283431ede2c1412a8ffc960b17540b187758a8a0eb212ac39b0b9617547f2816f09b23ea42b58e0115d610e425641058bc215ec305901b1fd60184806800904aa0f3c79c871d06820cec1f980810706014c20b87af0612029c1d98181005b005c01640cf8af604142b580cf05ca23642f0860b0ba60f440218775001207bc1ab8063160a1414571834d1c0e021c79982810b4a1eac19d801707e63fac79e820d03d2095c70782c71f56013c0a94b058eea00242e585d505ca136c3b78279069a1eac582832d1879041646c85e10af6182c02080cf05ca041438e80090d1b0d5c5718086820b17842bd860b008202040e880251c1e0412067c8d9019e09ea345c0c719d119be14282410692141e13482208963130430b84b084f715ec2b5833900ca05542f0860b0ba600643fd8f7507a21dd400483431ede0e6c7d8850702ca3f940b782c701aa1a2c28281970cd619bc7ab868d028e18943e8822300f2090413d8677124202423e8cf330fa11a2e2e585d5208e1dbc13c8f190951141e3ba80091e82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e452e82fd0b6e34560df8938996b0dbc1ba8a2709a60eba64dc5ef0bd224f464d830716e9326e2f485e70bde24f42f58a63052a156c16f4ab58b0a091a097c35d15a9046e55a811b1bde047c65a411b825e046c64d4bfd8b9e177416e4acb8bc22b2a5c2cbbb0a3e2ff2330c2850689197e6918d250c263412093cb9b0782345202ac0551bb5048e093812288ef03bc55784768c7f160c1e844dd84161bf225ac4b51709100e25f860487bb072407e82b885f30324041407f80fe0e1420741478b0a0be2039c4071839000620c80b907ee13740a386610cbe024c31f83dd000201ca1efc4030eee00545c3435386a60f7a6edc1a50ff9376624d8dd78ab222926d4c56b121d06be0d781e8873f105c1d9839e9aff0d6c41045678ac6159c2ef4c0185363004608421184ae08421cec3b3073934a60da82209a4f15840f44c4d9a52313408c8d268cab0d941d641e183c2195408744ed8c2e13b2127c173049e162a69fc5a301991ff61af87fc8e571cac8094d1f8afa2a225cdcb9b1a1a0eec75e4b9b87660edc68e4aa585663c3c4cbc045020125264a48a95023e2c7a4a4c12f02362a3a489c465154919b659188fd01de2e2a18ec66d132e0c744a4431f8cda0c8418f8912826b127c24c85de8247048c6598e3b023e37b2091c123024204d46f441319b52347a096c121025a04c46bf4acf97462e6c1fd8ace977b2ef430b8d3b8c3a22ba112cd3b0452089469f4d3b9a76089c6f94dd3985a1cf269cc601094d21de43b8dd09a6f34dc6ed83f91a7134de1fd83f51a6d36862f18d9d8a2a136a6cac5690ad923ee47d8c429b2701241c94107808e041a6c5c5e5050a0c442f2828505ea362c6c8cb2b02322dba6c5c2851afb179418882f5154d20f6021863c900f20f407688069ae303b4075880a9abf07a41714d5982823c0a35fc0fb0d7d11ce22e84b508e5355e2c08d5697ab117c5ea4d5787061eba3b9c61d0ee51a1e03280690d0d354e007802103ad08fe0328069047e090a3aac7551b25336e6ab8e1502b6368211fc065001e01a4010858303ae08fa12fcde104be08b2563c15b1ab11016563840498ab315462bccdb18a6089462b4cdb844e08a465d4ccb999615bc66d4d4f88ca134c25446c588fe0e42297c6c50a5d315662a8cb904563372025c38300961cb259ac58307122cd26a4c245018e021269ac525038a1cb2696c6171491325e1dd8b9c992b178c26b48fb877630ba434c8fb037a21a2333c0490cce0e42455c1bf037622aa2ddc5bb0541323e30b8842991b0f0c1e28c1a991301f412346b99e9a1ae236dc4090db518f62f085e30c79321e42080ed1011320630d8a5296b303b448245b98bfe0b8a2bbc6f307ae15dc2dc8b588de70f5c3794aa5954a12b263fc29118fb082c18c4c7580f2091a632c1bf05ce0a3c49c42d78ad2318c16b85de98c709b42224b4b86360c52326c0130c992b0601f808a957309b4168844495670f047514a8d87060eba393c727005525d6515831092bf01344af49618c0e090446c495f809e014c6494957834a1b5248fc0410eed230e705835d0011218e3ad84d30f2f011c1d746fd86460a4c18a46f988a2102a338c15d02ae3522336c9cd12ae0c8c48f466b84da079a327c20b12be0f5c4b0452f82e6030c32744f584d60882245c31312e910f621583a0885b10b40ad81571abd10b66a7815d1c3d10162028d34872b0e5469644059b5e05646ce43959b2a05646d1418b837606f448041338266230c0dd886e826706fc0de8862824f049c099811d023633fa099c127191a04cc64c4127826204bc08c8dfc806700cc0368127072a062c0048f6f1eaa19b216ac3ed01fd07b60f681e905aa06ba0c5c18b0d850e5623f80308317062c01942a380460e3a0c5c47f025716a428c4127806611fc069c3e90a3101c60d486d48067062c09481630316044415185e30066143c58780b50a0a325c1638c93082e01c464a83f71aa60e52038c405169500ce23c818b024e02d409580330a0a0ce408882a30eb601742f185151222326c6498ab902ea014c21181970cd619a47ab8fa50b1601c40698c8104460b1c344848b049e089c6478c890dfa0b4c54640d39936034c1f48796854704940c5c12b03160a8c21685150a322c3c297442d816a04ac0c585190a2a2c3c19c850518f231d420b8c6302e2065c21683f307ee2d2c63b442d887a19c2151c06d02d64084418418b80da05ac2f182a305822acc0c542a38eb6244405a806d02d604ac19c8505158205bc0cb86690df20a8c63a842d1bb20fa46e9841f09e910b628781311bad0a8e19c80b502561414560816f032e19a437c806d02d60a8c216850f18c910b62828c7d07d2108c27a8c7685470a8c19c80b502561414560816f032e19a437c806d02d610b41f4811902de36446c5842309e910b63ad842d030e140a632cc7b181b047463142a385820a8a27ac4dd109a185c27a4ab383063d22546c1b5043104ae0aa85e3025605640a686588547178c0c5c6890691053600e8fe48257178c28c847f05462a34095857f0afa223c03789d68257178c28c847f151a1454587815d02b2055463281850256160c2c2814c8257146428a8b0f08fe178c26982a3151a057405a805d0672062c095852f18ea31e46318053082e15042be859f0b562acc63f8c6f00de) (ReplayFast.packedGroup 6 0x24fa68cc0071a312ffe0038bfe94c7001c5314ebd800e3bf23fec0070ff938be0038e2e9b8f001c6e34723800e1c8a13ec00704f909ee003827a9a83001c6a044c3800e130a14cc0070531112e003844a91b7001c46d4c2d800e30b26d2c0071b49346e0038d1a8507001c141480f800e203a390c0070e4119de00386768197001c0654ebb800e3bea3c0c0071d9902be00380ae8057001c01542f7800e3b120d1c78105ee068a566c58512b11ae635c8acc9d732bb404480c70b611d063a08d609c571a9471581649d6f03b41748aae9d631ae44b14eab8b0a020412246b98d721c2a18bc31b062d39de4ef8d2f13e512e625c8e769d4f16042084ea586fa0eba6e6c00701ee3732751cd0918b53a261db8e889d3716044ac4db19b620ae2747c0fb1b621c7a6dfc0fb1d1e1c7a6dbc1f1153931be2be8958951704640888a8a973f132c0758b9e8f3f36fc63781f51b6d1e7608082b88f170ac40b14019876e391a003c00705ca1e2c00c89490d460d32003c0070f3e1e7225bc4b71ddd3a3e2ee83d49d0b03ec1d64db18bba0eb255ac0811569358e07d87f5875a177415a478b8fea1e2a65dc1f719751e462bf89588f171e2c30b87909ab307fc66c4d4788c63562536c0490d9122ae04d808688e703ac23940b387ee02ca434c61714d91d56455886882bb05743aa415782ae056c0ac8db082af31340ab8d6299b715bc74d415d99b605740ab8d469357000c70546b98a9e08b2223c00300110e7e30b88ae80eb01d4223437b876626aa1a8c3fb006e0ecc1a8839f0d720dea741c861109a13c44244e11813a0cca6b7c3f306a5190e4d989d309e226ea2f4c5ed0bd101d6321807480bb018402e80631add350e76283ac93570d446a1472793561c9a6a1c053084a3e3a48ec61710750c0e6a18943060624726a1c2f105da271a65ac607201e090a3ddc7bb196a350c1fd8e109d032b6408383d09cf7115c2d84e7988fe040a628c3e71e660b6a365c1830d952f4e788860496432c8476b4b45837a31424f7c41b168912e624484cf097227ba5cfc377173e2f4a73bc4cf13ca13345214e5d830a10cc78a802715a9396620687e1081538ee64d8568951b2a342ec872c826f063c17d81368caf06147a4413781d2405432b84cd026d0a8e00782a28feb186c30f87f49c7313ec69c4a5794ae0cca71ac271066538c642184c7106535c66b8884301d223c2590cdff1641387e5fe826d15e9321e04f8c2d190d3856466881901de25da6e9ceed020d321e3008f591ba5155623283ae89ff155427f4aaf955e3c22477cc8701d603a44774d298522345206bc0b701ad24de2e885c90bae177469445e98bde17a449b45fb9a6617ec4a74e0589de29a22a8c5f10aa10e7620b839c969f3d545a746f98afa1be26a5c2851cb106862bf81a09a1701746a5486388ca218a36dc0c90db50a0e01182828cdf15fc3374ca3853a0b7a526c57f1ad1045e14f8ca2820b045c08245f78bd217da511c6011499276e4ed8a2298230a6c6084b438afa2d0a32ac35b0ca9244619f89110819341e0228f0c9737010c1ae8407071d2bd62e78af48303060430990a2824f049c5cd83bd07720ed46854127824e341c1e183bf1a25341e75c83c51a0d049e0938eba95cb2b947584dfd81f203cc49f4df98afe1b0a6f9c1a709e91ede2bf82850f6e06826f7c249046106de0f181b69bdb0a4c4dc47838f060d1a6f4c5850d85378e22f8f0909c231ce0738c729bbb14843964909837a314a464c8c9121118de30286371371049e0938ec09bb717f425445518a3e16242a84d3f839628aa4edc4d1097e132c4ed4d3d88fe329a362c0611eb508ae02386c4844b08ac1128d3c9a4b0fb456c4c058a423012153c291054d347e2328735075e011c1c7835b095125e614990528b77070438186910b7614c23dbc1d303ae15fc816462d8876061c0b38d1f0c5a25e40338efb1a7d18b60b587b70c59347e13880ce92f325e433b481d81d203b440e4d1785221e82097c433025d015e02b8de286a710841a94d099a160fdc6844cb58f763812653c04716ce0e42115c06d044a37c41158df899371adc1bc4c71802600940804bff81ee03c449f48ed808e19ea409c2b11025201e40380eb01d223b240dc41f10352e860b3803f02c92d8606f8b6094c70a546388d1694b31c8c0e5863e948300fc5d04927807e02123e2c1bf17fd1f0e30e8a108cf313bc53b45e78bce19e465481f51c7119e60ff81f1194d179e71a8ca503f238c2299c57f1a3d12ae012801103a9081630e82050c090f3614c82b8870b0e141d643c99cba38f2102cc9b0bd216dc2d98a591bb6297410288f9037e0bf449342058bd217bc49e82051c7a2dd2102c5e70bd217b452085ef127a17ac5318ddb14ba179414a8de9037216cc10283cd0ad20e5c4f684d100b60f241ba8d2519690f261e48532879b0f3402d89ec879b29740dc8a6712c61c2425581ab0bb227b452e84d1196a0f345ba843f1c7e2fd478243c98e1212ac1e442058bd217ac53185570bd229740dc830503ba08142f7893d0bd6298c0f182950bca1f142f68a410f86377401581c91cde2dd2102c00514ce081433c89629bd306e429383a5135615a400281dd14ce258c18286790409376e2f485eb0ad6298a692c465144d326e2f48c9b0bd6298c533856b0bd2)) (q (ReplayFast.packedGroup 6 0x1c0c34888d50afe300c46844738bde22f430287310d2212d440f86e1137e11cc40ec81d0ed511ce401847311a526fe2f788bd0c0a1cc43818a9106de14745b48691051e312225ac5ef117a181439887030d2223544df84b4964b1fec6fc49bf861e22f459385ef0c0a1cc4381869111aa15fc4b188d1180606fc7518a9311a5235646a888517c2235a46ac96310cb06fc0de8864896b17bc45e86050e621c4c3708703061e2c9c2bf851d12c62a440dc836f1b0a2b1c0df84b491a32c944df81bf05d512d646a88d1096a234a768c0e90551300e36184d318053aae30b89a88aab17f423284d30aa9208e46b82e91045207e46a82e9103d2ece3968d571da2012a52cca5514b218fc2ed83dc870b17741c24b218a422c824f3c5cd13cd17ee2f685fa8edb21a45d942e985d21db2710c45119dd34462338d10970b181c6b447c585fa1f12552c5891709298e2f28a6293df0a54552425184a227ba127c0c1049d00060bd800094b31fcc52c4d419a823c326c2ceab1b0a3882764c6171d913c9e2fe85db1e4e0a62738c5dd055a39c21c9c04707250e362ef835f08fa0e324b5c37506e625aa794c5e508ca1d6c43180f51a31384604f8e109e4f0e942b44f1b80123c66774812f095939c66888385852e1ccc1c282989c2f071c75f4c7d852631f23d8c1870f611ef611c87bc884f109c4d84ac78ff61b0a338c25b033e15bc362431f8afe39c46a5431d863e0c721cac3950ce22b1c70b4ead8bb23ab4391479d899628c2365c029004e00540ea879c82131b2c0c18109056930ee61d888a9e270d1c0c384ac9e2317742544f0d85660aec07b8298935b373414c82b492a3026404b809b066e3af2213c95111010606213818092a3254426e89ac9e1712ac15c499785660ad425589969d7f0a5c75f49258c3e185c4924f0580de359a42dc61710b53c0673882409dff0e241c0802a9dfb0e0414b87329df713ec18c49c5969e0d222aac555074a12a24aac885138a13744aa4ef38272313a777c10318993bae28c864102d53b9e30b861d12813b961c084c29d9b24847664edf81ba040276ec041008a05aa76cc46d0f1d2f761c08bdc9da70d1c28980cb0a313b4629185250e653b360f4826104812f76290838917b93b2630f8c0716913ad623284d31c713abe61a80089d5b03cc1d64c3d830e30f23c7c6010f1d38d60c18e349ce32ea41214b218a462c8222ac455089a02ba593c61f164d14ae29589f09c5700a400a81d49bdb00440434d758c3a29c26b0c4650959347e14a83071c7a39bc16d4a1590ae22cc0378a148eab18743aa4c358f562d3a5eec5e305ee371a5d2c01303920ae45d0c03f14990a0e00a82828e6703f43994b3b848235d412146b19b161ac24f3c5d90ac612b22aac8630aa91e5e3cb83d493cb218c2698555871e15524dcc4d113cd260e2158c9a92f30c1c729492b986a4052399c0f500551aae30b88568ccb0cb4057466388d634622cbc10d13fa24a4331866517ba20c44b389fd13e6165c4f58293064605047fb86ab090e057c4f284f108c63c0a0afc75b09a61554073815e8b2f20c44ef89eb052617d40a0845f1fee1a9c2cb851d13f1199608689fd17ba198c086896713fa27cc31b866506191bf622f8983202919961728929064619944ef80fb10f205944f281391bda1a743528ff68ccb27e428e82930bea1994353859708be27aa332c9f91fee1bf409c82090416059444782b11a95198e6a6810d860a185c086464f86364112271c4d30aa90c662698512821b24ac751810d17423e742f18969052620cc39984af12f20c6c25f89e70eb626e42aa80e70a2627b427384f91186057c33286630d261bb47dd8b3b09c60c6447187910cfa224432789fa92f312bc4198969097e2e944f34733906625a42f78d1f12f21d6c4dc855501ce057c33287330c0925e64fa89e713da25e44b44d1f92d227d426989e713da25e62f784631ac225e428e89fa974b1d6c4dc855501ce39c4355848702bf057c019816097432784265883313c217bc6b086e117aa27b24dcc14113d90436182810c8c6f0d341a38ae30f62061c0c185151662059c5d08776821b0434166c6171f3904367518ead1256185c4b489f513f60b3418d810d095e12fc28c89e708a2115c3ad8d1f01e6172c7a085330d850b361a4904504ea22440de8eb0821b0a4c4fd863711c604344f3875b09a61554073836f174a3ff46fc8890821b0a4c08689b9059a1a740738e2a8c6f17bc43c863713cd3ab649586170bde25a44fa89e10526132c4fd851d0c0a1cc4829845f13d93a8e30b861f134937ae30b89689257185c4954d778c2e27d23c1c97b0f06144a272c20b09c935d602081d6836b06d410f46f58d6e18ba272c3d708c6050437a84e49ae712fc2f68c4781d237aa61ac14118691126380844918951eee10587068f2b03941c2802a87ef0eb46d8846908ce07240e1802a87eb0a44623411f8f761e5408f8d771aea0fdc1fa8d729aeb3ab41fd8d7498bf06a40eb47959d461e541fa83fb18bd35de6bb8eb507f23aba762c7770a31275625f89d49d87070468b4e3b8bb2177471d4ec18306059275fcc710571350e0638088800f001c6a14727800e1c9a683c0071a0d321e0038c869bfb001c6fe4783800e1e0a1e6c007079929660038a5896c3001c5b0493f800e) (ReplayFast.packedGroup 6 0xe525c3c6590b5e2e1c46c4ad18af614941e8435184521dbc0a78029060e17944ac86590b56049c1bc88d5069108a60a782c50b5a2f6411484af075d08a6337814f0b5a0b145ec8c31029e16b416287470ada2f6452a83070bca36c407e82ad127e2c14045835115a21b0c7ba8309057e087c7f5822911360dcc4584ad18ada181c2d585a91982177c2af839598060e545684b058cfa1be4228833f14d90d4604583510d863dd415f82c7043e3fac114896e86a3022c172856d0bd218143988703127e152c30385ab0b3e16a466085df0abe300c1a88ad1160a07d429b4ad198b607c456847478af60f442ed852317590d466018351072b1d1c58281f907763a821a8cc0317da31740f88cf119d60d44676415d82ba07d41ca4bd98bba119c5d6c73305712c161db874692df185c5ec47f595ca01ac1ae82988f6b1ed44b744cd842a324a25ac59f1b29053e1a684b515c632143d385ad099a053c02487f518920124687845317591fd623f86c9056a07de2eb8b0c829f13342d685e5029e06a61d785d51ab5053e2668ae30b5a1fd415780f5190a332c3d385e50352165c2bd8b0d158e053c18289288353332c214847b18a6330c1a28b4f161a06a42b6855d03ee24923d9cc91160a1eca661cccb0852330c7158b0d06120cec01c83b30681330e71083db19961eac652c5ab0d852eb62be8bac990b0a546528b0d0ad6172c64282de994b2b8c64fce6f192733242b6442988520d32642cf1d121e0d12629c90b06991ece3d98c92899b136425c876f19360d3225cc4cd097131260e38381053107de60181f718922b466768cf1076633aa364c04908fe1b224aac1f300b62b4214cc29912a9133626784cc8ea7026404b82890ea525be759896f19fd00066618c85193e32946298cc501aa05640004c9b8bca1a8a58cc3eb0cd60d223a8cb190ea2331c0fc8e5e963339fc6ac8e548b5b135c4ed876f161a335466e84d713b633642d68e3d0ada165c58c8cf30692135c4ed876f0b5a38f42f281270aba23546728c9a9633337426b89db19b22c64679c16319cf0ab402386cb07212c6666e834309ae276c2d68ebf1c7a0fac2d2859719b2087c66a833902c615b426b81270aba276c62a854b0ede17941568c9b086e01dc58c81f5078239aa66ac4d719a93396156816299bf011c1c84cdd8b5a0d3425ac2b30b5612d266dc8d506f1336626b89db19af1dbc3c84cd593b61dbc669c5e50cb12ace5598ea88b5b16b44ed84d702c516b615884d7024510a622885ad0c1610a43d54bdf859a2f7a62acc5519b106a602281a90bbe341c29181d498ab3a2c1e08e90903b00744ac41fb84a6096c673405980b207dc0fc881c80b301647498cdb1d3901660fd805884b3094c12d82591d2d300e6018c5499a333cc1c84ccb9ec63c8c1a2465f804e0054080407799ca336464c8d050cbe01da664c295179533062ae86b71dc2326a63ace2f06ba071c1c84c61840608040fd8e4e98bb33046648c53196e331465f854d06a1316e6608cc5076632fa62accd719a20ecc669405980b233d42b78cdc989307ec601cc0307820eec7434c039d123a325f6cc5b18c20ecc62e47d79ce61f5c73e4ba199d60ecc6764b0799963352582c3c1076e383257fcb4f06892b96023804905752b7e25e88a0952710dc37342c5860e0b12536c33b06120ecc1944a43913626fe02d8c548a8315041c083890a8a256446d847f0edd2496572892515fe33f21c2c47f06fa0e12266c4cd097a290a46dc307058a236a3dac7b519fa0ee467c47b5877a1ed24aac733056924de53b818f10c1249656f83b319ed23560568fb491a7158c16f48d18e4630b424748cf9aae0e0c75648838df23b6c59848818096355c1c18581160a2d8c02080071a6a020c04d80c915aa3bc243fc7ef127e371a229c08308a61462411c06900ca0912343c6870e4231d4057481f960a36c41c488da903b33ec681856f19bd0f360e183cc9007290412347f389762fb21c2c38505691d0e2658b2888df11bc54842f3969a187c17943038606207a179cfad05e62492239c2a10b6e1812181cd630d7e0e046a042f38c3e0c0c2b5830f0606208c40184730e860c3c1798e1703d6087c30b8c3b139a077c73a4743861e0bcc43f830288e71fcc0e58d3f0e860acc77e84729007208c18182f3061e187c2f786050e621a4440e880310fe040c46980eb160e2c3243fc57b158d20762bd8ac71039208e00d830288e728ac75f8ba10cfd0c0e30f8302884f2c0413d8146860717bc21383030c0a1cc4352847312aa272240fcdbd01f629b46b1447388e6109c181830f0afe1fec4ac44278c3e109c2f782f30c0a1cc4381871312c62a441b7861d103e21fc41186f9079e1c1c30b8c3a90ff17bc17986050e621c0c4b1830f0c3a207c548836f09c6043443f84510df20cfc57283b3076e33f243fc10d1b1a06f443f481f837a220a213c473084e17bc18782f30c0a1cc43818963037228ac15985d7052e293401f881f159a021240fc57f01320a1c49b8240884f187c23985ef061e0bcc302881f0e621c0c3528426904706f4440874110fd109e4b181b91b7a109c5498596903f17bc2bf86050e621c0c4b181b91b9212d62eb895888e7187c2f788bd0c0a1cc43488703061e12d44118473103e20744698a93119d207e2f786050e62))) (q (q (ReplayFast.packedGroup 6 0x145424d814e84b304ac1ca834904b2070c28c83d588ae141c18f425982560e54158816304b214621e3c6770b6109660958bc1072a0d2400682b10eb60c1c79185a9103a165c26884c904b22bc44204395872a0f1c26d84b10ede2c321e3c12b072a073c2a281c705620b14003439f87ae2a921cac12b05620e54107c4db041d0e56006856d0bfa04ac15582c5060e17941ca82671a1e193405f87fc872b0034232812b05620eb20fbc40515e20edc2168c4d03ee05646cd4385947e198c015435195b637441db8dd4866f108c20c8d12829f1ecc19b8113029e07da19bcad302220a32167c3c107763a7a146cad718f109b669b88771b9d096612c8113024a37940fc8de684b309646d381f91b4509666c1811903f236020fbcdad076e36ba0a7c1250232361c1db8d8882570034095814f1d3616045d985d50b96174c75f83d11e3200240f6c50712c1053e095814f03ee07b2114cc6903e231aa0fbc00d045207dc15c42298af6134c68083d10ba62c320f6c12b029e00342b5857b16420f440f68d01057217447888d7f1d9e16c20f6c57b0ad60c6436183811bfe172c6a7412b829e0c1c2f281ed1d7e04ac33e84510bae402c2b68597057215647048a6d0322339a095c1ed1d7e053c09582290572175c2e885db0bca1964183800d1632256425a849b0a2908a62f2814f02560c1c00681ed1d7e165c156838b06922c6446a866f0d960f8446c86590a2a126c1ca412b801a15b42fe812b0baa3dd47b784a903e215847e2412b829e04ac4ac41ed829e00342698d99029e00342aa856c829f053c0f682b90bae31ba10cc027072107b60f684db09621dbc637814e83db053c07e8349060e1f547ba8f251ede2d3c0418191035a07c47e2414f829e0b140f684db103e053c15c8349060e0a5c58c81ed09b612bc2ed85d10bae00342cb825906de25642f3856d096a08a43c88397008608645d5826d0c3a186449b426d8d8e1c0c1368a4314d634ac456426d937e0e7a12cc1ed09b6053c6d8422985720b1446d85d11e4e0e945758d60841f12c40b141ed801a053c15c83490ba2177461e8e50829f0c1c1a481ed041e053c26d420f860e083c75f8b1909621d42112c57b07a1083e1a48307029e07b67928926829f03f452a800d08ca0d2415682c50bca2d3c68c814e835309b40f6414f961a15b2069ce3d066d01de70988151931003603b80d3001a135c07d816b0036010c0d2838f06b6053a0d2c0fb02ca1afc3ea837d070a1ee470781d511b5053e07d81650036099c0a78d0f1e8241120a7c01b01f605ac021838f06c238fc3268b190e3e175c2e884b50d85034e03b800d0036053c07d8dbf01a60f520a7c00d003601dc4ed838b0ede31ba03bc077029e0cfc00684d709b21afc07d8e8f0caa1be41fb816b1dba22ac1bc414f80ee003426b801b0d7e03ec74783ad07ee173c2ea85d91dba256410a84b4816735dc4f94077829e01dc0068d630f0609e43b789590b560d143c88b0d016606a478781a48353053c03b800d1ac61e0c13c876f12b216ac1a280b30f222c3407b84cd034b38ac66d414f80ee00346b1878304f21dbc2f286590f222c340598127193e165a03bc0b30bca003419c83070562006c1d8856d13b6152c3b789590f2219642d5859f1c56165c31181270ac20de462a843711aa01dc0fc8ab2816717940068e8f1c7a276c00d876f12b219642d5859700bb049c2b685610ea100360a782c50b5a003415880b300ba12bc1ea83b101a7175423380490faa0e3a059c1c70a8a073c003405d829e003415582b1058a0c1c2d680b3009201740e182850f220bdc00e80bf06fa1e5205fcc1d00123d547928ba880bb16b40a782c5001a02cc024856d095638ac6878215157a24fc1f9857d0faa052c7e28feb02a2172c0518fe50ede0b1c129805d02ee136428280bf06520cfc373809b1cb102fe19d85cb072e105c2b481530b4a3db47b740b38b5a053c00682b1060e17941d683b10baa25642ea86590166069458c40b38b3e13642ec85d50b9e15b425a8e3b086e145202ec5a30cba15a2006c00d00ba02cc3bd8b0c80bb01742d6814f0a820034059c14f060e165a02ec00d029e0b1418385ad0b2e2b443a3400d8b5a053c18381a9001a01741428d4b0f223dbc0d6820e80bb12e425780b3161a0172059c0d311b20d0c004405d8faa25fc2688adf00b612f45028849148e01bc484400d83520dbc2d6814f060e295416282e50bca08a423f84790a820ae42eb828d0ba2176c14b8e7112b21e4432c81b50b56167c4bf8351072e0cfc3738b0f02a2104c46a86c1059e01742f48605044a003439b805104b202fc240858b137e0f1c31c8b1303f207d40598d6486a32c6425a42cf948626fc45d88a910e6228424a88b6844b17a430287310e5e1c0c34d8225137e25ba112c225059e21bc5488870845306a42d6876f04521f54586864c845306a42d68a55029e0b1477f85ad029e0b145ec876f035229542f2856d0f2e25641ea802b0b560ab41af855f0ea106a62d685e5045212bc0d484b8845316b40a78229002600a446d83070bca0d4426c8b050aba06843c883db124e3c94004455d8bca08a4014835109b22c14568856d170e157453683db0ac21eac46c455d8bca08a401485ad06a213645828b87052e2b442b6852912b238942d5855f0aba) (ReplayFast.packedGroup 6 0x18820d8c5e1083208942e985cd0bb206d42e78e3d0362185c25144cd81122a8475c44a38c3e2e4c5948ea31d9226a461d837101d635b45608dc48833185c0d885cf052a178435782b91a02197c0238101003e037c266878f09461062266c42909ae1dbc33e44a3870e15ec22880c7099a1032214c4d1099627820d8c6170ad606c21c6c4e30c4106c62e782951c7a0c141c682b901fa03d411282950b9a1c8c0d88e1105c50e362b585cf07022ecc71e829508521804232838d095e179c251858e8bcf14ec247458f80121a3446c438d8b9e18045d98e3d052a17845b884d30eb61dbc29d838c88530dbc5a685f70c0a1cc42c784290c3e3b241ff89a88bb7131c3e345d1973e132c2d987408b9f000417945ad9b1e087a101c16502d6010410141b183621c8c04f81e88b3f155c76f458d92e20f5c4c3444b889614622bbc295057115765098a5b07ae29ea224c44912c515561b883991af1154e4d389cf07ae26ea2a1c0410f7915062bf868689df05042bb429987ba0acc0e18298859f33c41678ba0899b3b6c28a44bd823e39da25ac06f12e109861308a7a893b290428c42ad855a0e32249cb61094d10b640185b085f3360c6d38ca90226379a041cb63007e0be4041840b01362d7a063c083018e0fea214c6170c3e2dd45b983d71351108e01183910f5d0f26067873c832b138c594411b82360f240ca885087f72a8473d43e188ca3a9439987348793046c412401989260f0400c439593f2275c1eb89ea858711fc13e42bb8876140a157ce431c960f04659427d8cbe337a130c98f041622c2101c20302d5096622f8a368407021c04b8f1483f7370c4ce418f9396186c54241539a92090208fc11f02a628ba0bac61b14fd056640c897300de21f20a9c37106ea284a08fc37306ea280208dc18f031a2702045ca0f0c2e1f0a02ec61914dd003627786791c0a13a45294001801a0174000808b1c7a0f2408d897b069a0d1c196832b0fe2031c3de80af08960f82045c00100ba003408d8783069a0d1c04585d71e8e0acc27d8f630a2a10b43d5411b80020174006808b0bae0ad407d84db0585042678681c3039226b2069c5f503be2a9205aca2906e2283202bc37306ea27fa000c05d15c6015c02e800102b2003202bc05d0002175c15985cb0baa0034629849d1dd20d1c7898f46800301741a68001072a017400685e5068e0cb412c8601052a0f2471f8e3d0bca27bc76f801f05be243c29089e7040613e413e400180ba0d345868285072a0004006805d0f4e0fec4cb82af02290006006805d072a0a143d383fb068e179433e82810a0a0aec15980d3021223542ee85d102da13ec78982611e6610c402b867f085200540ba856b0b2e350c2d280b500b6000408d40b59a16016c08f811b1c5a25546558ccf19fa316405a805103f6054a1fdc4d31da509662698258872b0e5402e808b001a2b8c0acc5d70566314c57f85d70566188c7f58c530736108c2a282bf029a05643038309006e16bc2d2833b08223cf41fd874f107620dc2c682570c65108e211832d0502175c1598c530b96181c2ea8e2b040639bc3d58fd907b6131436484108847175c15985cb05b636a468f439580ba022c2eb82b3069a242c15a800d0e9a172c30385d5093a308c2118ee909b611fc208844d072a2bfa24ec00903de2d3c7b1803884070a544cb405980b21f5c4b68203160d12562d78410890315142b643959e263aea162c2950bca234c76f41a5876e39b20bacebb07563c4a02bcae500ad022e64d834d00bb003418382c5011601740ba8395034910b677485cb0baa143c2564395803611446cc89511662165c24d84fb09f229b475d88c30cee402a0d2c17500ba022c00682c309b603ec2ea83ad0e4a006c0d242c38e0a12c43b7417580ba022c1628307001a0b0c43c82c30baa172c611800906863dbc1cd8f250036165c1c5839502ea145424d8a6c82eb143c19e81750b463ea21cac39b0a2619dc7d4817182e20b1a161c5d50b96308c00488d51e4a11641a185cb0c0e175400d85b10ada2bac2ac84ac80bb31bc02e42598d12146202ecc9b0116006c045805d071603ec16283070f2205ac4a8891a80bb0c1c045805d001a096426d83490bca334c28a8497093a318c0c3849b0c160b1435d8951151215b425a8f41101a2ffc785425988ca3a1202ec34919a615b4006808b0e0a1464258830704b215645fa859700ba0ac42558f4102c9096618381270b2d022e183800d01160d0c12c85d50b9600246118423072a0b0c097840107063672161c5d30c0e0f44158890b1c420b0a1cac0091dd240341cd801d000a165c21688c3025e0d742008b9b086a0cf428a822b06763cf43098af1072910b62d78a6c88473ba42544419a08e136c73882b887ab11fc680426184c211121cfc4fb09f23aea1cac50b10a505760ae8af0855717e40ef839e84b3326c045412b80923342045c12b060e09640e781cb01160d244e28f25010509661628307001a15b4045801d1fca3dbc2ea85fd06920e6c792816f1f52156433b84ac811731bc0958259039e072c04589c50a86256212cc12b056200341ca875b07160d2415582c5060e17942b68259038607242bf83d50b62154c2ac838514da165a12cc30704b2165a1f0c4f90a2909660958bc10bca0e5412c89c50cb20034158875b0716)) (q (ReplayFast.packedGroup 6 0x185c49742ff817e185c47540bf8c3e02fc45e80bf0bf606e43608649017f185c17f80be83b301140ec80fe817f185c26385fb0976074c142857f0d86175405f86290759131e30b85fb0372074c26388c912c6118439b85fb050a1f8c2bf86050d8612bc2ea80bf075d131e3f188f10e82238c26388f08bf717ec33f8b27060a1a82363c37708e91a8635085fb0c3e3aaa350c5fb0d8e1a845b98a910e16153c2fd8b490c2e187c4ae87050f222dd4387c14102991c1630b861f1d9230ec387888a8d8f187c2fd861711be06fc360c61712ba345c350c3731d4516d617e85b48d37187447f45fb860a02d20d1c0ed03450f3600983cc8ba3009c76c41b78a5206da2e6c4890bf500c67748009086e2ba40c38503093600c22dbcd110f29060612e8180863f0a1418f45418be22a92298c61d00ad12fe1db8c1e88e3185c6b842cd82ce3fbc0b542a1898e17d205ac0b50c2e0b3433f8869043f06fc25f829112721bba05ac0b5059a0a7c23840b5816a0a8410f8617059a14c441d8a03143a03bc28e87c48a6306fc14f8531147214746b887c48a630a7c1bb85370e161594363421f8c2e0b3405a867f0542087a25fc61d131912ee25d81bf0d36345a25dc29f1c2a25dc0df83770f950b3600088fd059a11c633f80b50afe0a145719045061a0cac19685410ada166422785b087632fd42c38e26859b185c475880b0cfe240c05a85d111e20a862bf82851a961b0c08bd00f042502d605a8e3d0d42185c23886c1022e0b3444e85bb0e62187450883b10e16159415082a90b6e039c302875b097e281a1d8c96314390b3636086a10c2e045c1d88d3b0c3a0b343858565200a2632166cd2b05990ec630b86a10d82045c05a8e3d08e212ec2e685bb0e6214c4385856505420aa42db80e70c0a12bc77583b08a6314dc298836f0b66138c31c86048b9b045c2e6870b0aca401443e44bb816a38f4350861708e21b0408b87050b761cc425d870b0aca0a8415485b701ce18143ad86388977258c29b853106de16cc27184bb0c091c1608b88010b9a1c2c2b28ed08b9b173429b46c1816a38f447e8617016a38f4475886d0d4211c436084610e6e238c1b984d10c0a31042f6843f11ea1b2e26985188d832d1427bc963119111c627b811708e2280c360870b0aca03b415446c193b214da238c4f7022e11c42dd87310d821c2c2b282a10b6e10a43024471913e0ddc23885368d93132c2fa46c79ae20aa2360c69b0f7d13de478886d11d60ddc3df84718e1213dc265837708e21d02350c67f016a185c71e89030d4222cc0dd8a7d1322378410586950e2e092409c8c4f045d087e518879d043d1a8633f876d0cfe02d471e86170d42285442b88b3120606ec14d80e905521a541248231045e09d462b805b13e90a6e576829b01111a8642b890314621e742fa40b5800219fc05a88690c2e187447f894118ca29d205ac0010d42185c05a8b45061a2e5c652834c8b9b0dcc44840b58c2e19fc481894511661734257830d0f0602d2350c0010cfe185c3508b45061a1a8e1a68b95172e1a8a350c903128a22cc51885cd098e27d234dc37706e62782343c80b00de23aa05ac9031166215c50a80e9037636e45608d6680af015c05a467f8ad6163a309c5eb17a5163e00d858f02ba037c17a44bb8c2e12ea2c7c58f02ba2d3225dca51097627ea2c7c6170b1e057406f85f70c0a1cc4348861f12ba237c5c188268b1f184c0ae858f01be19e43104639897e26e2318c6170c61188e30b89b08c27057406f82f501be05743a18b69165217d45a445e7815a1a820aec01b0bce0a140ae44a389a20b3220cc389070223420aec4190bce037c2c78d4302ba12bc2f0857b0ad6198c311888d0946184a20cc41902bb006c0ae46339bda1fc20aec56b0bce0a1406f815d0c2e0c1431985eb1ae918ce30b861d11fa2c74623898c82bb05742f3857b1a86178430585d3057e0e6c019c03307a105762f3828502ba096e2f0857b0c7105767768a2101be374c2f3828103d20dbc6a181510c2e0c1406f825b02ba17ac51e45e78ad618ca14dc5150a32134c698421f81da179a0dbc29b036d06ce79983e7043e06cc2dc4633803618ca337c48f09b118ce3198583048e19bc0098ad1010a1b6c674466388ca198c39a463381be18cc2bd80a50ee919e63ad846509a6198e609878e8c730f442e9860a8c672364586425b900e28d42f3890682bb057412d462389a212fc414461389a227522fecb351dc917d607785e793262d4c30245d99bde1a522e6c5ef15362f822dac2f1117d163e18280df099f15ec2f0830d0e91128e03782bf0c1510b60dd8760880f1f1c42742ff85fe231a12dc80b1592210a03ac0b900e906c612d8aaa81bf006c06f41538c0212a206fc0df052a173a06fc1b1057200042b5815317662e94179865f0202037c2518001080d054e0d882b9000215ac2c18ba505e6054c49085cd18e21494568847f183a163c2ec84cf091e16d43d5842c8bb30ae423f8cd68b9b1734526458f8d861eac24e8246880f06c415c856b0b0617845d2858f1d7e3b3452685cd080e18fc2e9867c880f1b6c203867d0b6a1eac2d845cd82a6249c04c82208b1f06c42c185e114b211fc50544a3895e1e3c4ed41b1803615ac0d844198c2e10a20dacbd70b6106c620c81b1044a148c2e78e3d1106) (q (ReplayFast.packedGroup 6 0x862129c5e5055907f604c869882af2bc40ab83bb0809012e025858e81ef014412940338066027404f80f700d60024164833281ef07f407b82e50bc20b8435742c9800207f601983050f1d03de01980f706021e2400080f700660bec3b1403385920b9401981fd052a180435782df1e3a1cf20fec1fd059315ac1f041fd83fa0f1c00d83c883fb0b9401983e1084e122c2468bc1000207f4164857b0a8a0f9630b861f08d611c2164c03307ca07f4000865f13b6135c1d4845283fb00cc1f0848b05ca071c14a81fd0b960b22246c2e500660f8424581c7091912ee0008620891b160414a846f03f9114e18084531396322c4d9448b80660b943574471936227344da8827134a301c2aa89a888d710f41d088a50369114e18289a2884f072c35743e58f4e00ca1f0c3c7079303dc1828301138d0f1e000803380660b9457182f484a7067c12986c482af055c711815712a6367a02cc05913a10336616802b0e4e0074066438788e223ba16dc5830a4a07141e8427f9c3e18a2100c601194500ce18282f50066006c1004033806615ac100403385ca09fc019867905b5033614e86a4806700cc477810313b6135c286403384fe08042f082e50af6033414483870536182c23785d30bae0e6c15f874f00650e1e22883831d4e242c60c804a819b15ec726834b06560e1c14d83c708ae03321e3c0af089e0f1c28a438786960cac726857b07f61cba100c0f704010b6e08182e502290a0e47b880910d623a446588c91bbe13ba13fc2fb11f9080617d89008393131c7ba410986fe0e1c61640f78dae14b407b8021001e0b9418286af03aa1fe43b8827e81ef1e5436b82950bca0c1429682e5097617fc10081c91ca61abc78780f117fe03dc08481c308d633841d28a230d3618dc78a8feb1fca0a0c0f282db058b09c42b4428386663694004900d07ca0d742458d2f061103de78780f70d5e0a5410a8bca8393080425d87950dae0a54182852d05ca0a0c78786af03920f8432f873d190e000413e82c50612033c59884bc858b1abc0e48f0f052a000432f8c8713de17fc16283c887c300041f04283840212ec3ca86d7052a14b417289970bfe0a54794846510c6134c3578e2b042a131416d8c3508a62f02100c4bb0bfe1e5436b83050a5a0b941418e530d5e3c3c07b82010372070c0738be5091a1e5c2cf8451084d167e3a087b2891b3c3c34d86ae850712ec3dc82830c920b9436b82950bfe3c3c35781c90b3e2f2a141c6d70f720b94357829509763c3c5e581e50f220c143ca85e505320a0c0a686f90f3a123418483730e09123623f835b0ede0ca4207848d058d1be61be86f91c420f945418fa320151ee636b82950a5a0b943dc89968e831d043ce459f8bca167a3dcc4bb0dae0a5429682e51e1e1abc5e580fd04291ece18089ae8f4f0a5417282b48f3b0c044d347978602273a3cac6210f23000436b478f85f61d9a3c5c99910ba293c53282911a8d1e0e51980ef10b11b5e17a82e515c60c1417d886b037a0bd417288cb11921b5c1a6477b85f623823bac1bf037a219a3b0c07d01991d3e16f8f1d05b9080614a86af1e1e03dc10a82de83fb0b7470182de83e707cc6308cbb196d07ce0fe81f3040233323a6c0e90ffd08c634a868f04923eec1188ef320250d4647e80ed16450a361a8828c8e93304c688467989a61e0c33c474786ea23923a0cb5b0d8d103e64089b2867f0cfc488840e8e77399c73483bb18b51cbe2be8455015e2d0c72c405d80ba2a12382c83113d61bae0a0896685b3156c16c46d784ea3ac2364c4f115f11b0622b857d00f61b5a11dc585047617ea352c46d01c91a86034806504851a6e1a6834704723fbc0b346499ee60b1a1f0c57f0d5e070c78788791d6a134c27186c307c212743fa800917c63d52213c0f1084d18de283900f05b50f261e4873e8847003c2114633815202ac2ce462986662ff22f4c21f05e5171634886a5076116d65b8821f8002087a265c78b0245087e182821e898f1f447b744bf87de341a1fac57d0b89087e1fa8617043e23f2237c5cb0dd5116e5b78b2b02322a9a224c4bf185d0fd604783f1861a18da1f7c02916c90ec680a8c732025042e54486331e2902fe0e980b4811f0c141798001011e02fc0858c651dcd042e30b869b017f02fc08585e3011e185c1f785850c1611241fa828f0bde24e40dc85e30b0a182c28e82850762402c6a5869507e2161c104845b06de2dea1fac5e30b0a182c00e891910220fd449e4449803a202c46688f907eb05041868b5687df0fbc047861718ca21d41fa891887df02fc047861710da15f422888cd04162d147588bf10891042e08583ef011e185c632893282170fbc047861702163194408410b8c2e042c2da43ef8c2e23c430b87e30996131c47c410b851e17bc28e8e570bea1a54347846108de0fba047c617017e042c2c285db10be178c4cd860b011e050453345db9192185c51c86c910bd042e08586ee897714b42b6410b821602fc46486171b3212bc26985e90976181439885bb10fa35cc45145b58d9224ca263c8f10c0a1cc43708d711e11042e30b88c9021625342f7876b0aca1cec4ee86048977200440588190bd207045e943b18b0a0a1422883b0817f14b405f42ff86ea176a05fc2f3000202fc2da82ff017e17ec0dc84bb051e185c49c8a1c8977) (ReplayFast.packedGroup 6 0x141a0814d1fd63dbc19e82c7066e005c1258fc8829302ac27e8ae9091205241a08309201a257c19d839b082e14bc1ce428181520fcc2828515019e0d047b7900d12be29b419d839b002e105c127844284d715142c1818f892a090a02ec05d031d0586359860a826f0b9c72b405d932a298409b805d0ada21642c185e1028205343054137803615b202eca8114c201744a38001120a058442c88b5132a050463e81370d4d05861a388b502c22a0445a86a7062a26520b0c05d128e04de3498be080bb0d1c530803300ba265409b8a33155e13244fb4137932a04dc4bc8905052200cc0b08a791a2a2a020b0c01b026d017602e80e71c7e2d64519826b14c204dc0b281390eb6292c231816109c109ae0738e3f026e2654482829100661bc437b86930ae20ec418d8c2107c105862788a84826f26540008905052204dc50b8859006603a480a868f0d2e3eec243826b062e058209bc99515020a0445a8859026e2414019820b037609ac38b42818502411209bc3070bca0a0409b8a81132a00cc33088b504160faa140c32b065a04dc540899500661f942be8455050222d410583e90b620d0c5e783eb97a219f21f4caa11c0210d472c4281863621644ca80331a9606e413584f3120a179418390250cf909ae0a08a60826f2a044ca80330fca08240d38905026e0c6c196832b1e6619cc22a86a70d522fd434984850b0e405462580e70f06220453c41378afa069c482885907d20a0413585b108a229bc4fb813713290fa6822821c834f0c1c71e81a7200e141c1a5416182c201bc1f0d04511690f2657d860a868f000448243158522082c63f831502720c6c1a343c783423b743db434786920d1c0b280e702ce01b41728275050a22d40dd85d905510ee62f083d10c0e177a1d1c0011a990df62fc85f1129d0da60008ea286672894504837113d50c7617e88c084df0b9c17888f28423004c35641eb83d6084465883b9196508461dd83bd1c9507ae7238caf078a39220f3c67700ca18b20c5c4db0962372a0c0cedd03a10436049818b037e21aa049c18b1161014e01380230052001408680531f8a01440c0800903de1eac1978f250a0e3d040318f6f067200047f586d112c2067c1f78f170446024c33b833d1ef63ec420f8f7e8127088c7f58f3d0422151434183090036024c6b7831e83033f142e985cb002a009c01483cf1dd209ec1a08a6d1e7216bc2d18b4f1e7a15a4806854d06920c72029c607201e07ac33583eb03ce3fac2a5900d00123dbc05280a904de01841e78dfb1f6e3cf42d8834108a2014c2808181067904360868597060327ac00d88310dd60532086c10d003605346f5810d00360c040a090208603185c4f642e18ad62a8216ccb5d20290b160a3866084ff1cc40dc874a84bf06ec12f42038c72138c21441f391c640144b441cd839a071401541b78d0e21b20bec9f713fa16244fc4147855a0c32096c033060a36aa07cc86511ae06ec442409d8bae0ae203fc1f30c1901662f485ff005b01fc01685e90a5a016471f8a2b040601fc02c85e91c7e0a5472986bf005a178c296857f07ee0f7430585d3183a00241c78f5d1d820ccc32a82c480b300b42f480330a5a027402c80b500920fbc1c7405980b217a401983111649027602c857f00fe164a02cc02d0bd200cc29681d3016a0c442f186170c3e21945cb86591dee182c7518e630b5632f41dd8e61036610c42b0805880ff027423e85e30bd200cc07d852d005a01fc18887fb01f211fc32c838f06b61ed4751407f81e603e407d85e3028e166c2cc807e813b03ec01685e9006614b409683af0baa027405a8df903a502761d7846701f203ec1888af503c6130c04e827e825b03e42f48033025a03ec296802d08f6051c18887fb0bc630440eb865902fa079469389251d4505f62f180fb06221fec30585ab0c19051e07c80fb006602d46a981d307de075c0d38dfd0afe2fd40f18569134219744f2865a825b178c2f480f901e611ec07d802d0a5a166c2cc807f01f60c4423d8033025a051c32982d8828f008c2cc859b0bc61fec0a38c310a4e0e941e98c38828f02bc30585a10a66061428a412d92f603cc07c8c2d0056078c5e5407f806602d46a981d3097e0fbc3db8e0b00f21992016c3f500fe152c296802d162a113422883f302aa168c2d78f3d1ede04b41e783e91e722b547db834118620c2415f834f084a122401b86bd074504b60048447186a020420488d9075a03ec0e9402d80fe1c9429685e9006604b43ea802d0012051c0ea87fb11b20b443d5402d9dd20f3c01983f30a9606dc807855b1fd60cec3fd83411e7a01841688053084a095c80682c702fa0b84536802c85c30f3c1a08053025e01cc19e82bf017206020dbcee90a5a15a483985990b4a2b544c0837d1c563a3c7ba8a6d0ee904b62f180291822078c0968ad51dd204f62cc8568825b383c0198009028e3ccc0db87fb03a60ac40b2407f8afa178c29685d50bba01fc60782c90bd20bdc0f1812d06d204f2096c57d181e0b2417b85d5028e06cc09681b685930194035840c80ff119c23285dd0baa15f42f184511306113456a807f05921dcc17b42c98bc617a42d18c0082c729840ef893a825b25640e94129865e0022082c163025a0b24082812919050b260968c0d18cd0ab6000830e840712ac10142198022))))) (q (q (q (ReplayFast.packedGroup 6 0x6c430890d04d603bc37e899c80ff016c63b406587fa1ca43e34041801e010403285af0a290196032856b0efa031c2bd85e10b6239ec0ed86b5002a006c042820c80cb003c2d1851480830ca458640078ad6003c2bd83190a2a10f400383290d85001e00785150b5e168c5ed857b000e111c3614007801e144c28a85af0632001c0a3807f008211ec2b5853d028e178400d860307c638642ef4041828e0452003c13f0af60564003800f0a2a2f6c0208234800f003c28a8bdb0af605740038065006a1b0a003c15d037200cc09f800f0a2612bc2b58515063210f4063816d075a001c23481c7038a1ddc00d8151011217dc30287310d221c4c06581f710b60e644238835108a30cc425408980ba05240fb808882db003c28a8bdb018e15ec2f0801b148208320aec13f0af605661e885d30d8504fe00785150ad60c6421e80c70a8a19fc09f805c82af217442683d71071032e30b81f2808b011416a40af944a13244f5408d96e62e341eb8b74811305f41194073857640a42d8400f80e615ec2f0800f1e7a182a007c00f057615ac319400f801e031c588857b09f2032c2b5815d073e0fec00d80010112023433f82ed03720fb4700834b05ca185c2a2853d0b46138c7408519095e35c4626826d036e056450c8bd2811b003c06580c70ad601740ae839f003615ec1fd8089000201cc273865705060234172803304d60d2c1be831b018a18540ee87450a3e1c4c2ba857303d21632046c00f02ba0e7c00d857b0cae031c065856b00ba0fec044800109f201cc11980af011a168c36585190fce23bc0b6810302ae0be402d87ff044e31b2057c0c709ce01cc00780cb02ba0e7c00d80010af60a0c32b8b110ad601741fd808909f613e405785b10a1e077428f818903a207a6105889b0ffe22a40a086f283bb286c532899910ba22dc03781411aa9062628f85750e2a1c6c34985950ae206240e8c8170b1a21ec25a8d7a8313095c80290150ce615440dc80e70636077439a85ad04e5057600780cb0ad601cc0ae82651e7a2c320aec57b018e2c442b588dd018e2c4427c857b0bc2115c2d185af0501032e27c84fb0af61c84065856b07f5032e27c84fb0e42006c063857b0bc20622007c0c7162215ec2f0806900ca003c1068244801f031c588800f00e615ec145856b039a3cf4065400f80360254034831f00ca003c010800103a205743e087a90fda1d9c3ac842d0eb9032e2f086590b6101ce06580a1012a161c0638b110af61784140856b013e008c01084e70af617840f480730c15032e17783010af617843058587018e2c44273857b0012032c0c38a570ad63aec02e801b03f600045fa84f904a2092a180c0c7162219fc586854300690bbe2c382ed8bc215ec2d88e7b089e031c58882818c1615ec2d885e1088e002400d8187186a0624576427185ce252a135c0330c69095e5348861117637040a08c2884a30a441288a1f150e294c534886109ca22ea128c5890c1e1e2a125c8c90b12243211ac035161906260b0880f1e01031e00d8b3108a215ec2f080c70ad6182c23785d50ba6175c00183b9025e0622063c57b0bc2182c00180c68467259c4fc888f11c2147c54f420d806a182a0edc6b51d9e0d9c1e841cd813e02842ce41b1870615b20c8c5e11809031e228857d0a8a15ac6778041018d063e5a288b30376240a0c4c57d081a1a2c72c417b829a0004096416d91de3bba0a6c033060a0bba0a4c849073220c209fcb0d183a0c0419481ef07320d5a09dc94f05da274a07bc755021903666e3844481af28dc075885c818b10ec70040c3893e126437a40a7852207044b1820b1d6224e4380827505ca3eec5a5834481232ad46f9898080e7029c3d540378006076a01ac009186a3c8c7b2801780661fea001c01b07e6088c001900f002e07141198545046e141c27a86cd209a0f3c77483411f160c240a68f6f057e3cf4212803701b2035a00bc003201e006c00e80a30bae174c2e585d507e6160c11183b906fe05347ba8fc500a2005c12382bf0f5600d42009073014e0cec79e817b0361005e8078fc500a201a41f9807300fa102411a800903de0cec7b78415018a09345e18f3d104219dc194833d06aa206c0bd83248007174c59c801b0b06088c00182450fd2064403984091fd607bc7ba801702de16940ce820d1e7a0b1c2b78257009e1b12001c5830a8a063c0b7801b1216160c09f807d044603dc001854508163ba41e7809101863e2c7b7814d1fd6403419d801706823f1418984170d01030e09d8f3c8123242c7b7841d0675000e2a2840b1dd2242c00e80a302da3cf4001809102922fac5f78b6d1efa2f9c5d8854d01860dea0a4cf3d029205be0b8839a82db09c436741498a8a102c7748f8b003a028c1f98a6d04a20cea07bc90b1e7200240a68feb1ede0e6c0f785a302de030479e80030ade108407b8fc4827f160c2a2801b003a028c1f980ab02da04fc0138b631c162b5448581870816168c1848feb1ede0e6c163833d03de3cf44d5809106a603040278f21064904fe2c185450f5e071400d8223039a09ac485813f02920d241968052827f05b405485d30baa3ce41b6800903de3fac7b7839b1a4e061c2d1813f01823cf40a586711f8905262a2890b003a028c20583cf06c60a0400e80a30a8a242c0a4816d03120cbc15e801d0146) (ReplayFast.packedGroup 6 0x3162328d3880e3119401e8bf709a638e43ad844b01fe098c1348980807b002c019803d009e25d43fd404f8c0e0a1408b8240807b15fc005803d04820a1401fc75b0c4100f60188191091e155c23285e31822180428382e2806307142b6400b8afe002c009803f170a1b0a005c6c30062138c15e846509123dd418482c7075e00f4027807100520d3c6b48ff901463f9408780d50ca2002c0cd819d1f8a403c7f5407180661fec232807103963b6c00482d115d203143d582ca83970b1c01987fb0c0211942568913067a3ba40bf80091f520b443d58f6e80e30b1c01987fb0c020af4244854b00e212b4774800905a23fbc7e287ab1fca066c7b7824d03c101c62e9860109363b6c00482d115d615a2018c823038a0644300846508fe12a469c835b086e37fc1c780710062382c120826915d2061c225407188ca178c247887f1bfa01c20e3cb010b5e2ad20d2c73b18b60f040d241c5959600cc3fd856b038a134c0c884890396002416882bd03de071c1638fc50f56018c7f78f6f1fca05bc7d8824d01aa3e147d484131c01072e001860108ca308a0e3c0330ff600241688fc503de00e47b7824d058e018c15e82c101a205bc7d88f851f52107c10d833c838b174c0018583032200cc2328735075e0e0460e8009038e1fec0a982d1074e34e40188ae9030e1a847aa849d1b4a17f410b81c51849071e232833102a503fe03880fe8323175c6fc4109855e0f140a840d98aae036206ece5b0c2e046a038c011003e009401980dd00e20b0c23f83d50212040c15887fa80e30374236829d0022007c01286011c8a124c2e8863d032200c403881c6832303742e88601003e004401284931c8a10dc31e81910396040c58183ed0a8e3d4c57486db0d950646236829d004e1804705873d00e3064403841cb8562071a06ec0270022007c012860101ba337c11580f51c8a124c21b81cb0c0e00c47058ad50a0e2cec46c41cb8bc6180472280f50cc611b414e8ee2838f11b414e803304021fec2b340dd8bc20044013801f004a18040e381031cf239142498663164203720e3c01108da0a74013801f004a18043998eed038e391424985d1086e0c9c56a8003006223620e3c007208d04262f081090a7e1c9a0dbd005131506b641f834c83131d3443541819a66173452940dd84220e9c07f80dd1dd200c40f68e0a82db15143cd408982da16f4044417d9606204a0bcc2fb055105b61bb8c3f0d8d058e003856c82bb185c31c415b8e92020a0acc79f045207fc0fc8db482af072c1594151855e32c41e18e40829300cc18e8934827f18644c5413b82ee3ea209bcf5d110d0406546867e81d700841e640d780662dfa069c01d1c1e060411c87f10306170c0eb80371b65032e3d58212818f012463a40b785422c8a01dc1c10a3a0a4410590050e2e328434a868f007609242428fbb161608b42ba85790ce602dc0ad83f904ba10840bc8f98815f0a440e090050d2a1a3c2428fbb13d2183c37d4089837e14dc3c382a480ff1cb433f40678066087c096406592f2087a020c1ad1e460902007c03304e22322003c00f16e6001c032801b001e000446482fd0bb5003e0078089018e019433f81b9000e15ac03f83050c2e010447588e3119a23e4478814113c501062fa8a350c2625da007c01b018e019433f854500820e5c003856b0af600040e584cd00fe3a8c0078067136e07da007c0c70ad6001c032867f0a7a006c00082f3052a15ec0e584cd038e073c0208397001e178403f80af0e7e1c9c0808151158902be0638065000219fc0e5801b0ad6001c2a2857b099a0f92044c00f095e144a03fc065000e006c647801b018e019433f85450082001c2b5807f0dca120c242891d0112185c419884f07ae0ff45a483ff087e0eec000871d1a1102261b88833105630cc416407f80fe24741b8902080ff185c718840680cb001c2b5800f018e0174044801b00fe217441c8831108221340ab837117761c5438c86e309d6019203fc089000e031c2b5805d00820e5c007813b00fe02bc53289f9146e252c1cc8371149e032c45b80d30f8e12bc25240d38dd215945f080d716e5032e04480c70ad6001c02e813b00fe02bc51b89f906e2299422f894b019611d4374856501a5035e00088c881a72dcc0008ae311920b943b540cb818e15ac003805d011204ec03f80af0036035a057c0af144a0aac49840af815e0ccc1b883d701a624a2057c0af02c624ec2a885410c361c342a98691000204dc47b40af81d6052203fc13b0112006c2b58007018e032c000871d027e02bc51289df07ae23bc081807e815f04ec2b5800700ba022400d80c7019604fc2c4851f015e27ac1ca86eb0dfd02be2b5800700ba022400d813b018e032c09f8371000200cc00d88ef029223dc0578477130d05261eb8255105e2eea09fc001006629944fc8a3711920dc407786fd1331032e019813f13f228dc4e7837101ae132402d80ca827f017430d8553134626ec4d78bbb0e2a1b8c2648bd482770224063813b0002357209dc007018e2804504845f0ad601740448a1b0b12147c2f888e901de04ec49681df051e1b7209dc0c711d2275c0038a01141200cc2648aaf12e102260638a1f13fa001c00d8a3b10c20dc4044800113a6052409d813e829300cc09fcd9700b603ac065c18d0a1102260038a3b14d2)) (q (ReplayFast.packedGroup 6 0x403415f833b201e104c21a80b120ae02e45aa402b8b0a00042838f1f048500a602482b1052a00042f2821503aa38ac17185290ad2169477b8b4f1c1e194c0ab4027803e151401082b1052a00042f281c3004e099c3fe8009006a3d0432981651751009e14a8083002a00042db802705a237a42e98e350ad1009e0048de880430124000802100d6384415181d500122b3200fc2950002009c2ff8bcb05ba384415981e30bfe00cc3fd82950bca01540b6829517ba007a013c2950ada120400382b7208e048a00ac027002a0d6c561829500021794014803900ae38443fe802b008e0ae202bc01506b6000414a8ac3004e01c402b819880e30d6c5618295000201c201cc35b15860a54000803900e31b9c05685e71a4e0b8a01cc35b15860a54000803900af02b42f383a71abd00e61ad80290bca13fc4f8402995860a5400080330ff604dc17185e707560de42448152804f00541ad8ac3052a17940098021004a009c2e985290e4606ac1d4877d07561ad433d864d0e3e026c018857d1cb1009e012802100260d6c561829500021794013802914420e443c086af09ae04d4774813700121eac7b78003118900a6012835b0bca11e423f8ee90bbe0ad4075813700123abc7a0865302ca1f82013c01306b62b0c14a85e502463ff408285df056211f475f801b0721005601c80270bca0d9c00a8295004600a41b1805700121c9c1b2887f0ada001c11284d90972132a02bc03906ce0d9400a8027004600a414a80010bca00cc02b87fb0e4e21fc2f383a080af0d8c01482950bca0b4c16886b7058e1eac283896105620b04088839a8073015c000819b0bce052416882950bca00e4061837880730e5c0008341058e00e47b78151104204ec7f2405782fe015c19d8309077e1dba02bc14902fe066c16882950bca0674055818706f218bc03885171dae11942588077020a0ac43a884b100023844346863f01ba3afc0e381191a3a3434691850b00ad03766e680dc833b2b0c14a85e5033a067c48a84a6833f067408284a102fe14440a4846509620ac40cd82d100022f8c3a8419d82fe000433a85110c41066e561829503360ea42b082e283372b0c14a819d09320b8c0cf83a71c16066a0cfc5e50efa0eac00480ad035d06760bf8001033202841d3856d0ba2006c00380710f02037c08d419983320eaa0cdc2950bca04d42b185b883330a542b085b882ff052421580010d6a1974244815319a505de1c2852103a9055e075864a82a7152c1cb82bd068204dc70580391f8a3dbc163824d02a23f940bb81e11f5206640cf8e091fd5054671a816f1f5105260a481510ac21ad20a8ccc90d69052614a814910420a54000856d0756055c2bd81b4829315845e5408986ee06fc0bd8088825f0dcc3a34101800e1882041c3dd05ed002e4f6812f14d2054410287310d22002c52e815311f206fc0a4400b94d204bc0a882050e621a4400580830372054c17588f88107002c534812f02a20814398869101be23e400d82e9109d002e0a88a69025e24f42b5815311f205fc33f85810036213c2fa8a2700fe012c0d881010a46020c0058191800e13620bfc15311f229a40978151040a1cc434881b90291054e53480010c3e26f20a8ca6900660bc449e4149a00a262209ec67f0966233c03f412f89a229a2094c36306d615a208bca6510ba266457c8a4e821f00cc49d82e711ed0356137814880cb01b452f4061850a02445fa405f80ca187c097806500be018406a80330c2e1da430e87d3000e043c0df87170f09035606a800700ca185c09440d580ca045c06a412f80020352094c61d0fa5043e0878064822f087c087c6170fbd035603286170f250196032878d0c361fda032c7eb00021d9403287db0e221c6c2b88b1b0efd019600387cd0c321fda00fc01f004e0a64255405981aa2e2c03380650c2e043c30e805914e10196087811700ca188208bca970382146c30e82911315043e5b880010c2e16d40198a97038216ec39884c101990356310800101a904260ae8e1d1489035630e861702aa023c53a863b0e1615940198aa91bc2262a066c0330c0a11cc2d987a4818b0cac33240a38afa402201fc00709c6134c01f8bc5025e028a01fc03f071a302c051c031025237e2038c071055e0efc0a84071821232b2031d02d048d00f610f876c806300c401e846517ee018c6f485e300c6064423287ef038a279425d84650bc6018c0e2860118be00f2031c03d038a180401984650ba6018c3fd8071027a03144ab83ac80e300cc01e8465038a1fec038895705a2230c1d64071806600f40318191038a01c43fd80290ba618042b486d50eb6086c6b0407188ca028c062807109a6054a062c5d30c0200cc3fd813d05a23c6a051c5d30c0200cc23284e3075a01c43fd8957027901c63008e0b15d23582031c005007a00cc15e846509120e5c1d283a71dd2382c03184e3075a2ba47f780a31ef60b1c1a087fb067a3f94168841f01aa3abc7e287ab046e1b447b78fb11f09018e232803d17ee181c0e2838f00c60b242d786a080c7119401e8bf7038a0e3c77485d30322178c0318299038600d415880810199018e232803d17ee07141c78e0b1dd20e5c0028033057a12240388ae9018a34f4163834105821fec19e80d100c60b440bf841f1d5e3f143d5823708121b447b78f6d1f09) (ReplayFast.packedGroup 6 0x21600c86090b6201dc2ad8084814712bc288809f8bc612c2042c085013e2a640fc8b88813f07fc6db408580322a8c5c881f5175d020e64b8ba280eb091c03d402f89ae2aea00ccd8b0bc217940e980a30b5e006401785e10bc618242f28d8b03a6021419f838b00ea01ec56740758106009c00c85e10bc6224c44d889711321fcc44a402f8106009c00c85e10bc617942d780ad18561e641e2838b185e0fcc26a8d8b0b4a14140e98c37173a027c20d802f00e902b62d780270bc217941dd8d8b03a601ec5d140838bc2179411181d30105028e03d8a98813f009c00c85e10bc618240428ae707760f045708add067e0e2a042c5e10ada02145d1809f0ac207d45df409f804e00642f18c2b077a135c6214085804e00642f183bb07820f1404284d7185d021600c85e3107a135c60f40838b5e020c11180190bc2178c2f2851904f203dc5d340838032325203fc119168100ae5c08125162d00664a4801900fe020c03b85c10b920b7c1a185b88033020c19c80770b8e156c2b08ddb12be116c1a1808500562c7c0898af70bc2178c2f28027194e16bc00c402b8bc6179405d812502322bbc59b8b47165e040c212825d02e6055401586690c8a065a042c0770b8e376c3e480830bc617945478a951516040c0b4839f09b501fe2f2830d0bc217946c581d300fd020e0418d8b0d62179418582f50bc2074c5ca80f902660cd40c7832117f1020e01985e5062236446be407f972a01ee01d810c80ef17842b6407182620cbc1878bf917f61aea025c5f306463c1a013c0710166012c013821f1d45009e038804b004e02ca025c0770096223a03bc967074623843bd8071016627f405789f880e3001c5ef404b8096165c4b3801f11c20a4401989f91a2a02ca025c0031a99011644080450b02377403f804b0706056a035c1b71551015e11f8d530476208a01bc1bd14fd004e1438c888007160c2f0877100be004c01b8003018a0582001c583050a000c17085b08027160c14280030b62006c2f0809b00ae3c0427a8013010a018a001c01b050a001c2c1806b05b6000c0fe80710136088478040038bc2000c32c4071850a001c2c18459208a03247a9406b8036151436d81a080bf051c57140578006182a02ac24d0051012631189ae8077185c0c740218c2e187c30e802113860084019803b0c3e185c02f403b8042187c30b803b0e86001c4e4803300621d6c271888b01ce0dbc3ec801f11bd00ee30f86170042001c02b89c88043185c01d804900aa2b8c0188771000e00cc183806b016a05f40108457089e03148224021800e00cc05a803107de364c0dc857f17ea41141958f4f004226840f3851480432fd4142857f0062001c6b88f01013638042ac828d004202ca035c451050a1dc48228761004501560248007007600cc30b805509a6007c05f818f03a61b4c228806b0a2a13e427d839f0fe23af4051807b03cd01ae2be8f75020635c41e440558092001c6cc800100a9016600080be80ab00cc05f4049894618740198617009222bc02c876d0c0a17ac516404980761874019861700622c8c02a860500020124554405580620d6201dc61d0066185c084815d006600ec30b86050bda000402a88f48077001c30b803b1491017e01d89b480af007c5b48055837e0332024c0ed132500ee2f684028073017c01d402d80be093a015c05f0b1500a602f8f7e804f007c0138617037e238a013c01f0c2e238c01989fb12720a444b440218bfe007c01980210e62185c47180cd02ba10a4101802d0eb6218c07f40218e061a4427b8963200a259200fc015000235341b48015805200842f2860b003e00540138039056216ac16784bb000e15b42ff85e500420694015829500021454024847b1c4a03f407a855714c616e404f80ce8093135c24b85df0aae07c46014039802a007c01085e50cb2053a015c01f002a049c014ccd30043007c00a8329061200841da876e8043175425d8027003e00540008a6d0a1e0cf41cd853909ae0eb415880fb004211442fd4027803e00cc00a89250ff6334a010c643031a3a0a00fc015052a0004010801f0ada037c29d80070036046c1cd8027041e19bc082402787361794823865903d5007e010801f002a0a5400085ff004e25d401585b903c615ac2bf882300522e145cd8008805317941af8028805700044ba85ff052a0b440008e110bca15ac2bf802b0ad216941238b9b019623b46f48252805717942e9852906c200a639988ec804f17fc010801f002a0a5400085e5004e011c014871f01e200ac5eb828b127e15ac2d2867b0ad20b44461402b804e005400f8021005203c414a871f008e17fc2f2802b0ad623b2015c2950baa072401585b88053000401480390ad609f201cc0470bfe0a542f280f508fa00ac1718e11039221fa015c5ff052a17940f183e70aae09ec4b085de8053011c2ff8295000217945eb828b0ad6169413e80f508fa24fc43f85691ebe230a013c0210aed008e59886770145008601085ff090100862408049003e0ac400a82950002179415e854b0a8a008410c8391071604ac33d80c70046161419482c70582002401a81ef0ca6034411c84090b6219dc313833c8043151400f8049056200544af82950bca008401482230386020c0138e2f17360d7413380e507e6100476d802b0b72079406c82c11c16))) (q (q (ReplayFast.packedGroup 6 0x4c2f480210e621a445798013037e17a401087310e06258c30b899a80af0bfc5944013817e17a401087310e261c0c39b803b0b0a232427b851d152206e41b78d8500ae2dac1428d4b0026389c10485870e0e16c41e7844d014e03140044057807614b402b403b8c2e00ec45c80bf00c6087c01d803300421cc42dd88c88077018c10f80210e621c0c2968963037238f401d40638c6202fc03185e9006616ec5b540638e6200842f4403d807a009a027c04f15c6000c03c80091dd2009c0318f39173629b2031c0990c0e018c36a816a813308e40b3816b0562034a03cc60704460ce416683431eca05bc03c8081046e3dbc0a58f6b1f523ec40f3833d1bf600a420f81ee8127000c0494097962200241a180170f61024e000814d0126025c03c897b04460ce41868285069206b40628413017201561cd81711ede3f140a580c100a9025e1a687fb047a028a049c001078d01d614f814c809705ec4c78a7f0eda05d4054809312860c8c4e3807501320a442e2869d012e28bc0258a471df61b2c27186410fe1025e0548175138e263c53f809312860c8c04c807500160a4422f80ab1e0604e40b28261012d02ae3b681750152024c4a1800b0132263c2738513095e3ada054c099131e29fc42a80a9145e03bc005814108be05ec0648611125502a60058099053e05344c7885501d2405434b84870d1e1bb43b68175138e29fc0a0872b02be184477c8a46813305d44e380011201025e07382d88127271c03a8033138e22c404b80a308de263c53d826101320c1c480809303a6097c5c782751e660d2204cc5d7006631445e840978c0e271c05b8097131d01d605c857f208a0a1418d80750aba37ec0f74097813229ec458820b14fe02a404b80ab043a2a242ae83d30306061474a86111d31026653d88b104161f74085809901360a243a98349043a346c019831b060e024c0e989011c6637c408882d8819303bc3954071803e01c2063c94b13320c8c54340c383820aa204fc53b013d02ce2338527016502fe00f8084803300640bb40bd803206a205dc0190a5502e600c86ba816f006433e40b380320b5a058c019157102be00c8ec6815b006434440a780321962051c0190c15027e00c85de81232434148899c810b0c142e784cf005900f647e80b7163900b6179802709a2185c10f89450bde00f4182802d1322020c6238856810700041f8404d8c2e2642016c001043e2ed2015c381071230b2005c02b0016043c026802d14b6002c0df88f6809b002c47b804d141200b452d802706e6345c4c3407f86e6009a030c01f0559002e005861b000226ea026c08316ea002c4c3806112760c8c149857d009a3b2c532851d00ea22a426e86a70b22009c00088f7038214d45968a2480eb00642be860b01020a147aa900c80c30064296857d009a2dd4305846f00ea22a40408061050a3d542268091196a002470581290ad901d600c8b7514ca15f43058033130e082c05388f7034e0c1c5e8404d96ea00ac03f800314b6013447b81bf00ea00cc4c3884d01d2405434a846112c62992041c02d14b501fe454804d11ee01d4019800b130e30540038a5b015e299203bc375004d01d6015807700ea24ec52d8c6514c901de015802c80eb013401588f6809b00045ba402f82f606f4103402d800e3052015c6170015006600c802d0056009c01783bd07860f140418451185500660158027005e0f0c2f085e3005a0064228838b02422cca00cc0190c1216c46bf8c8c805f2a3c015811d152900b604f802b80562aec01785e3010a2ac4013802d155a0ecc0268ab6805b01dc2f085e30056179401686670032178430485e500ea2a62016c5e10bc60e2c00c8aa30c12179420480430b620e442ad83ef153a07c454c402b8bc2178c016807f010a307c1ad8cdf0055021601780190c12126c051850f1bae16c203fc02d004e0f0403f80848147178c24d84d4810b00bc00c86090b623764621407f805e00b4042807f1701021624d850f09f900b6013802f0bc2178c016838b010a020c1e083b7023e30ac28785308107009c2f085e30716020c042402d804e00bc2f1802d010a028c1e083b7009a30aa051c027010a178c041c02f009a02b2016c02f0bc6028c617802d009b143c26d402d8bc6136c00c8be90bc61784013802d184e0d745cc81ff010500b60178b770a0a30ac00c86090b622fa405e85e10bc6086421183f3009a139c2f284151daa1b640168c090cee061c03986c1020e18aa051c0270776028c2288b7d02322cf2051c5e3004e0eec26d802f0b82171c6218451095213f2042c44907860ef460b402f805e016e02d8026805f17042e3802f1576129c042402f8bc6135c257802f087e17842f185e50f920e5c013819308a20e2c4a48aad154e12f418680210e720f2a042c5e313b500be051802f1b422aea017c02f010a006430485b1167a1f240138d7f07822cca017c0a3003218242d885e31bae00bc01385e309ae23ea056cc1718360eec5564085803218242d885e1010a1f242ac856c810b006430485b10bc2179404281d3015a035405885e1148e17944798a4f1a5225f2058c5e11a5a161c30b85e90042006430487371c4e2942056c0190c1216c42f285e1010a0fbc0588143015a2afc5f981f9178d02b624880ac816310e40a240ad80322fa455881f91771) (ReplayFast.packedGroup 6 0x1d6c26980471d8a03cc4bd80db0831010e00c84650062007c01d804304b60fb45bc40438036006201dc019007611945fb403b8712096a01cc00f1a42338c2c480c8804b040400cc01f0032009407980310072138c2698eb50a32190478a81668073006401880e7177a004c01988fd004f008c00740258062004c00c81d9008e138c47e8bbd0382009403f802d0115009601288fd002600cc0e086191a2e019a00cc01908ca0eb41b780130eb600cc01288fd0c32070404887a0804b004c0198aa91d86262a00cc75b00622ef200bc68f054d00460e087a501850026004803900020e1a004c00901ce059401d81851e29002601d80e702ca00240b580930692005c05b8185000e25ec01c802500220384043809b1e4a140c71f80bb003201ec0134017830a001c78a8fff1cba12ac4b0400982ca06144bd8ebb0866010c0048343002e2352021c5ab014500ee0738165012605ac28a8e0707be004401d80ad1e82002201dc51501ce05ac0498b31123e0f7c46c80a68073039c001803902d6059401d85150c820eb42ea8e1b015a060c1a4403b81ce00e40b5875b02ca001c07183ad1526010c08a80010006019403d81d3061a058c48d838f1eea17fc01d828901660d2201cc163000e000400181d300f6004c032805100fe037401d85370e121c2c275854f000e004c03f800300ca0a6c007803900de2edc117856f1ad50196000857d0006001c03d806383a63dd40514051979a03a4055403b8b32166c073875b007605940288515030a140a028c97b0b4e115c2288349018a014201dc001007603a401c403b801e161c0038013000600540548b0913d100e6000842f0006229c06080070026003c0bd80390075014602890010691017e00981bf009e01ea02cc4ed00b213a40314055800e004a023c04701fd014e0bd8d2880a3024c544404f80062da2025c7790f750116006801280830a441478044804f009c1c580cd007f37dc65f81191c6d008e0e08bc9018500360118621007e003c3d1870909d6002c02580cf011a0ff421f800d0d962ca2006c03f00461e8c38484eb07fa10fc02087010dda188400684de8097003c00580411b321882020c03f0046188425784d3193a2ca201fc621004e0dbc1ba819480532cfc05a4023837206f406a8023037e2da2011c621001600fc594845f004e0dd40078c4501ce027415c80b7052e033c0468065149900362738510800b11040134003850a1dc40068003015e41147aa807d0045000e8228003000a0e2c06880930afe00040138285005216c40208d4b0ada2c0c2ac8ad9070e0a32020c2850afe16c42c38003002608245bd800e805300343b8844f08ae031402f400d800a15fc26d84b10ede028a002c0290062001427e800d0afe0cf40514005809e00a401880330016000414283390afe088c6fc8005003a010419680730ff6189419e82d11dd22f6c19b8054805300a46fc4041801237ec05287491c1500a600782c500a6002c14283390afe088c46a804115aa3dbc7e281ef049a01441ec8fb102de00a2007c00f16e5004e009804a80e3004c03840918026024201bc013006d03760098188811b004c04640d98026060202ec01300b903560098d5081a7004c20740d1802612f2067c01317190036009800c819b004c08f40cb8026377a064c0131b81031e00987a88183004c3ab40bf80261f3a05cc01311e502d6009895a8157004c41c40a98026232a04cc0131245023e0098888810b004c45d40798026274a035c013143d019e009899c80c7004c5294059802629da02bc01314750136009887a808b004c48b403d8026243201dc013102d008600988a0802b004c435400f8026003c00088c91332002c049885d029a03a40a0864f0e55003e00580130002232445b8015009607044cc800f200a1a5c243868f0dda0084377885d150e05042798611022e13840af8258801f004c000800e80431bbc009803b0002232445b8015009607044cc87ed00ea40142798695046204e42308275007a008450d403d86923bd4011403b8026000446488b7002a012c0e08999018e00cc802869508c2074c0108a1b005b3dd405b40219a56009a00ac013002a001c5394015802618645434013860a0214009803d005a02fc09e81b9002a00843988691007500b605f8015010a0084398869100260c14016867f037200ea016c02d007a0114009402d805a000c009403d817e004c00a8305003600f201dc61d00d500b63108015800e004e00980150d5600ec30b802d00421cc434880bf060a004c0c78ed1120500ee30b8013002a215c0268a310026009c05f803b120501360098617002a02fc481801310ae0c140168031149235cc4c8403b860a0a8200ac013009a0c1401d809300b200ec00a8093001600b401087310d3e1b846cc8b31095e139c6f1861700421cc43488305002622cc5188de112f2240a01dc013164d00563b6801380ce17a405f8015037e00843988703002623246c68026802b004c01087310e0601fc29b40138c3e0054009803b00ae3aac027c04f1bf1015e009861f1d56000402b861712e5015e005808f00421cc434f8015007600c4009805711d6239c364880480af004c04785fb04fe008200ac5e9002a008439886e1004e015c0054015804e008439886910026005405a81b916a204bc802896a8027)) (q (ReplayFast.packedGroup 5 0x640088001000e004c00e84630012003c03d8005007a02a421784f10282351477c4005800e004c28e800d000a006c01980d90082191c0bc401b800e008c0094011800e004c00080090036053400781d300f6147404181b30022032c02d8cb8803b00640068005000600840068005000202e40038013001201d40134019803600042b5800f002623f402980188037002c00d800d000a15b400384fd00b212e402d8d228037003400281910ad900360168b23006e03b4018802d11fa00b401a8b23001a022c044801c801b00b40068003006a00c45de81bb0afa006c03140358062040c01a4037806200b447e4035806200b4336802d09b6016c2588c7a805b001c018800d0006074c03d802d006e00340038031000600d40e9807b001200e457e8165014616a42d585150692056407180b10abe02f201cc00700622d9c1c980070062003400181d300f6034401f4037800e00c4006800303a601ec00480370afa040c57e80a2806f001c018800d0006074c03d800901a20e2c0818dba806b00c40068003006a074c0038031001a000c01b80351a4a0e1c0a6818a806f003400180350062006c0e94035806200d447e8035001a000c01b81bb177900de0bd8b97016e05ec01a8031006e0d446dc403782f6003400180e7177a2c8c04580890026006c5608f05171500d6018800d02f6001c02f86a280630004006401d8036004a006c031006a007402480790f5a02d400680d30c4211742f98007002600dc36f8e290a3a003a01bc00d096e034a01ac031009218840038077002500c63108b29006200745b4801d000e01ec00681a301a500c6594801d009e2cfc14880d7001a2614069401d803a00960968070803b007406a861b0c4209dc0038013006e2cfc758800e803b00740478025037a02d4007803100da18842be8451082210341b783cf00961e8a018c08f037a012405a820b045e1a142c880770f450096012806b00f2021402b806704ee040400980370d72003a015c0b5011e1374007402581aa0034069861b019e18845948007001e004c4cf81bd0ebd0036006801d80aa1882002c01d00260034001801d000a00ac0e9400580560074002814d004a000c01884d3028e01ec6fa8cbd02423992018c0250056053400e800300f6004c0028031001d00ae00e802b002500c647e8041127100ae000800c804b011400ec0050af605ec0a38ac6803304fc0334005804a0064018804307060e0401d801b12fe0014015800b003a3f941ed85bf006a025c46c400580d20254050856b017e031c0e6845900ba001402d80388057006430084650056027a01dc01900860e0c01d801f0062) (q (ReplayFast.packedGroup 3 0x2c0018001053e05ec009801100160a7c003800502f6000c0408e2106de0022002c0010052002c0098005038205ec1488939001d002e005800d009e0052006c00b000a0004012400b801a001c005822300c20c0a005c00116d1001e0bd80010052001c000800d1726002c3878df88023033c03f80098026017c68b4007800203540008013037a003c4b1870b0a92001c03c805b005d001e0078013000206f44b187011f76186c003801f00560262003c0011726003c0098b6901d2008a002c00101a9000e01480018016000c00e84630032001404285f300020054026800700260024000800f0a3a01ec7148016800b) (ReplayFast.packedGroup 0 0x300020402001c0010c42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32710 : (runProg 6 (evenMask 217) (s32710,get4 s32710 0) p32710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h68 h75 h76 h80 h84 h93 h94 h100 h109 h110 h116 h117 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32710 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4936 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z984 20),(R Z5715 u124 124),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1951,Z6554,Z1951,Z1951⟩,⟨(R u121 Z3060 121),(R Z7262 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z293,Z5237,Z293,Z293⟩,⟨(R u120 Z1217 120),(R (R Z5864 u117 117) u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2183 u110 110),(R (R Z6748 u68 68) u75 75),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3524,Z7587,Z3524,Z3524⟩⟩,⟨⟨(R Z488 u76 76),(R Z5406 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z6124,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6845 u68 68),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3775⟩,⟨⟨(R u7 Z725 7),(R (R Z5559 u93 93) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z6334 u80 80),Z1746,Z1746⟩,⟨(R u126 Z2815 126),(R Z7040 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4983 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5754,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z6616,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7300 u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5283 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5984 u68 68),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2226,(R Z6767 u68 68),Z2226,Z2226⟩,⟨Z3579,Z7707,Z3579,Z3579⟩⟩,⟨⟨(R u12 Z555 12),(R Z5439 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1560,(R (R Z6176 u75 75) u80 80),Z1560,Z1560⟩,⟨(R u121 Z2535 121),(R Z6877 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3825⟩,⟨⟨(R u1 Z825 1),(R Z5589 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z6380,Z1790,Z1790⟩,⟨(R u120 Z2907 120),(R Z7068 u80 80),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5019 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R (R Z5795 u109 109) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,Z6672,Z2041,Z2041⟩,⟨Z3378,(R Z7463 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z342 7),Z5318,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,(R Z6020 u68 68),Z1352,Z1352⟩,⟨Z2253,(R Z6799 u68 68),Z2253,Z2253⟩,⟨Z3647,Z7823,Z3647,Z3647⟩⟩,⟨⟨Z609,(R Z5493 u127 127),Z609,Z609⟩,⟨Z1623,(R Z6218 u75 75),Z1623,Z1623⟩,⟨(R u116 Z2598 116),(R Z6909 u75 75),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3875⟩,⟨⟨Z882,(R Z5636 u124 124),Z882,Z882⟩,⟨Z1831,Z6432,Z1831,Z1831⟩,⟨(R u121 Z2949 121),Z7100,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4644 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5056 u124 124) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5830 u109 109) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),(R Z6726 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3449,Z7524,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5361 u100 100) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u75 75),Z6074,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6821 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5524 u93 93) u100 100) u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6276,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2649 116),(R Z6939 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4284 u109 109)⟩,⟨⟨Z943,(R (R Z5671 u100 100) u127 127),Z943,Z943⟩,⟨Z1895,Z6492,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7179 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4702 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4950 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5730 u109 109) u124 124),Z1023,Z1023⟩,⟨Z1963,Z6574,Z1963,Z1963⟩,⟨(R u126 Z3204 126),(R Z7268 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z297,(R Z5245 u124 124),Z297,Z297⟩,⟨(R u120 Z1228 120),(R Z5956 u68 68),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2189,(R (R Z6752 u68 68) u75 75),Z2189,Z2189⟩,⟨Z3534,Z7607,Z3534,Z3534⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5413 u117 117) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6136,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u64 Z2462 64),(R Z6857 u68 68),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3782⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1758,Z6350,Z1758,Z1758⟩,⟨Z2836,(R Z7046 u75 75),Z2836,Z2836⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4993 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5768,Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6632,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,Z7311,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5290 u109 109) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5992 u68 68),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2239 u75 75),(R (R Z6782 u68 68) u80 80),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3594,Z7723,Z3594,Z3594⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5452 u100 100) u124 124),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1579,(R Z6192 u75 75),Z1579,Z1579⟩,⟨(R u121 Z2548 121),(R Z6886 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨(R u65 Z845 65),(R Z5607 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u100 100),Z6392,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7072 u80 80),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5027 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5806 u127 127),Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z6700,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3385,(R Z7470 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5336 u93 93) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1361,Z6038,Z1361,Z1361⟩,⟨(R u12 Z2257 12),(R Z6805 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3656⟩,⟨⟨Z623,(R Z5502 u127 127),Z623,Z623⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6232 u75 75),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2611,Z6919,Z2611,Z2611⟩,Z3955⟩,⟨⟨Z907,(R Z5642 u127 127),Z907,Z907⟩,⟨(R Z1842 u52 52),Z6440,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2953 121),Z7132,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5201,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z6734 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3469,Z7541,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z452 12),(R Z5371 u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u12 Z1397 12),Z6084,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2402,(R Z6829 u68 68),Z2402,Z2402⟩,Z3715⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z6300 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6953,Z2665,Z2665⟩,(R Z4311 u127 127)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5683 u100 100) u109 109) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u109 109),Z6506,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3019 57),(R (R Z7192 u75 75) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4965 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5737 u127 127),Z1046,Z1046⟩,⟨(R Z1976 u110 110),Z6588,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u64 Z3221 64),(R Z7278 u75 75),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5257 u100 100) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R Z5964 u68 68) u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z6756 u68 68) u75 75),Z2207,Z2207⟩,⟨Z3564,Z7623,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5423 u93 93) u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6144,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6862 u68 68),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3801⟩,⟨⟨(R u12 Z775 12),(R (R Z5576 u93 93) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1762 u100 100),Z6358,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2842,(R Z7050 u75 75),Z2842,Z2842⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5000 u100 100) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5778 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6640,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R Z7398 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z334,(R Z5301 u124 124),Z334,Z334⟩,⟨Z1328,(R Z6002 u68 68),Z1328,Z1328⟩,⟨Z2243,(R (R Z6788 u68 68) u80 80),Z2243,Z2243⟩,⟨Z3610,Z7749,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z564 12),(R Z5471 u124 124),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6200 u75 75),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6892,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5616 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,Z6408,Z1817,Z1817⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7077 u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4595⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5040 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5813 u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2070 120),(R (R Z6716 u68 68) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3424,Z7491,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z389 1),Z5341,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z6048,Z1372,Z1372⟩,⟨(R u12 Z2262 12),(R Z6810 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3670⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5511 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1663 1),Z6244,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z6925,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z911 u84 84),(R (R Z5649 u117 117) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1873,Z6456,Z1873,Z1873⟩,⟨(R u121 Z2957 121),Z7147,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4670 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5218 u117 117),Z268,Z268⟩,⟨(R u71 Z1175 71),(R Z5846 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6738 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3475,Z7557,Z3475,Z3475⟩⟩,⟨⟨Z472,(R Z5381 u127 127),Z472,Z472⟩,⟨(R u20 Z1403 20),(R Z6104 u75 75),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2413,(R Z6834 u68 68),Z2413,Z2413⟩,Z3737⟩,⟨⟨(R u7 Z710 7),(R (R Z5540 u93 93) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z6312 u80 80),Z1723,Z1723⟩,⟨Z2738,Z6987,Z2738,Z2738⟩,(R Z4356 u117 117)⟩,⟨⟨(R u20 Z971 20),(R (R Z5692 u100 100) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6520,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3029 57),(R Z7203 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4719 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4978 u93 93) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),(R Z5746 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z6604,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7295 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5264 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R Z5974 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R (R Z6760 u68 68) u75 75),Z2217,Z2217⟩,⟨Z3570,Z7675,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5430 u93 93) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6160,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z6868 u68 68),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3808⟩,⟨⟨Z811,(R (R (R Z5582 u93 93) u117 117) u124 124),Z811,Z811⟩,⟨Z1773,Z6368,Z1773,Z1773⟩,⟨(R u120 Z2857 120),Z7059,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5010 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z5785 u117 117) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6652,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R Z7412 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5309 u117 117) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1339 u94 94),(R Z6012 u68 68),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u12 Z2249 12),(R Z6794 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3632,Z7798,Z3632,Z3632⟩⟩,⟨⟨Z599,(R (R Z5484 u109 109) u117 117),Z599,Z599⟩,⟨Z1606,(R Z6208 u75 75),Z1606,Z1606⟩,⟨(R u116 Z2587 116),Z6896,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3863⟩,⟨⟨Z864,(R (R Z5628 u109 109) u117 117),Z864,Z864⟩,⟨Z1823,Z6422,Z1823,Z1823⟩,⟨(R u57 Z2945 57),Z7085,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5049 u124 124),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1146 7),(R (R Z5822 u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u100 100),(R Z6721 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3439,Z7512,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z405 1),Z5347,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1388 u75 75),Z6064,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6814 u68 68),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3689⟩,⟨⟨Z654,(R (R Z5517 u93 93) u117 117),Z654,Z654⟩,⟨(R u1 Z1675 1),Z6260,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2645 116),(R Z6933 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4116 u124 124)⟩,⟨⟨Z915,(R (R Z5662 u100 100) u127 127),Z915,Z915⟩,⟨Z1885,Z6472,Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z7155,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4686 u124 124)⟩⟩,⟨⟨⟨Z287,(R (R Z5231 u93 93) u117 117),Z287,Z287⟩,⟨(R u20 Z1194 20),(R Z5855 u124 124),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2164,(R Z6743 u68 68),Z2164,Z2164⟩,⟨Z3509,Z7578,Z3509,Z3509⟩⟩,⟨⟨Z484,(R (R Z5396 u109 109) u127 127),Z484,Z484⟩,⟨Z1407,(R Z6112 u80 80),Z1407,Z1407⟩,⟨Z2432,(R Z6841 u68 68),Z2432,Z2432⟩,Z3750⟩,⟨⟨(R u7 Z719 7),(R (R Z5551 u93 93) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z6324 u80 80),Z1734,Z1734⟩,⟨(R (R Z2744 u54 54) u61 61),Z7009,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,Z6534,Z1931,Z1931⟩,⟨(R u57 Z3033 57),(R Z7227 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4732 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4939,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z987 20),(R Z5716 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1954,Z6556,Z1954,Z1954⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z7265 u75 75),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z294,Z5240,Z294,Z294⟩,⟨Z1222,(R (R Z5865 u117 117) u127 127),Z1222,Z1222⟩,⟨(R Z2185 u110 110),(R (R (R Z6749 u68 68) u75 75) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3525,Z7591,Z3525,Z3525⟩⟩,⟨⟨(R Z489 u76 76),(R Z5407 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u20 Z1412 20),Z6128,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6847 u68 68),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3776⟩,⟨⟨(R u71 Z745 71),(R (R Z5561 u93 93) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R Z6336 u80 80),Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R Z7042 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4985,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5759 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6620,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,(R Z7302 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),(R Z5284 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5986 u68 68),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2236,(R Z6770 u68 68),Z2236,Z2236⟩,⟨Z3589,Z7708,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z556 12),(R Z5441 u124 124),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1566,(R Z6180 u75 75),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z6878 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨(R u1 Z827 1),(R (R Z5596 u100 100) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,Z6382,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7069 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5020 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R Z5800 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2052,Z6674,Z2052,Z2052⟩,⟨Z3380,(R Z7464 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z343 7),Z5321,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R Z6028 u68 68),Z1355,Z1355⟩,⟨Z2254,(R Z6800 u68 68),Z2254,Z2254⟩,⟨Z3649,Z7836,Z3649,Z3649⟩⟩,⟨⟨Z615,(R Z5497 u124 124),Z615,Z615⟩,⟨Z1637,(R Z6220 u75 75),Z1637,Z1637⟩,⟨(R u116 Z2599 116),(R Z6911 u75 75),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3881⟩,⟨⟨Z895,(R Z5637 u127 127),Z895,Z895⟩,⟨Z1833,Z6434,Z1833,Z1833⟩,⟨(R u121 Z2950 121),Z7102,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4646 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5193,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5831 u109 109) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R (R Z6731 u68 68) u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3451,Z7526,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5362 u100 100) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1393 u75 75),Z6076,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6824 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3710⟩,⟨⟨Z683,(R (R Z5525 u93 93) u100 100),Z683,Z683⟩,⟨(R u65 Z1698 65),Z6284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R Z6941 u80 80),Z2655,Z2655⟩,Z4292⟩,⟨⟨Z958,(R Z5673 u100 100),Z958,Z958⟩,⟨Z1897,Z6496,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7185 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4951 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5731 u109 109) u127 127),Z1032,Z1032⟩,⟨(R Z1971 u110 110),Z6576,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7269 u75 75),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z298,(R Z5246 u127 127),Z298,Z298⟩,⟨(R Z1229 u84 84),(R Z5958 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,(R (R Z6753 u68 68) u75 75),Z2196,Z2196⟩,⟨Z3546,Z7608,Z3546,Z3546⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5414 u117 117) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1442 u84 84) u124 124),Z6138,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2463,(R Z6858 u68 68),Z2463,Z2463⟩,Z3783⟩,⟨⟨(R u12 Z759 12),(R (R Z5570 u93 93) u124 124),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1759 u100 100),Z6352,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2837,(R Z7047 u75 75),Z2837,Z2837⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4994 u100 100) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5772 u124 124),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,Z7320,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),Z5292,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1316,(R Z5996 u68 68),Z1316,Z1316⟩,⟨(R Z2240 u75 75),(R (R Z6783 u68 68) u80 80),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3595,Z7741,Z3595,Z3595⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5453 u100 100) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1584,(R Z6194 u75 75),Z1584,Z1584⟩,⟨(R Z2556 u117 117),Z6887,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3839⟩,⟨⟨(R u65 Z847 65),Z5608,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),Z6400,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7073 u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z4566⟩⟩,⟨⟨⟨Z88,(R Z5028 u127 127),Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5809 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6708,Z2058,Z2058⟩,⟨Z3386,(R Z7479 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5338 u93 93) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1363,Z6040,Z1363,Z1363⟩,⟨(R u12 Z2258 12),(R Z6806 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3658⟩,⟨⟨Z625,(R (R Z5504 u117 117) u124 124),Z625,Z625⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6234 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2613,Z6920,Z2613,Z2613⟩,Z4060⟩,⟨⟨Z908,(R Z5645 u124 124),Z908,Z908⟩,⟨(R Z1843 u52 52),Z6448,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2954 121),Z7133,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5206 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5841 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z6735 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3470,Z7542,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z453 12),(R Z5372 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1398,Z6092,Z1398,Z1398⟩,⟨Z2403,(R Z6831 u68 68),Z2403,Z2403⟩,Z3719⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5532 u93 93),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z6304 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6958,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4328⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5685 u100 100) u109 109) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1920 u117 117),Z6508,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z7195 u75 75) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4715 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4967 u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R Z5741 u124 124),Z1047,Z1047⟩,⟨Z1977,Z6592,Z1977,Z1977⟩,⟨Z3231,(R Z7283 u75 75),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),Z5258,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5968 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R (R Z6757 u68 68) u75 75),Z2209,Z2209⟩,⟨Z3566,Z7633,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z548 12),(R Z5426 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1461,Z6148,Z1461,Z1461⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6864 u68 68),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3803⟩,⟨⟨(R u12 Z776 12),(R (R Z5577 u93 93) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1763,Z6360,Z1763,Z1763⟩,⟨(R Z2848 u56 56),Z7054,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5001 u100 100) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5781 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,(R Z7399 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),(R Z5302 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1336 u94 94),(R Z6004 u68 68),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2244,(R (R Z6789 u68 68) u80 80),Z2244,Z2244⟩,⟨Z3611,Z7750,Z3611,Z3611⟩⟩,⟨⟨(R u12 Z565 12),(R Z5472 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6202 u75 75),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6893,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3860⟩,⟨⟨(R u65 Z854 65),(R Z5623 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6412,Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R Z7078 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4602⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5041 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5816 u124 124) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R Z6717 u68 68),Z2071,Z2071⟩,⟨Z3425,Z7494,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),Z5342,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,Z6052,Z1374,Z1374⟩,⟨Z2269,(R Z6811 u68 68),Z2269,Z2269⟩,Z3672⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5513 u93 93) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),Z6248,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),Z6927,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4100⟩,⟨⟨(R Z912 u84 84),(R (R Z5652 u124 124) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1876,Z6460,Z1876,Z1876⟩,⟨(R u121 Z2958 121),Z7152,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5220 u124 124),Z269,Z269⟩,⟨Z1177,(R (R Z5848 u117 117) u124 124),Z1177,Z1177⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6740 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3501,Z7567,Z3501,Z3501⟩⟩,⟨⟨Z473,(R Z5388 u124 124),Z473,Z473⟩,⟨(R u12 Z1404 12),Z6106,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2417,(R Z6835 u68 68),Z2417,Z2417⟩,Z3738⟩,⟨⟨(R u7 Z713 7),(R (R Z5541 u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z6316 u80 80),Z1724,Z1724⟩,⟨(R (R Z2740 u54 54) u61 61),Z6993,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4364 u124 124)⟩,⟨⟨(R u20 Z972 20),(R (R Z5696 u100 100) u124 124),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1924,Z6522,Z1924,Z1924⟩,⟨(R u57 Z3030 57),(R Z7204 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4720 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4979 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R (R Z5748 u117 117) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z6610,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7296 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5266 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5976 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,(R (R Z6761 u68 68) u75 75),Z2220,Z2220⟩,⟨Z3572,Z7691,Z3572,Z3572⟩⟩,⟨⟨(R u12 Z552 12),(R Z5435 u109 109),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1553,Z6168,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6869 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3809⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z6370,Z1779,Z1779⟩,⟨(R u120 Z2858 120),Z7060,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5011 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,(R (R Z5788 u124 124) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z6656,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7449 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5312 u124 124) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1340 u94 94),(R Z6014 u68 68),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2250,(R Z6795 u68 68),Z2250,Z2250⟩,⟨Z3642,Z7799,Z3642,Z3642⟩⟩,⟨⟨Z603,(R (R Z5486 u109 109) u124 124),Z603,Z603⟩,⟨Z1614,(R Z6212 u75 75),Z1614,Z1614⟩,⟨(R u116 Z2589 116),(R Z6903 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3864⟩,⟨⟨(R u20 Z875 20),(R (R Z5630 u109 109) u124 124),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1825,Z6424,Z1825,Z1825⟩,⟨(R u57 Z2946 57),Z7087,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5050 u127 127),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1148 7),(R (R Z5826 u109 109) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6723 u68 68),Z2083,Z2083⟩,⟨Z3441,Z7515,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),(R Z5348 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z6068,Z1389,Z1389⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6817 u68 68),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3690⟩,⟨⟨Z657,(R (R Z5519 u93 93) u124 124),Z657,Z657⟩,⟨(R u65 Z1689 65),Z6264,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2646 116),(R Z6934 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4120 u127 127)⟩,⟨⟨(R Z916 u84 84),(R Z5663 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1888,Z6476,Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4687 u124 124)⟩⟩,⟨⟨⟨Z288,(R (R Z5233 u93 93) u124 124),Z288,Z288⟩,⟨(R Z1206 u56 56),(R (R Z5858 u117 117) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2166,(R Z6744 u68 68),Z2166,Z2166⟩,⟨Z3515,Z7581,Z3515,Z3515⟩⟩,⟨⟨Z485,Z5397,Z485,Z485⟩,⟨(R u20 (R u12 Z1408 12) 20),Z6114,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2434,(R Z6842 u68 68),Z2434,Z2434⟩,Z3754⟩,⟨⟨(R u7 Z720 7),(R Z5552 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R Z6328 u80 80),Z1735,Z1735⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7026,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u20 Z978 20),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1937,Z6536,Z1937,Z1937⟩,⟨(R u57 Z3034 57),(R Z7232 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4941,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u20 Z994 20) u52 52),(R Z5723 u124 124),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1956,Z6560,Z1956,Z1956⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7266 u75 75),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z295,Z5241,Z295,Z295⟩,⟨(R u120 Z1223 120),(R (R Z5868 u124 124) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2187 u110 110),(R (R Z6750 u68 68) u75 75),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3530,Z7596,Z3530,Z3530⟩⟩,⟨⟨(R Z490 u76 76),(R Z5410 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z6130,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2454,(R Z6852 u68 68),Z2454,Z2454⟩,Z3778⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R Z6340 u80 80),Z1756,Z1756⟩,⟨(R u126 Z2818 126),(R Z7043 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4989 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R Z5766 u109 109) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6628,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z7308,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),(R Z5287 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1312 u58 58),(R Z5988 u68 68),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2237 u75 75),(R (R Z6779 u68 68) u80 80),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3591,Z7713,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z557 12),(R Z5442 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1574,(R Z6184 u75 75),Z1574,Z1574⟩,⟨(R u121 Z2542 121),(R Z6880 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R (R Z5597 u100 100) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z6384,Z1805,Z1805⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7070 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5021 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R Z5801 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u56 56),Z6680,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3382,(R Z7465 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z344 7),(R Z5325 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z6032,Z1358,Z1358⟩,⟨(R u12 Z2255 12),(R Z6801 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3651⟩,⟨⟨Z620,(R Z5498 u127 127),Z620,Z620⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6224 u75 75),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2602 116),(R Z6912 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3882⟩,⟨⟨Z897,(R Z5639 u117 117),Z897,Z897⟩,⟨Z1836,Z6436,Z1836,Z1836⟩,⟨(R u121 Z2951 121),Z7110,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5195,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z6732 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3454,Z7527,Z3454,Z3454⟩⟩,⟨⟨(R Z436 u75 75),Z5363,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1394,Z6080,Z1394,Z1394⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6825 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z6292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6948,Z2658,Z2658⟩,(R Z4307 u124 124)⟩,⟨⟨Z961,(R (R Z5678 u100 100) u124 124),Z961,Z961⟩,⟨Z1898,Z6500,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7189 u75 75) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4958 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z5732,Z1038,Z1038⟩,⟨(R Z1974 u110 110),Z6580,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u64 Z3219 64),(R Z7273 u75 75),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5249 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R Z5960 u68 68),Z1235,Z1235⟩,⟨Z2198,(R (R Z6754 u68 68) u75 75),Z2198,Z2198⟩,⟨Z3550,Z7613,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5417 u124 124) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6140,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u64 Z2474 64),(R Z6859 u68 68),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3786⟩,⟨⟨(R u12 Z770 12),(R (R Z5571 u93 93) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1760 u100 100),Z6354,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2839,(R Z7048 u75 75),Z2839,Z2839⟩,(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4997 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5773 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6636,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3324,Z7332,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z332 71),(R Z5296 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1317,(R Z5998 u68 68),Z1317,Z1317⟩,⟨(R Z2241 u75 75),(R (R Z6785 u68 68) u80 80),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3596,Z7742,Z3596,Z3596⟩⟩,⟨⟨(R u12 Z561 12),(R Z5462 u124 124),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1585,(R Z6196 u75 75),Z1585,Z1585⟩,⟨Z2560,Z6888,Z2560,Z2560⟩,Z3854⟩,⟨⟨(R u65 Z849 65),(R Z5613 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u100 100),Z6404,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2920 120),(R Z7074 u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5034 u109 109) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5810 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2059 120),(R Z6713 u68 68),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3388,Z7489,Z3388,Z3388⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z5339 u93 93) u127 127),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1364,(R Z6044 u80 80),Z1364,Z1364⟩,⟨(R u12 Z2260 12),(R Z6807 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3663⟩,⟨⟨(R Z646 u93 93),(R (R Z5505 u117 117) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6236 u80 80),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2632,Z6923,Z2632,Z2632⟩,Z4064⟩,⟨⟨Z909,(R Z5646 u127 127),Z909,Z909⟩,⟨(R Z1844 u52 52),Z6452,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2955 121),Z7145,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4667 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5207 u127 127),Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5842 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z6736 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3471,Z7547,Z3471,Z3471⟩⟩,⟨⟨(R u12 Z456 12),Z5377,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u20 Z1399 20),Z6100,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2404,(R Z6832 u68 68),Z2404,Z2404⟩,Z3733⟩,⟨⟨Z705,(R Z5537 u93 93),Z705,Z705⟩,⟨Z1706,(R Z6308 u80 80),Z1706,Z1706⟩,⟨(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),Z6974,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124)⟩,(R Z4340 u109 109)⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5686 u100 100) u109 109) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6512,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3021 57),(R (R Z7198 u75 75) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4716 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4975 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5742 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6600,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3237 u61 61),(R Z7293 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z5259,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R (R Z5970 u68 68) u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R (R Z6758 u68 68) u75 75),Z2212,Z2212⟩,⟨Z3568,Z7654,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5427 u93 93) u117 117),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6152,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z6865 u68 68),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3805⟩,⟨⟨(R u12 Z777 12),(R (R Z5579 u93 93) u124 124),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1764 u100 100),Z6362,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2849 u56 56),Z7055,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5003,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5782 u127 127),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6644,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,(R Z7400 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),(R Z5305 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1337 u94 94),(R Z6008 u68 68),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2245,(R (R Z6790 u68 68) u80 80),Z2245,Z2245⟩,⟨Z3613,Z7754,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z566 12),(R Z5479 u124 124),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1604 u127 127),(R Z6204 u75 75),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6894,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R u65 Z856 65),(R Z5624 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z6416,Z1820,Z1820⟩,⟨(R u57 Z2940 57),Z7082,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5045 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5818 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2072 120),(R Z6719 u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3427,Z7497,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z398 1),Z5343,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z6056,Z1376,Z1376⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6812 u68 68),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3675⟩,⟨⟨Z652,(R Z5515 u93 93),Z652,Z652⟩,⟨(R u1 Z1672 1),Z6252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),Z6931,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4108 u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5654 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1877,Z6464,Z1877,Z1877⟩,⟨(R u121 Z2959 121),Z7153,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4672 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5221 u127 127),Z270,Z270⟩,⟨Z1182,(R (R Z5849 u117 117) u127 127),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6741 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3503,Z7568,Z3503,Z3503⟩⟩,⟨⟨Z476,(R Z5389 u127 127),Z476,Z476⟩,⟨(R u20 Z1405 20),Z6108,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2425,(R Z6838 u68 68),Z2425,Z2425⟩,Z3739⟩,⟨⟨(R u7 Z714 7),(R (R Z5549 u93 93) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z6320 u80 80),Z1726,Z1726⟩,⟨(R (R Z2741 u54 54) u61 61),Z6995,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u20 Z973 20),(R (R Z5697 u100 100) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1925,Z6524,Z1925,Z1925⟩,⟨(R u57 Z3031 57),(R Z7205 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4730 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4981,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5749 u117 117) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z6612,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7298 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5267 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5978 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,(R (R Z6764 u68 68) u80 80),Z2221,Z2221⟩,⟨Z3574,Z7696,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z553 12),Z5437,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1554,(R Z6172 u75 75),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z6874 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z6374,Z1787,Z1787⟩,⟨(R (R Z2877 u117 117) u127 127),Z7061,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R Z5792 u109 109) u117 117),Z1118,Z1118⟩,⟨Z2024,Z6660,Z2024,Z2024⟩,⟨Z3375,(R Z7450 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z340 7),Z5314,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z6016 u68 68),Z1341,Z1341⟩,⟨(R u12 Z2251 12),(R Z6796 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3644,Z7808,Z3644,Z3644⟩⟩,⟨⟨Z605,(R (R Z5487 u109 109) u127 127),Z605,Z605⟩,⟨(R u64 Z1615 64),(R Z6214 u75 75),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2590 116),(R Z6905 u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3866⟩,⟨⟨(R u20 Z877 20),(R (R Z5631 u109 109) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1827,Z6428,Z1827,Z1827⟩,⟨(R u57 Z2947 57),Z7090,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5052 u117 117) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5827 u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z6724 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,Z7516,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),(R Z5350 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u75 75),Z6070,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2310,(R Z6818 u68 68),Z2310,Z2310⟩,Z3696⟩,⟨⟨Z663,(R (R Z5520 u93 93) u127 127),Z663,Z663⟩,⟨(R u65 Z1692 65),Z6268,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2647 116),(R Z6937 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4248 u124 124)⟩,⟨⟨Z917,(R (R Z5668 u100 100) u117 117),Z917,Z917⟩,⟨Z1893,Z6480,Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z7163,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4688 u124 124)⟩⟩,⟨⟨⟨Z289,(R (R Z5234 u93 93) u127 127),Z289,Z289⟩,⟨Z1210,(R (R Z5859 u117 117) u127 127),Z1210,Z1210⟩,⟨Z2171,(R Z6745 u68 68),Z2171,Z2171⟩,⟨Z3519,Z7582,Z3519,Z3519⟩⟩,⟨⟨Z486,(R Z5401 u124 124),Z486,Z486⟩,⟨(R u20 Z1409 20),Z6116,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6843 u68 68),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R (R Z5557 u93 93) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z6330 u80 80),Z1743,Z1743⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7037 u75 75),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u20 Z981 20),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6544,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3058 121),(R Z7253 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4929 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4947,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u20 Z996 20) u52 52),(R Z5724 u127 127),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1957,Z6572,Z1957,Z1957⟩,⟨(R u126 Z3197 126),(R Z7267 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z296,(R Z5243 u117 117),Z296,Z296⟩,⟨(R u120 Z1224 120),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2188 u110 110),(R (R Z6751 u68 68) u75 75),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3531,Z7605,Z3531,Z3531⟩⟩,⟨⟨Z491,(R Z5411 u127 127),Z491,Z491⟩,⟨Z1421,Z6132,Z1421,Z1421⟩,⟨Z2459,(R Z6856 u68 68),Z2459,Z2459⟩,Z3780⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z6348 u80 80),Z1757,Z1757⟩,⟨Z2825,(R Z7045 u75 75),Z2825,Z2825⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4990 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5767 u109 109) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6630,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3320,Z7309,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5288 u109 109) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5990 u68 68),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2238 u75 75),(R (R Z6780 u68 68) u80 80),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3593,Z7714,Z3593,Z3593⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5450 u100 100) u117 117),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1578,(R Z6188 u75 75),Z1578,Z1578⟩,⟨(R u121 Z2547 121),(R Z6884 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R Z5606 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z6386,Z1808,Z1808⟩,⟨(R u120 Z2914 120),(R Z7071 u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5025 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),(R Z5805 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2054 u56 56),Z6688,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3384,(R Z7469 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R Z5326 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,(R Z6036 u75 75),Z1359,Z1359⟩,⟨Z2256,(R Z6802 u68 68),Z2256,Z2256⟩,Z3653⟩,⟨⟨Z621,(R Z5501 u124 124),Z621,Z621⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6230 u75 75),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2605,Z6918,Z2605,Z2605⟩,Z3947⟩,⟨⟨Z899,(R Z5641 u124 124),Z899,Z899⟩,⟨(R Z1839 u52 52),Z6438,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2952 121),Z7121,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5196 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R (R Z6733 u68 68) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3456,Z7539,Z3456,Z3456⟩⟩,⟨⟨Z440,Z5364,Z440,Z440⟩,⟨(R u20 Z1396 20),Z6082,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2401,(R Z6828 u68 68),Z2401,Z2401⟩,Z3713⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z5530 u93 93) u100 100) u124 124),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z6296 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z6949,Z2659,Z2659⟩,(R Z4308 u124 124)⟩,⟨⟨(R Z964 u84 84),(R (R Z5679 u100 100) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6504,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z3018,(R (R Z7191 u75 75) u80 80),Z3018,Z3018⟩,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4962 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z5736 u124 124),Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z6584,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 Z3220 64),(R Z7274 u75 75),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5256 u100 100) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),(R (R Z5962 u68 68) u75 75),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R (R Z6755 u68 68) u75 75),Z2204,Z2204⟩,⟨Z3563,Z7614,Z3563,Z3563⟩⟩,⟨⟨Z519,(R Z5418 u93 93),Z519,Z519⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6142,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2485,(R Z6860 u68 68),Z2485,Z2485⟩,Z3787⟩,⟨⟨(R u12 Z771 12),(R (R Z5575 u93 93) u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1761 u100 100),Z6356,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2840,(R Z7049 u75 75),Z2840,Z2840⟩,(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4998 u100 100) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5777 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6638,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3325,Z7367,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z333 71),(R Z5297 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1322,(R Z6000 u68 68),Z1322,Z1322⟩,⟨Z2242,(R (R Z6786 u68 68) u80 80),Z2242,Z2242⟩,⟨Z3609,Z7743,Z3609,Z3609⟩⟩,⟨⟨(R u12 Z563 12),(R Z5463 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6198 u75 75),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6889,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5615 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u100 100),Z6406,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7075 u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5035 u109 109) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5812 u117 117) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2064 120),(R Z6715 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3390,Z7490,Z3390,Z3390⟩⟩,⟨⟨Z387,(R Z5340 u100 100),Z387,Z387⟩,⟨Z1365,Z6046,Z1365,Z1365⟩,⟨(R u12 Z2261 12),(R Z6808 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3666⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5508 u124 124) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1659,Z6240,Z1659,Z1659⟩,⟨(R Z2634 u52 52),Z6924,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4077⟩,⟨⟨Z910,(R (R Z5648 u117 117) u124 124),Z910,Z910⟩,⟨Z1871,Z6454,Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7146,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4668 u124 124)⟩⟩,⟨⟨⟨Z267,Z5216,Z267,Z267⟩,⟨(R u71 Z1174 71),(R Z5845 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2138,(R Z6737 u68 68),Z2138,Z2138⟩,⟨Z3473,Z7548,Z3473,Z3473⟩⟩,⟨⟨Z459,(R Z5380 u124 124),Z459,Z459⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z6102 u75 75),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2407,(R Z6833 u68 68),Z2407,Z2407⟩,Z3735⟩,⟨⟨(R u7 Z707 7),(R (R Z5538 u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z6310 u80 80),Z1712,Z1712⟩,⟨Z2735,Z6976,Z2735,Z2735⟩,(R Z4354 u117 117)⟩,⟨⟨Z969,(R (R Z5691 u100 100) u124 124),Z969,Z969⟩,⟨(R (R Z1922 u109 109) u117 117),Z6516,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z7199 u75 75) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4718 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4977 u93 93) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1050,(R Z5745 u124 124),Z1050,Z1050⟩,⟨(R u7 Z1984 7),Z6602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7294 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z320 71),Z5262,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R (R Z5972 u68 68) u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R (R Z6759 u68 68) u75 75),Z2216,Z2216⟩,⟨Z3569,Z7659,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5429 u93 93) u124 124),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6154,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6866 u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3806⟩,⟨⟨Z782,(R (R Z5580 u93 93) u127 127),Z782,Z782⟩,⟨Z1765,Z6364,Z1765,Z1765⟩,⟨(R Z2850 u56 56),Z7056,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5008 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5784 u117 117) u124 124),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6650,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z7403 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5308 u117 117) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1338,(R Z6010 u68 68),Z1338,Z1338⟩,⟨(R u12 Z2246 12),(R Z6793 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3620,Z7759,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z572 12),(R Z5480 u127 127),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6206 u75 75),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6895,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z859,(R Z5627 u109 109),Z859,Z859⟩,⟨Z1822,Z6420,Z1822,Z1822⟩,⟨(R u57 Z2941 57),Z7084,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5046 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5821 u109 109) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2076 120),(R Z6720 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3433,Z7501,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z404 1),Z5346,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1378,Z6060,Z1378,Z1378⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6813 u68 68),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3677⟩,⟨⟨Z653,(R Z5516 u93 93),Z653,Z653⟩,⟨(R u1 Z1674 1),Z6256,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2643 116),(R Z6932 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4113 u124 124)⟩,⟨⟨(R Z914 u84 84),(R (R Z5661 u100 100) u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,Z6468,Z1879,Z1879⟩,⟨(R u121 Z2960 121),Z7154,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4680 u117 117)⟩⟩,⟨⟨⟨Z271,(R Z5222 u93 93),Z271,Z271⟩,⟨(R u20 Z1193 20),(R (R Z5852 u124 124) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6742 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3505,Z7572,Z3505,Z3505⟩⟩,⟨⟨Z483,(R (R Z5395 u109 109) u124 124),Z483,Z483⟩,⟨(R u12 Z1406 12),(R Z6110 u80 80),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2427,(R Z6840 u68 68),Z2427,Z2427⟩,Z3741⟩,⟨⟨(R u7 Z716 7),(R (R Z5550 u93 93) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z6322 u80 80),Z1729,Z1729⟩,⟨(R (R Z2743 u54 54) u61 61),Z6996,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4402 u93 93)⟩,⟨⟨(R u20 Z975 20),(R (R Z5700 u100 100) u124 124),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1928,Z6532,Z1928,Z1928⟩,⟨(R u57 Z3032 57),(R Z7207 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4731 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4982,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5752 u124 124) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6614,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7299 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5276 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R Z5980 u68 68),Z1288,Z1288⟩,⟨Z2223,(R Z6765 u68 68),Z2223,Z2223⟩,⟨Z3575,Z7705,Z3575,Z3575⟩⟩,⟨⟨(R u12 Z554 12),Z5438,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1557,(R (R Z6174 u75 75) u80 80),Z1557,Z1557⟩,⟨(R u57 Z2518 57),(R Z6875 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨(R u1 Z823 1),(R Z5588 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z6376,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7063,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5017 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R (R Z5794 u109 109) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z6664,Z2030,Z2030⟩,⟨Z3376,(R Z7461 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z341 7),Z5316,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1349,(R Z6018 u68 68),Z1349,Z1349⟩,⟨(R u12 Z2252 12),(R Z6798 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3645,Z7814,Z3645,Z3645⟩⟩,⟨⟨Z606,(R Z5490 u117 117),Z606,Z606⟩,⟨(R u64 Z1616 64),(R Z6216 u75 75),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2596,(R Z6906 u75 75),Z2596,Z2596⟩,Z3868⟩,⟨⟨(R u20 Z879 20),Z5632,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1829,Z6430,Z1829,Z1829⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7096,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5053 u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5828 u109 109) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z6725 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),(R Z5351 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u75 75),Z6072,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6819 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5521 u93 93) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6272,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2648 116),(R Z6938 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u20 Z926 20),(R (R Z5670 u100 100) u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1894,Z6484,Z1894,Z1894⟩,⟨(R u121 Z2964 121),(R Z7174 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z291,Z5236,Z291,Z291⟩,⟨(R u120 Z1212 120),(R (R Z5862 u124 124) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2177,(R Z6747 u68 68),Z2177,Z2177⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩,⟨⟨(R Z487 u76 76),(R Z5402 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u12 Z1410 12),Z6120,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6844 u68 68),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R (R Z5558 u93 93) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z6332 u80 80),Z1744,Z1744⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7038 u75 75) u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u20 Z982 20),Z5710,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6552,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R Z7254 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4935 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32710 ok32710)
