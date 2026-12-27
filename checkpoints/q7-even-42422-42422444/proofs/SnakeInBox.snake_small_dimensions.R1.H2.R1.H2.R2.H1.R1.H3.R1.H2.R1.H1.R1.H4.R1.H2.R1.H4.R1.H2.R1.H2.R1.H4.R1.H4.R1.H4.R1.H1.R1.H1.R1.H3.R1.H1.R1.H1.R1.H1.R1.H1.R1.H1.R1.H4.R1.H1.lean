import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33305 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 8634085131775761973300) (lf 11879637129) (lf 11879637129)) (node (lf 129207314800843) (lf 7010555456314998652936) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773452463) (lf 8191246172719034187814) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 7969687071156861091852) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 972881980096708670) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 152834129715218) (lf 8486421093999130017820) (lf 152834129715218) (lf 152834129715218)) (node (lf 1414164371814563866) (lf 9371999948313946046548) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202699612367) (lf 7969741118750436147220) (lf 140202699612367) (lf 140202699612367)) (lf 3227943)) (node (node (lf 14966841503) (lf 8634031084182186917932) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 720650715021967368) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 855768598575562778) (lf 135805189808295) (lf 135805189808295)) (lf 3227993))) (node (node (node (lf 1409359877) (lf 102266124582956) (lf 1409359877) (lf 1409359877)) (node (lf 58826892337187) (lf 7822320309438543102010) (lf 58826892337187) (lf 58826892337187)) (node (lf 13758931085) (lf 8191210127429340741640) (lf 13758931085) (lf 13758931085)) (node (lf 974931) (lf 855777394668585002) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 125359358771296) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 9150639012831959007304) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112082825364) (lf 7969741114352389636108) (lf 117112082825364) (lf 117112082825364)) (node (lf 3482023) (lf 972886378143219782) (lf 3482023) (lf 3482023))) (node (node (lf 102815008776339) (lf 131951865233436) (lf 102815008776339) (lf 102815008776339)) (node (lf 1417373) (lf 136354743648356) (lf 1417373) (lf 1417373)) (node (lf 123710025179297) (lf 8191237155624174780436) (lf 123710025179297) (lf 123710025179297)) (lf 3391797)) (node (node (lf 123156108116112) (lf 9371972904725949218860) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670172896167501956) (lf 6493884492663606050824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642313) (lf 891813892027105312) (lf 66528037642313) (lf 66528037642313)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 125356405981236) (lf 11074183301) (lf 11074183301)) (node (lf 1053944579064430763) (lf 128655343566906) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14966972615) (lf 8191327221019652587528) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 8191246178216592326704) (lf 958517) (lf 958517))) (node (node (lf 5570207763) (lf 139653681234026) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 9150593979034708475980) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554312) (lf 855760901994168332) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211535)) (node (node (lf 1279038238836817932) (lf 9371981903129110954012) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228259873) (lf 9372026973210245202010) (lf 4228259873) (lf 4228259873)) (node (lf 15504007363) (lf 6493992586751244533782) (lf 15504007363) (lf 15504007363)) (lf 3408193)) (node (node (lf 1351717) (lf 8412616116499787612212) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8191029983444245594120) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139946) (lf 999887085186564128) (lf 130857656139946) (lf 130857656139946)) (lf 3309935))) (node (node (node (lf 42333143932933) (lf 119860189937736) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234445) (lf 9372026955618059157562) (lf 11611234445) (lf 11611234445)) (node (lf 15101141137) (lf 7969660049559096819724) (lf 15101141137) (lf 15101141137)) (node (lf 1693419988264583256) (lf 118759604682840) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801187861) (lf 7822230220953321111580) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622741) (lf 139652204838996) (lf 12416622741) (lf 12416622741)) (node (lf 122060489244874) (lf 828747003763834900) (lf 122060489244874) (lf 122060489244874)) (lf 3244315)) (node (node (lf 6375612447) (lf 109962706092076) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 9150621013826612281444) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 909809595080851478) (lf 125909249589412) (lf 125909249589412)) (lf 3162443)) (node (node (lf 15369281669) (lf 8486457135990288580660) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 6272631650169745866760) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332299202606) (lf 828759099599880230) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 112160655638556) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 8634103146174271488052) (lf 12416491657) (lf 12416491657)) (node (lf 1053962173398221003) (lf 8191147077034557440008) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9372026984762365821102) (lf 972868785957175334) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1216014783430770704) (lf 136353669906516) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 16040468655) (lf 8634085142770878251080) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 7010483400919983849484) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204243140798) (lf 7453376426261984362564) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1294487) (lf 116558702215196) (lf 1294487) (lf 1294487)) (node (lf 12819325083) (lf 125358956118106) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621479582) (lf 882806691967041556) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162411)) (node (node (lf 6509830175) (lf 123156845821996) (lf 6509830175) (lf 6509830175)) (node (lf 125908377215173) (lf 855777395541000234) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108012517094375590) (lf 891797395594592282) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 123156845821996) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380318609451) (lf 9150485882748046737466) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 6375989323) (lf 7453367386077380771848) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 8781541985277836836906) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 136354475212896) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 9372062992111659581512) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 7010555458514021908492) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 972888577166475338) (lf 3178761) (lf 3178761))) (node (node (lf 837756402579759250) (lf 8634058096983858167836) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341807) (lf 136354877866086) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 909808495569223700) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 2886000675) (lf 9371981911925203976236) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347394) (lf 7453115184498247565320) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 13282196226605860044872) (lf 7305766425083811184672) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3424615))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 8634085135074296856634) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190349) (lf 5534689831825006821388) (lf 15101190349) (lf 15101190349)) (node (lf 991351) (lf 891817192172601406) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 9150611993433217990732) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 7453376395475658784780) (lf 136354476007624) (lf 136354476007624)) (lf 3326223)) (node (node (lf 86322065875085) (lf 9372026939125384740892) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475229728) (lf 8855464099248444571744) (lf 21475229728) (lf 21475229728)) (node (lf 8634112179769926238370) (lf 891813891356016662) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522881)) (node (node (lf 10773132750418740527108) (lf 9371846808334429126708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 7305604282303086018568) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 7305676355290286866468) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 136352864600136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11611185293) (lf 8486421118188385828936) (lf 11611185293) (lf 11611185293)) (node (lf 1008919579920498832) (lf 5903633720499123699724) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16712122552) (lf 7305793463174249873470) (lf 16712122552) (lf 16712122552))) (node (node (lf 10182981059645083369476) (lf 8486313007608072929308) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228276247) (lf 9371954912317672259668) (lf 4228276247) (lf 4228276247)) (node (lf 999919527894007962) (lf 7969687075554907602964) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473693)) (node (node (lf 4228112407) (lf 9371846803936382615596) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 9371999957110039068772) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273482279) (lf 7010483408616565243930) (lf 57731273482279) (lf 57731273482279)) (lf 3293515)) (node (node (lf 3154436131) (lf 123157382692916) (lf 3154436131) (lf 3154436131)) (node (lf 1663051) (lf 7231871349203642138632) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 891813892429758502) (lf 132507192090799) (lf 132507192090799)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (node (lf 96768164659336) (lf 8634112153373526245428) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 891813890416492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 7305703380186586021930) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433759) (lf 1867876) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 8634103157169387765832) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 7969714092754625363980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 909834883848290372) (lf 3195139) (lf 3195139))) (node (node (lf 10404368998033204142098) (lf 8855392004271011168284) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 101165002719252) (lf 1843297) (lf 1843297)) (lf 3375405)) (node (node (lf 10625756950164884652048) (lf 136350985551916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289221) (lf 1071961172771455038) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 6272640670563140157472) (lf 66527500755045) (lf 66527500755045)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 136350985551916) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 116560715481146) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 7453376393276635529224) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1071957878195994672) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 131956697071716) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 9150539935839179931724) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1549291054346960968) (lf 855785093665898508) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3293449) (lf 1071975465952804952) (lf 3293449) (lf 3293449))) (node (node (lf 981886983952621714) (lf 8486529180390187106332) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140200551866543) (lf 136355548954736) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181492323) (lf 5903651740395191353366) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 12013838499) (lf 9372062976718496792620) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 828743704423596040) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098570) (lf 7305793446681575456800) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342697))) (node (node (node (lf 145140366778372) (lf 123157785346106) (lf 145140366778372) (lf 145140366778372)) (node (lf 1351106279510458404) (lf 9150611983537613340730) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16175079631) (lf 6124985642184786214924) (lf 16175079631) (lf 16175079631)) (node (lf 17114800375) (lf 1071961177267748926) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 8412490002516081475612) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703188) (lf 9150666036628746534988) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 909804097522712588) (lf 52232909840411) (lf 52232909840411)) (lf 3326229)) (node (node (lf 10805813397) (lf 8412526040109193527340) (lf 10805813397) (lf 10805813397)) (node (lf 5033746499) (lf 9150621011627589025888) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219359170628) (lf 7305766419586253045782) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3227973)) (node (node (lf 12148056227) (lf 8412634130898297126964) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745161) (lf 6493974564656153624584) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 792723701350400036) (lf 69826438324327) (lf 69826438324327)) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 123158993305676) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8486457146985404858440) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069563076752) (lf 7305586270103599759372) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3113076) (lf 8781532989073698357310) (lf 3113076) (lf 3113076))) (node (node (lf 117110136348821) (lf 9371756723147742019612) (lf 117110136348821) (lf 117110136348821)) (node (lf 1396180759832051734) (lf 9150611997831264501844) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 12913288357932669026334) (lf 7010483405318030360596) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3211553)) (node (node (lf 10805829783) (lf 8486421102795223040044) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 8855491124144743727206) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 720660609754202138) (lf 61029808136231) (lf 61029808136231)) (lf 3490125)) (node (node (lf 11745419427) (lf 131953475846196) (lf 11745419427) (lf 11745419427)) (node (lf 12175328513094859710530) (lf 747672311913824264) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 140203907735759) (lf 101166210678822) (lf 140203907735759) (lf 140203907735759)) (lf 3539325)))) (node (node (node (node (lf 1597603) (lf 131951865233436) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 9371999930721760002100) (lf 1400875) (lf 1400875)) (node (lf 182524098150412) (lf 7231979435594699227144) (lf 182524098150412) (lf 182524098150412)) (node (lf 202317723664432) (lf 101166479114282) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1187857) (lf 2031736) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 8855473093253559795784) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 738667311682322444) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 8191264204709729747014) (lf 3293443) (lf 3293443))) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532077) (lf 136354475212896) (lf 1532077) (lf 1532077)) (node (lf 193520556818464) (lf 855765300040679444) (lf 193520556818464) (lf 193520556818464)) (lf 3211569)) (node (node (lf 1008894837821505680) (lf 9150593961442522431532) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7822338331541218279556) (lf 5682227753418909384712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 7010555469509138186272) (lf 66527500755017) (lf 66527500755017)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 116560312827956) (lf 13221568645) (lf 13221568645)) (node (lf 129205167055019) (lf 9150539925943575281722) (lf 129205167055019) (lf 129205167055019)) (node (lf 1958095) (lf 8781541966586139164680) (lf 1958095) (lf 1958095)) (node (lf 135255098540210) (lf 855780693203468336) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1450129) (lf 136354877866086) (lf 1450129) (lf 1450129)) (node (lf 3557187619) (lf 131955086458956) (lf 3557187619) (lf 3557187619)) (node (lf 123709622493385) (lf 7305766414088694906892) (lf 123709622493385) (lf 123709622493385)) (lf 3244301)) (node (node (lf 15944730714125) (lf 9371972895929856196636) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044446) (lf 9150612001129799385178) (lf 139650796044446) (lf 139650796044446)) (node (lf 15772459235) (lf 7010483406417541988374) (lf 15772459235) (lf 15772459235)) (lf 3473723)) (node (node (lf 15235080355) (lf 7822320306140008218676) (lf 15235080355) (lf 15235080355)) (node (lf 126457663258823) (lf 5903633718300100444168) (lf 126457663258823) (lf 126457663258823)) (node (lf 131407411962027) (lf 7453376406470775062560) (lf 131407411962027) (lf 131407411962027)) (lf 3457387))) (node (node (node (lf 13490069641) (lf 136351925076026) (lf 13490069641) (lf 13490069641)) (node (lf 11879686315) (lf 9371981919621785370682) (lf 11879686315) (lf 11879686315)) (node (lf 16175079629) (lf 7010429357724455305228) (lf 16175079629) (lf 16175079629)) (node (lf 2039929) (lf 108864000032838) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 126458065109076) (lf 12148170917) (lf 12148170917)) (node (lf 122610245066955) (lf 828744804740546580) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 1302559) (lf 9371756731943835041836) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 9372026976508780085344) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219358924836) (lf 882787997316579350) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3227975)) (node (node (lf 11611185285) (lf 9371864822732938641460) (lf 11611185285) (lf 11611185285)) (node (lf 14564270279) (lf 7453205256490795139080) (lf 14564270279) (lf 14564270279)) (node (lf 69826438291503) (lf 8191210142822503530532) (lf 69826438291503) (lf 69826438291503)) (lf 3449251))) (node (node (node (lf 918828892453732493) (lf 139651667968076) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243499) (lf 9371900862525073948744) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 828747003226963980) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 8781541996272953114686) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087519248530) (lf 8265042150715703230492) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1531963) (lf 9150621005030519259220) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 720657311219318804) (lf 140202833862875) (lf 140202833862875)) (lf 3227941)) (node (node (lf 12819095707) (lf 116559775957036) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 9372063008604333998182) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 127008828350631) (lf 972878684917268506) (lf 127008828350631) (lf 127008828350631)) (lf 3473749)) (node (node (lf 11879637157) (lf 9150566944242804670516) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 7231889363602151653384) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 855775195645329446) (lf 131407411994799) (lf 131407411994799)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 98966515908636) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 9150593965840568942644) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 7305703361494888349704) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762366017742) (lf 891803992664358950) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 385055) (lf 126458065109076) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 131954818023496) (lf 11879702699) (lf 11879702699)) (node (lf 981901281160872082) (lf 693631315408535564) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203773386943) (lf 8781623061066245931070) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10604437650) (lf 8633995046589074866204) (lf 10604437650) (lf 10604437650)) (node (lf 1414162721943142426) (lf 9150666041026793046100) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202699612319) (lf 6494019607249497178132) (lf 140202699612319) (lf 140202699612319)) (lf 3260711)) (node (node (lf 8191210140627843104918) (lf 8855392013067104190508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 666609718516678668) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 7305793443383040573466) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277145))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 109963645616186) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 855758702970912776) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 7305793452179133595690) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 9371999941716876279880) (lf 11879702701) (lf 11879702701)) (node (lf 118761551593620) (lf 7010528436916257636364) (lf 118761551593620) (lf 118761551593620)) (node (lf 3514795) (lf 999907975907491910) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 136349911810076) (lf 120407194820755) (lf 120407194820755)) (node (lf 102266662387868) (lf 139653278580836) (lf 102266662387868) (lf 102266662387868)) (node (lf 15101321377) (lf 882786897804951572) (lf 15101321377) (lf 15101321377)) (lf 3424565)) (node (node (lf 1335331) (lf 8634112148975479734316) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7010393326728413020168) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 972878685319921696) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 126455917625396) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204834) (lf 131953878499386) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040714439) (lf 972852293282758664) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 891809490222497840) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8486529206778466173004) (lf 12148170915) (lf 12148170915)) (node (lf 123159866671304) (lf 7305793435686459179020) (lf 123159866671304) (lf 123159866671304)) (lf 3244303)) (node (node (lf 88521223397525) (lf 9150638988642703196188) (lf 88521223397525) (lf 88521223397525)) (node (lf 21475344432) (lf 9372063002007264231514) (lf 21475344432) (lf 21475344432)) (node (lf 15504007331) (lf 828753600967917590) (lf 15504007331) (lf 15504007331)) (lf 3440961)) (node (node (lf 29140078338083) (lf 8486403092794760036404) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 675614717875765256) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 1071944679627227168) (lf 130857655943338) (lf 130857655943338)) (lf 3342703))) (node (node (node (lf 42334217805837) (lf 125357748158536) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686309) (lf 9372062984415078187066) (lf 11879686309) (lf 11879686309)) (node (lf 16174882961) (lf 8191020978444014092300) (lf 16174882961) (lf 16174882961)) (node (lf 1693419988130267224) (lf 1071975470918910040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46732801122309) (lf 98966515908636) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973625493) (lf 8412724220483030745172) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489244826) (lf 7010456383720266088468) (lf 122060489244826) (lf 122060489244826)) (lf 3277083)) (node (node (lf 2080595991) (lf 8412616112101741101100) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 9371981942711529554020) (lf 15235375299) (lf 15235375299)) (node (lf 125909249589412) (lf 972859989864153110) (lf 125909249589412) (lf 125909249589412)) (lf 3195211)) (node (node (lf 125906229436549) (lf 8634031088580233429044) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502109321) (lf 6493992579054663139336) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 8781442903887011250214) (lf 132507192090855) (lf 132507192090855)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 116558702215196) (lf 548899) (lf 548899)) (node (lf 12416589961) (lf 8855464075059188760628) (lf 12416589961) (lf 12416589961)) (node (lf 1053962173263995074) (lf 792708308187611144) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9372026984762097385646) (lf 999890383721447462) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 9150593976835685220424) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7231844329804901122060) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203706269886) (lf 7969885260326791331908) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 1269787) (lf 1269787)) (node (lf 12550824107) (lf 126458467762266) (lf 12550824107) (lf 12550824107)) (node (lf 9371954918371161129118) (lf 891813891221798932) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195179)) (node (node (lf 2214830097) (lf 125355869110316) (lf 2214830097) (lf 2214830097)) (node (lf 117111478853765) (lf 855780694075883568) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720617126) (lf 972862188887408666) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380318601250) (lf 9371846811632964010042) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7449731147) (lf 7969876220142187741192) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 972870984980430890) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456909) (lf 139653010145376) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 8412670172889455689804) (lf 16174686381) (lf 16174686381)) (node (lf 66526426865737) (lf 7305703363693911605260) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 999910174930747466) (lf 3211529) (lf 3211529))) (node (node (lf 981871590655615122) (lf 8412724189696705167388) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341883) (lf 139653412798566) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 972858890352525332) (lf 6913040483) (lf 6913040483)) (lf 3359031)) (node (node (lf 6644097059) (lf 9150638997438796218412) (lf 6644097059) (lf 6644097059)) (node (lf 1468229558448218178) (lf 630578721601978376) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 13282196226605860028488) (lf 7969849211738563002400) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178857))) (node (node (node (lf 145136608681988) (lf 139650057355316) (lf 145136608681988) (lf 145136608681988)) (node (lf 26941055131661) (lf 9150593969139103825978) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174932173) (lf 5682263784414951669772) (lf 16174932173) (lf 16174932173)) (node (lf 8523800679) (lf 972881985465417790) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 7527046286976412385308) (lf 14161191059) (lf 14161191059)) (node (lf 837768498751226002) (lf 9371972922318135263308) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1117015867454554312) (lf 8191246158425383026700) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178773)) (node (node (lf 10537361557) (lf 9372062967922403770396) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 9150612004428334268512) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 972878684648833046) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 7822338320538517733428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 7969687068957837836296) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929895) (lf 765702103586127908) (lf 62129856929895) (lf 62129856929895)) (lf 3482023))) (node (node (node (lf 9887797121271134789636) (lf 139651399532616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 792728653582860428) (lf 116561655005256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080977173958426768) (lf 6051207673089068548108) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 136905708208312) (lf 7969876249829001691198) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 117108525670547) (lf 8633886960198017777692) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228177943) (lf 8486529211176512684116) (lf 4228177943) (lf 4228177943)) (node (lf 1826911) (lf 693635713455046676) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 6375596055) (lf 112161729380396) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 9150666049822886068324) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 7231844337501482516506) (lf 61029942616135) (lf 61029942616135)) (lf 3342667)) (node (node (lf 56628003266595) (lf 125356405981236) (lf 56628003266595) (lf 56628003266595)) (node (lf 50033081294923) (lf 7305658325498614562824) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735783) (lf 909828290939273254) (lf 140203907735783) (lf 140203907735783)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (node (lf 101166211170440) (lf 8855473082258443518004) (lf 101166211170440) (lf 101166211170440)) (node (lf 182524098199620) (lf 972878683709308936) (lf 182524098199620) (lf 182524098199620)) (node (lf 202317723713640) (lf 792726999885283370) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1695903) (lf 1884262) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 8855464086054305038408) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 720652913172807692) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227907) (lf 972885278631592004) (lf 3227907) (lf 3227907))) (node (node (lf 10404369013426501156891) (lf 9150539909450900865052) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105015911211163) (lf 125359358771296) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 7231979442191768993812) (lf 53332690018337) (lf 53332690018337)) (lf 3391789)) (node (node (lf 123705863954589) (lf 139649520484396) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 130849736343656) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498697) (lf 828753601639006240) (lf 57731273498697) (lf 57731273498697)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 139649520484396) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 8265096210403906191418) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695947) (lf 7969885227341442498568) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 7453340386469849055280) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 136354743648356) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 9371900864724097204300) (lf 1466419) (lf 1466419)) (node (lf 1549304248956297300) (lf 891813890684928012) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3326217) (lf 1071978764487688286) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 8634103132980131954716) (lf 1286173) (lf 1286173)) (node (lf 140200551866527) (lf 139654083887216) (lf 140200551866527) (lf 140200551866527)) (node (lf 6913024067) (lf 7010456384819777716246) (lf 6913024067) (lf 6913024067)) (lf 3359035)) (node (node (lf 15235063971) (lf 8412553066105004310580) (lf 15235063971) (lf 15235063971)) (node (lf 113263121064130) (lf 7010429355525432049672) (lf 113263121064130) (lf 113263121064130)) (node (lf 1630363545429098538) (lf 7453367399271520305184) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359083))) (node (node (node (lf 145140366835721) (lf 125356808634426) (lf 145140366835721) (lf 145140366835721)) (node (lf 1351104630041640972) (lf 9371972912422530613306) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101173961) (lf 6272559594774731063308) (lf 15101173961) (lf 15101173961)) (node (lf 16712130791) (lf 972885284000301124) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 8486276978811053899804) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 9372062994310682837068) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224275530) (lf 999876090070286348) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162391)) (node (node (lf 10805813389) (lf 8486313016404165951532) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 9371981940512506298464) (lf 13356277955) (lf 13356277955)) (node (lf 13134604255219359170596) (lf 8191210135125922136086) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3342661)) (node (node (lf 15369281699) (lf 8486421107193269551156) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 7010483398720960593928) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324303) (lf 855785095276511268) (lf 69826438324303) (lf 69826438324303)) (lf 3375481))) (node (node (node (lf 774704907479523460) (lf 125358016593996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228259887) (lf 8634031099575349706824) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 7969669056758351577100) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7969885257028256448574) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283269) (lf 8412553052910864777244) (lf 117110136283269) (lf 117110136283269)) (node (lf 1396180759026647062) (lf 9371972926716181774420) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 12913288357932668928030) (lf 7231844334202947633172) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244321)) (node (node (lf 12819112095) (lf 8633995055385167888428) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115943860034904130) (lf 9150639029324633423974) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108203214782563847118798886) (lf 828753601236353050) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375445)) (node (node (lf 15503515811) (lf 136351522422836) (lf 15503515811) (lf 15503515811)) (node (lf 12175328519692063694914) (lf 8781397851398063046664) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140203907735727) (lf 1071957877524906022) (lf 140203907735727) (lf 140203907735727)) (lf 3359103)))) (node (node (node (node (lf 106663500726404) (lf 136349911810076) (lf 106663500726404) (lf 106663500726404)) (node (lf 25841543503907) (lf 9150666023434607001652) (lf 25841543503907) (lf 25841543503907)) (node (lf 13758980293) (lf 7305766411889671651336) (lf 13758980293) (lf 13758980293)) (node (lf 16175194289) (lf 1071957877793341482) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140957193) (lf 2080894) (lf 1140957193) (lf 1140957193)) (node (lf 3288702993) (lf 9150620998433449492552) (lf 3288702993) (lf 3288702993)) (node (lf 119311307415701) (lf 828753600296828940) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 909835983359918150) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 125354795368476) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532061) (lf 126459138850916) (lf 1532061) (lf 1532061)) (node (lf 1585320401457315872) (lf 8781505944386189901844) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244337)) (node (node (lf 123156108132508) (lf 8486529189186280128556) (lf 123156108132508) (lf 123156108132508)) (node (lf 8412634141899923931268) (lf 5903588682303826657288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 7305703374689027883040) (lf 66528037642341) (lf 66528037642341)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 1474612) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 9371900854828492554298) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 7969903241739952013320) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 7305793455477668479024) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 136353133035596) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930389) (lf 7453340366678639755276) (lf 136904298930389) (lf 136904298930389)) (lf 3260685)) (node (node (lf 18143888187405) (lf 8634112140179386712092) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196232862) (lf 8855473103149164445786) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369789635) (lf 7305631311597431685142) (lf 15369789635) (lf 15369789635)) (lf 3522875)) (node (node (lf 12013887651) (lf 109963242962996) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250626) (lf 7010438362724686807048) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407411765419) (lf 8191246169420499304480) (lf 131407411765419) (lf 131407411765419)) (lf 3539307))) (node (node (node (lf 109960827576452) (lf 139650460008506) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292621) (lf 9150639005135377612858) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101173905) (lf 7231790286609372577804) (lf 15101173905) (lf 15101173905)) (node (lf 66528440295513) (lf 1071965575314260038) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29139004465171) (lf 9371720694350722990108) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170901) (lf 128657088397396) (lf 12148170901) (lf 12148170901)) (node (lf 122610245066907) (lf 7010438369321756573716) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)) (node (node (lf 2214846491) (lf 102266124582956) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 9372063005305799114848) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 7453376400973216923670) (lf 125909316706469) (lf 125909316706469)) (lf 3260743)) (node (node (lf 15369347237) (lf 116560312827956) (lf 15369347237) (lf 15369347237)) (node (lf 13490512009) (lf 7969714090555602108424) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332567834670) (lf 855774096133701668) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3473785))) (node (node (node (lf 918828892453707908) (lf 1736788) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 7010456379322219577356) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 7969903271426765963326) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954862087049461892) (lf 8412616103305648078876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576050203) (lf 9371981933915436531796) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 6272631656766815633428) (lf 123710025195679) (lf 123710025195679)) (lf 3309861)) (node (node (lf 14966579355) (lf 8265096202707324796972) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 9150666053121420951658) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941383) (lf 101165405372442) (lf 135805726941383) (lf 135805726941383)) (lf 3490133)) (node (node (lf 12416508069) (lf 9371927873127721943092) (lf 12416508069) (lf 12416508069)) (node (lf 129206375243971) (lf 7305676339897124077576) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485263) (lf 8781505954281794551846) (lf 140203773485263) (lf 140203773485263)) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 102265050841116) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 9371954894725486215220) (lf 12416589989) (lf 12416589989)) (node (lf 981897982156300482) (lf 7453277314084833198088) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9372026984762366017710) (lf 909818391173873702) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 647199) (lf 128657088397396) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 6125039685380314759180) (lf 1744981) (lf 1744981)) (node (lf 140204243271902) (lf 999903577860980798) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10604437650) (lf 9150503880653881835548) (lf 10604437650) (lf 10604437650)) (node (lf 12819325107) (lf 9372026969911710318676) (lf 12819325107) (lf 12819325107)) (node (lf 1144037465621479630) (lf 7010555462912068419604) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309863)) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 855771897982861344) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 882790196339834906) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342681))) (node (node (node (lf 4630585349) (lf 1409068) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702001000833058) (lf 8265042167208377647162) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1695823) (lf 8781505937789120135176) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 8191246174918057443370) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 128657893703776) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 9150666034429723279432) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 7305676342096147333132) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 8781650087062056714310) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 139648446742556) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 128658296356966) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 7453376399873705295892) (lf 15101272225) (lf 15101272225)) (lf 3473717)) (node (node (lf 2617548835) (lf 8855473077860397006892) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 7231754255613330292744) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282160193960349040712) (lf 101165808025632) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506533))) (node (node (node (lf 13221798021) (lf 128654940913716) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040845519) (lf 999873891047030792) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 8781541988576371720240) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8634103159368411021388) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 7453367388276404027404) (lf 136354476007636) (lf 136354476007636)) (lf 3260687)) (node (node (lf 88521223397517) (lf 9371999917527620468764) (lf 88521223397517) (lf 88521223397517)) (node (lf 21475344416) (lf 8486529217773582450784) (lf 21475344416) (lf 21475344416)) (node (lf 15772442819) (lf 6494019608349008805910) (lf 15772442819) (lf 15772442819)) (lf 3473729)) (node (node (lf 55528894275619) (lf 8855337974269622157364) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745223) (lf 5903651732698609958920) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207784521898) (lf 828753601907441700) (lf 129207784521898) (lf 129207784521898)) (lf 3375473))) (node (node (node (lf 9887652997286160605188) (lf 126457259802696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 97318390243469) (lf 112163608428616) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079569) (lf 666609717644263436) (lf 16175079569) (lf 16175079569)) (node (lf 136905775325369) (lf 122058139566174) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182836931262867980292) (lf 8264952078723155656732) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148056213) (lf 8855446078252865290324) (lf 12148056213) (lf 12148056213)) (node (lf 122060489179290) (lf 7231817312605183361044) (lf 122060489179290) (lf 122060489179290)) (lf 3293467)) (node (node (lf 4228112411) (lf 8855337969871575646252) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 8855491123045232099428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369535652) (lf 6125039693076896153626) (lf 15369535652) (lf 15369535652)) (lf 3244363)) (node (node (lf 8412526040113556504708) (lf 9150539922645040398388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270217) (lf 828753600028393480) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735787) (lf 855785095410728998) (lf 140203907735787) (lf 140203907735787)) (lf 3375485)))) (node (node (node (node (lf 1161964990027153412) (lf 1277980) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 828759099600830600) (lf 9150611980239078457396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1053962173398212802) (lf 8781442887394336833544) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9372022478413690945710) (lf 8781650069469870669862) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433745) (lf 1785946) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 9371954905720602493000) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623812) (lf 7305631306099873546252) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162371) (lf 8191246189211708604484) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 8486457122796149047324) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824091) (lf 128657491050586) (lf 12550824091) (lf 12550824091)) (node (lf 1144037465621381278) (lf 972878684514615316) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244331)) (node (node (lf 6509830173) (lf 128654404042796) (lf 6509830173) (lf 6509830173)) (node (lf 125907571875973) (lf 999903578733396030) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 6125057710773940551712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162463))) (node (node (node (lf 2483200005) (lf 126455380754476) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664867) (lf 112162668904506) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 8191237149027105013768) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 855785096081817648) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 126459138850916) (lf 1187981) (lf 1187981)) (node (lf 132503030833297) (lf 8486457149184428113996) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769417) (lf 7453277316283856453644) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 1071967769371410506) (lf 3227913) (lf 3227913))) (node (node (lf 981886983952629915) (lf 8634085118581622439964) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1040447) (lf 131957099724906) (lf 1040447) (lf 1040447)) (node (lf 7181475939) (lf 999880488116797460) (lf 7181475939) (lf 7181475939)) (lf 3408183)) (node (node (lf 11208532131) (lf 9150666019036560490540) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850879559) (lf 5682263782215928414216) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1925227) (lf 8191210140623480274976) (lf 1925227) (lf 1925227)) (lf 3228009))) (node (node (node (lf 1188989885118226436) (lf 116560715481146) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 24741897609229) (lf 9371954898024021098554) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101190345) (lf 5903624713299868942348) (lf 15101190345) (lf 15101190345)) (node (lf 1040503) (lf 999903583229689918) (lf 1040503) (lf 1040503))) (node (node (lf 10403111059) (lf 7822194192156302082076) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8855473095452583051340) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 891789699013197836) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 10537361549) (lf 7527082324569524437036) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 9371972933313251541088) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 999900282413105174) (lf 57731139264549) (lf 57731139264549)) (lf 3178821)) (node (node (lf 10773348927598900822020) (lf 112162266251316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 693629116385280008) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574827) (lf 7010555471708161441828) (lf 69826572574827) (lf 69826572574827)) (lf 3359091))) (node (node (node (lf 112710479093893) (lf 116561923440716) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 8265096218100487585864) (lf 1433647) (lf 1433647)) (node (lf 1080987069697327248) (lf 6272568601973985820684) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 136905708208312) (lf 8191237178713918963774) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 117110136283283) (lf 8855247889082935050268) (lf 117110136283283) (lf 117110136283283)) (node (lf 7986470935) (lf 8634103163766457532500) (lf 7986470935) (lf 7986470935)) (node (lf 69825498701915) (lf 6125039689778361270292) (lf 69825498701915) (lf 69825498701915)) (lf 3522845)) (node (node (lf 6375858207) (lf 8265060173910305767468) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 9372026978707803340900) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 7305631313796454940698) (lf 61029942616103) (lf 61029942616103)) (lf 3375437)) (node (node (lf 6912598055) (lf 126455917625396) (lf 6912598055) (lf 6912598055)) (node (lf 58829979623499) (lf 7453232278088559411208) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 972878685722574886) (lf 132507192058063) (lf 132507192058063)) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (node (lf 101166882275464) (lf 9150620987438333214772) (lf 101166882275464) (lf 101166882275464)) (node (lf 182524098199564) (lf 101164197412872) (lf 182524098199564) (lf 182524098199564)) (node (lf 1657386792662138928) (lf 855785095679164458) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695919) (lf 1917034) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 9150611991234194735176) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 7010501415318493364236) (lf 119311307530437) (lf 119311307530437)) (node (lf 3252619) (lf 999906876395864132) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426501148690) (lf 9371900838335818137628) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556818520) (lf 7305766418486741418004) (lf 193520556818520) (lf 193520556818520)) (lf 3457325)) (node (node (lf 123705863938193) (lf 9150566939844758159404) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182341) (lf 5460866824533992112136) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 747685506053357600) (lf 66528037642343) (lf 66528037642343)) (lf 3342687))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 8412670162993851039802) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695943) (lf 8191246156226359771144) (lf 1695943) (lf 1695943)) (node (lf 1859763) (lf 7969849220534656024624) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 139653278580836) (lf 11879587985) (lf 11879587985)) (node (lf 434227) (lf 123158993305676) (lf 434227) (lf 434227)) (node (lf 1549304248486494280) (lf 972878683977744396) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3178765)) (node (node (lf 18143888236565) (lf 8855464061865049227292) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 139654620758136) (lf 105015844126878) (lf 105015844126878)) (node (lf 6913024035) (lf 8191048005539336503318) (lf 6913024035) (lf 6913024035)) (lf 3391803)) (node (node (lf 11476983971) (lf 9150422829054728552500) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278210) (lf 7453151213295266594824) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1630361895557480490) (lf 8191237162221244547104) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391851))) (node (node (node (lf 9731907717) (lf 128655343566906) (lf 9731907717) (lf 9731907717)) (node (lf 1351106279510409228) (lf 8855473085556978401338) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16174915785) (lf 6493920523659648335884) (lf 16174915785) (lf 16174915785)) (node (lf 17114783975) (lf 972886383511928902) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 8633850931400998748188) (lf 14161240211) (lf 14161240211)) (node (lf 12416622771) (lf 123159530176596) (lf 12416622771) (lf 12416622771)) (node (lf 1558297154224275482) (lf 5682272796012252938260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211543)) (node (node (lf 10537312397) (lf 8633886968994110799916) (lf 10537312397) (lf 10537312397)) (node (lf 13624713411) (lf 9150639026026098540640) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 855766399552307222) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162439)) (node (node (lf 125905692565667) (lf 8633995059783214399540) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 7231844327605877866504) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324271) (lf 101166076461092) (lf 69826438324271) (lf 69826438324271)) (lf 3408249))) (node (node (node (lf 918820095555379332) (lf 126457528238156) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449485359) (lf 8855392028460266979400) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 675616916899020812) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 8191246185913173721150) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 810733704834072708) (lf 9371783744745506291740) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622837) (lf 8634112170965712289876) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357382577569822) (lf 7305631310497920057364) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277089)) (node (node (lf 14966595743) (lf 9150503889449974857772) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 9150666050922397696102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 747682207518474266) (lf 131407143526599) (lf 131407143526599)) (lf 3391829)) (node (node (lf 15503581351) (lf 139650057355316) (lf 15503581351) (lf 15503581351)) (node (lf 120410416455883) (lf 6494019600652427411464) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485287) (lf 7305766428382346068006) (lf 140203773485287) (lf 140203773485287)) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 9372026952319524274228) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 7453340364479616499720) (lf 13758980237) (lf 13758980237)) (node (lf 16175186096) (lf 7969849217236121141290) (lf 16175186096) (lf 16175186096))) (node (node (lf 2214731789) (lf 125358956118106) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 9371981927318366765128) (lf 7583703085) (lf 7583703085)) (node (lf 118761551708356) (lf 7010510422517748121612) (lf 118761551708356) (lf 118761551708356)) (node (lf 3416479) (lf 8781560015069509140550) (lf 3416479) (lf 3416479))) (node (node (lf 120407060603027) (lf 126454307012636) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482925) (lf 128658162139236) (lf 1482925) (lf 1482925)) (node (lf 193520556769312) (lf 7305793440084505690132) (lf 193520556769312) (lf 193520556769312)) (lf 3309873)) (node (node (lf 1008894837821505680) (lf 8855464070661142249516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670170696942895236) (lf 6051162634893771505672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 792721502327144480) (lf 62129454227529) (lf 62129454227529)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 119858847760436) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654370) (lf 123157785346106) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 8191264170624869285896) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 882802290967740464) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 131957099724906) (lf 1543675923) (lf 1543675923)) (node (lf 483379) (lf 139651667968076) (lf 483379) (lf 483379)) (node (lf 136903762026697) (lf 7969849200743446724620) (lf 136903762026697) (lf 136903762026697)) (lf 3293453)) (node (node (lf 1279039888305635348) (lf 8855473069064303984668) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 139650795946142) (lf 9150639022727563657306) (lf 139650795946142) (lf 139650795946142)) (node (lf 15369789603) (lf 720658410730946582) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 15235113123) (lf 8043681235024925491252) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 7305586267904576503816) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 891800694129475616) (lf 129207851638955) (lf 129207851638955)) (lf 3162479))) (node (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 9371999934020294885434) (lf 11611234469) (lf 11611234469)) (node (lf 16174915729) (lf 7305577262904345001996) (lf 16174915729) (lf 16174915729)) (node (lf 13872496543863466164312) (lf 972888582535184458) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801122323) (lf 7379508363183486566428) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 131955623329876) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 7969669061156398088212) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 2214846487) (lf 9150422824656682041388) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 8634112179761805312100) (lf 14161600707) (lf 14161600707)) (node (lf 15369781444) (lf 8191246163922941165590) (lf 15369781444) (lf 15369781444)) (lf 3293511)) (node (node (lf 12148056197) (lf 8265096207105371308084) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125705) (lf 8191075019440519381000) (lf 119310502125705) (lf 119310502125705)) (node (lf 110620845065368920025317422) (lf 972867686445547556) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506553))) (node (node (node (lf 253969) (lf 119860995244116) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 7231817308207136849932) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388959) (lf 909831585313407038) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7822230220957683957892) (lf 8633977032190565351452) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629418) (lf 8855491114249139077204) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202833862863) (lf 6493992585651732906004) (lf 140202833862863) (lf 140202833862863)) (lf 3162407)) (node (node (lf 12819095703) (lf 8412670155297269645356) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 9372063010803357253738) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 7969849208440028119066) (lf 135805726941351) (lf 135805726941351)) (lf 3539285)) (node (node (lf 11208532105) (lf 8412724202890844700724) (lf 11208532105) (lf 11208532105)) (node (lf 129207314784459) (lf 7453250292487068925960) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485231) (lf 882796793409601574) (lf 140203773485231) (lf 140203773485231)) (lf 3506559))))) (node (node (node (node (node (lf 286739) (lf 109961632350236) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 8486529193584326639668) (lf 11879620745) (lf 11879620745)) (node (lf 1053955576194228418) (lf 7969786148149640167432) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8855513644349823500462) (lf 8781559997477323096102) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647215) (lf 131955623329876) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 139651399532616) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 828750301761896460) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204243271870) (lf 1071961172301643838) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1237138) (lf 9371864809538799108124) (lf 1237138) (lf 1237138)) (node (lf 12819325099) (lf 9372062998708729348180) (lf 12819325099) (lf 12819325099)) (node (lf 1008928926708908190) (lf 855785094202769428) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326247)) (node (node (lf 2214846493) (lf 9371900847131911159852) (lf 2214846493) (lf 2214846493)) (node (lf 125907840344261) (lf 101166210785318) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 7969885237237047148570) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 119858310889516) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783114616866) (lf 8855337977568157040698) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 5302214727) (lf 7305793433487435923464) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 891806191687614506) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 131956428636256) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 9372026963314640552008) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332425) (lf 765688909446594572) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 1071965570348154950) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 8412697168098940895260) (lf 120409073868947) (lf 120409073868947)) (node (lf 516155) (lf 131956831289446) (lf 516155) (lf 516155)) (node (lf 123709958062240) (lf 891794097059708948) (lf 123709958062240) (lf 123709958062240)) (lf 3506485)) (node (node (lf 2885984291) (lf 9150620983040286703660) (lf 2885984291) (lf 2885984291)) (node (lf 1468216364308684866) (lf 7305541231908302716936) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 13282196222757368004680) (lf 7231979448788838760480) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 131953475846196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (node (lf 13893214409) (lf 1071931485487693832) (lf 13893214409) (lf 13893214409)) (node (lf 8121147495) (lf 882809992917844030) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 139654620758136) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 8855464088253328293964) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204616) (lf 882782499758440460) (lf 136354006204616) (lf 136354006204616)) (lf 3293455)) (node (node (lf 10805813403) (lf 9150666010240467468316) (lf 10805813403) (lf 10805813403)) (node (lf 175926021586976) (lf 8634103170363527299168) (lf 175926021586976) (lf 175926021586976)) (node (lf 15772442787) (lf 855785094336987158) (lf 15772442787) (lf 15772442787)) (lf 3506497)) (node (node (lf 55528894341157) (lf 9150485879449511854132) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 7231817306008113594376) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 7010528450110397169700) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408241))) (node (node (node (lf 9887797112474236461060) (lf 131954818023496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879686285) (lf 8412634141893413404744) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069697327304) (lf 8781316788803793485836) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16712122584) (lf 130854232637544) (lf 16712122584) (lf 16712122584))) (node (node (lf 10182981046450943836164) (lf 8412526031313100505116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 828761849185206420) (lf 9150593983432754987092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 120410617757850) (lf 7305604288900155785236) (lf 120410617757850) (lf 120410617757850)) (lf 3326235)) (node (node (lf 6375596059) (lf 9150485875051465343020) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 9150639028225121796196) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 828750302701420570) (lf 1892455) (lf 1892455)) (lf 3260747)) (node (node (lf 1368103) (lf 9371900851529957670964) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 7010510420318724866056) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090831) (lf 882806693175001126) (lf 132507192090831) (lf 132507192090831)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 119857237147676) (lf 1204357) (lf 1204357)) (node (lf 101166882275492) (lf 9371972909123995729972) (lf 101166882275492) (lf 101166882275492)) (node (lf 1679437) (lf 855785093397463048) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7010555475006696325162) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 1835104) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8486529204579442917448) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623764) (lf 7453205258689818394636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3187075) (lf 891820485338775620) (lf 3187075) (lf 3187075))) (node (node (lf 10404224882845128286226) (lf 8634031075386093895708) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550758555) (lf 131956025983066) (lf 12550758555) (lf 12550758555)) (node (lf 1144036915530023070) (lf 999900282278887444) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309867)) (node (node (lf 6509830161) (lf 131952938975276) (lf 6509830161) (lf 6509830161)) (node (lf 125908377247941) (lf 104461457227838) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 738678306798600224) (lf 62129454243941) (lf 62129454243941)) (lf 3211615))) (node (node (node (lf 4630683653) (lf 131952938975276) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 9150503897146556252218) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 882780300735184904) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 972878686393663536) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 128658162139236) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 8634031101774372962380) (lf 16174686353) (lf 16174686353)) (node (lf 12691900407449987481672) (lf 792710507210866700) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260681) (lf 999917871512141912) (lf 3260681) (lf 3260681))) (node (node (lf 981886983818403986) (lf 8855446047466539712540) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341883) (lf 136355146301546) (lf 8523341883) (lf 8523341883)) (node (lf 6778806339) (lf 1071938082557460500) (lf 6778806339) (lf 6778806339)) (lf 3424567)) (node (node (lf 11476967587) (lf 9372026947921477763116) (lf 11476967587) (lf 11476967587)) (node (lf 1468229558850871362) (lf 5903624711100845686792) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 61030076604459) (lf 855771897110446112) (lf 61030076604459) (lf 61030076604459)) (lf 3309929))) (node (node (node (lf 1188989885118226436) (lf 1523770) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 26941055082509) (lf 8855464078357723643962) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174932169) (lf 6051198665889813790732) (lf 16174932169) (lf 16174932169)) (node (lf 974951) (lf 104465953521726) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703204) (lf 9150621000632472748108) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905995) (lf 8191264172823892541452) (lf 52232909905995) (lf 52232909905995)) (lf 3227925)) (node (node (lf 88521223348365) (lf 7822230229749414133804) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8634112177562782056544) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 101165136936982) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)) (node (node (lf 11611185315) (lf 8265060178308352278580) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 6272613635771236352008) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574823) (lf 7305703376888051138596) (lf 69826572574823) (lf 69826572574823)) (lf 3424627))) (node (node (node (lf 112711552835717) (lf 1671244) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 8412670170690432434248) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069697294480) (lf 6493929530858903093260) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16711876792) (lf 882809987549134910) (lf 16711876792) (lf 16711876792))) (node (node (lf 117108525670533) (lf 9150395794262824747036) (lf 117108525670533) (lf 117108525670533)) (node (lf 1396180759832051750) (lf 8855464092651374805076) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 12913153249393756454942) (lf 828750302298767380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178785)) (node (node (lf 10805829787) (lf 8412634126500250615852) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 9372063007504822370404) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 7969714100451206758426) (lf 57731273252903) (lf 57731273252903)) (lf 3457357)) (node (node (lf 1324114368627269666) (lf 128654940913716) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12175256455500821782594) (lf 7969741112153366380552) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132507192058031) (lf 999900283486847014) (lf 132507192058031) (lf 132507192058031)) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 128653330300956) (lf 1597587) (lf 1597587)) (node (lf 101166882259080) (lf 9150639001836842729524) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495237412451287052) (lf 1071957875511640072) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723713584) (lf 972878685991010346) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 113261375897744) (lf 1966192) (lf 113261375897744) (lf 113261375897744)) (node (lf 1450033) (lf 8634112164368642523208) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 7305649320498383061004) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260675) (lf 7969903275824812474438) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769747) (lf 119857237147676) (lf 87421711769747) (lf 87421711769747)) (node (lf 1532085) (lf 131956428636256) (lf 1532085) (lf 1532085)) (node (lf 1585320401457315872) (lf 7969849205141493235732) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178801)) (node (node (lf 88521290514576) (lf 8412724198492798189612) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172896167502018) (lf 5534653800828964536328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243913) (lf 765699904562872352) (lf 62129454243913) (lf 62129454243913)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 112162266251316) (lf 11074084997) (lf 11074084997)) (node (lf 129204361715875) (lf 8855392020763685584954) (lf 129204361715875) (lf 129204361715875)) (node (lf 1827023) (lf 891787499989942280) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 8191210149419573297200) (lf 1728691) (lf 1728691))) (node (node (lf 1319057) (lf 131956831289446) (lf 1319057) (lf 1319057)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248956297288) (lf 1071957875780075532) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3195149)) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 9150593986731289870426) (lf 139650796044462) (lf 139650796044462)) (node (lf 15504023779) (lf 6493974572352735019030) (lf 15504023779) (lf 15504023779)) (lf 3440955)) (node (node (lf 12013854883) (lf 7527172400960118521908) (lf 12013854883) (lf 12013854883)) (node (lf 126457260597442) (lf 666607518621007880) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407411962059) (lf 882793494874718240) (lf 131407411962059) (lf 131407411962059)) (lf 3441003))) (node (node (node (lf 13490004101) (lf 131953878499386) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292645) (lf 9150620990736868098106) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758963857) (lf 828743704692031500) (lf 13758963857) (lf 13758963857)) (node (lf 139654621749478) (lf 999907981276201030) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 7748434236364146507923) (lf 8855211860285916020764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 125358553464916) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 5903633724897170210836) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927)) (node (node (lf 720662262378037388) (lf 9150395803058917769260) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 9371999954911015813216) (lf 14161584323) (lf 14161584323)) (node (lf 13134604253569890156580) (lf 8191237156723686408214) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211591)) (node (node (lf 125906229436579) (lf 9150503893848021368884) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 7305631303900850290696) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291535) (lf 7969849213937586257956) (lf 69826438291535) (lf 69826438291535)) (lf 3424633))) (node (node (node (lf 918828891648401540) (lf 136353133035596) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154468903) (lf 9150539933640156676168) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 6125012663782550487052) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640414) (lf 891817186803892286) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954848892909928580) (lf 109961632350236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513972) (lf 8855473099850629562452) (lf 16644513972) (lf 16644513972)) (node (lf 123710025195727) (lf 7969714097152671875092) (lf 123710025195727) (lf 123710025195727)) (lf 3195173)) (node (node (lf 10671579287) (lf 9371864818334892130348) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 9372026979807314968678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526567) (lf 7010555466210603302938) (lf 131407143526567) (lf 131407143526567)) (lf 3424597)) (node (node (lf 126455515504802) (lf 8634058110177997701172) (lf 126455515504802) (lf 126455515504802)) (node (lf 129206509478091) (lf 7010528434717234380808) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 7969849215037097885734) (lf 131407411994831) (lf 131407411994831)) (lf 3408255)))) (node (node (node (node (lf 872488965) (lf 98967589650476) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 9372062981116543303732) (lf 32438613270563) (lf 32438613270563)) (node (lf 112713566560397) (lf 7969849198544423469064) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 8191210146121038413866) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 131956025983066) (lf 3288473613) (lf 3288473613)) (node (lf 7583703057) (lf 8855491107652069310536) (lf 7583703057) (lf 7583703057)) (node (lf 118761551708308) (lf 7453232280287582666764) (lf 118761551708308) (lf 118761551708308)) (node (lf 3449251) (lf 8191327255104513048646) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 128653330300956) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482909) (lf 131956697071716) (lf 1482909) (lf 1482909)) (node (lf 15101321433) (lf 7453367392674450538516) (lf 15101321433) (lf 15101321433)) (lf 3375413)) (node (node (lf 123156108132496) (lf 9150611975841031946284) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172895966150788) (lf 6272523563778688778248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 855785095008075808) (lf 66527500738633) (lf 66527500738633)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438178) (lf 125356808634426) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714443) (lf 909801898499457032) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 7969885249331675054128) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 8412724216084984234060) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930377) (lf 8191210129628363997196) (lf 136904298930377) (lf 136904298930377)) (lf 3162383)) (node (node (lf 1279039888305635340) (lf 9150620974244193681436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019321196232862) (lf 9150666044325327929434) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772475619) (lf 6272631657866327261206) (lf 15772475619) (lf 15772475619)) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 8265042163909842763828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 7453160220494521352200) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857656139978) (lf 909815092638990368) (lf 130857656139978) (lf 130857656139978)) (lf 3285391))) (node (node (node (lf 42334217707533) (lf 1638472) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 9150666026733141884986) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079625) (lf 7453151215494289850380) (lf 16175079625) (lf 16175079625)) (node (lf 1693419988264583272) (lf 999917876880851032) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465157) (lf 7527082315773431414812) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416622757) (lf 136353669906516) (lf 12416622757) (lf 12416622757)) (node (lf 120410684874907) (lf 6125012668180596998164) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 4228128799) (lf 9371783753541599313964) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 8855473108646722584676) (lf 15235342531) (lf 15235342531)) (node (lf 15369781412) (lf 891795196571336726) (lf 15369781412) (lf 15369781412)) (lf 3342663)) (node (node (lf 15369412773) (lf 8412670159695316156468) (lf 15369412773) (lf 15369412773)) (node (lf 14564270277) (lf 720650714149552136) (lf 14564270277) (lf 14564270277)) (node (lf 110621361578709332567638062) (lf 828755801064947750) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3539321))) (node (node (node (lf 385041) (lf 123159530176596) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 7305604284502109274124) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 8191327250706466537534) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954862087519248516) (lf 8412634117704157593628) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371814629402) (lf 9150639019429028773972) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862815) (lf 828753600833699860) (lf 140202833862815) (lf 140202833862815)) (lf 3211559)) (node (node (lf 14966579351) (lf 8486457131592242069548) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 9372063014101892137072) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 8191210137324945391642) (lf 131407143297191) (lf 131407143297191)) (lf 3178841)) (node (node (lf 12416589991) (lf 8486511179185817124916) (lf 12416589991) (lf 12416589991)) (node (lf 129206509461699) (lf 765686710423339016) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773452495) (lf 7453376409769309945894) (lf 140203773452495) (lf 140203773452495)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p33305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c76b502182e21c0a80fc0bf026a043a80ec5450035406e06281068e2b1f2c38a501982e2042277fc5231dfd1b4e3f086d30201405e292819aa02b148c0cd501382ea143a808c1750a19403e2f2868aa01b02dc235500b8c5e1a223b5c73d0ed51b763f086dca013027c127802900c9401e1118988a00b005c1cf500382f63fda800c017001e0f841ce4fff818e006a081c17102053ff60b880969dcb00e477246c5851e1832044c6c501113fee05c8ff9886a025a7fbc0b91feb10dc04b47058e0a01a27f9c2a7012d3fc63aa86a89fdf1b7c3ab4fed8172025a7f5c0b90eb13fa63ab87638fc61d8a3acc283012d1afe04486bf0fc21aa402780031ed50ab615680968d87022435f86c30fc21f443548759009a00141d34fe7850a025a7f2c4370a1d3f8e00f80689fc3028c21382ec9fbf028c216856f05d93f7622e80968d931b24044469581121afc3f086a9009d0bb61e4869485d30bb41748ed69fb71afc0444f6b9ed607ba785c0411e153f66011804a9faf00947eac3cf00993f4e36b86e09efb00340448f7d0d211c3e3c9870e9fa302542374fcf82fe04123a8c7d10ea11d7e39e875e8e0b1c1404446c18d8202227bfc2fb01123dfc0874fcd813601940268fcb8d5a1ae27e4c2fb04493f1e0bc828706753ef631d8fbc9f8b0cac1a14fc38fee1cd63f487348d7b1c3c3c986bc9f3f02ac1328f9e8e871f5c3a14845908a3f0644280e1102d3efe32f87e78ce21f543f487e69f5b19047d64fbd8c8a197a3c4c7e90f111f5e3ec87d68d8f1b1c04447758fd21dd27ddc2b705a11cfe1a187338e7e1cca7dcc2b7059f19041674fb782f20cfa7dac5911da13ece15e832f05fd1b3636687e30d553ec621c80968dfb029c37e4fad856e3eb2384c7e10e111c063e887009f5f1bcc356c7d10d593eb61678f4905fd3eae3fa87329f1b02dc292819e9eab19041678f550cbd1c2e3858f8d05413ea601a8f1c8d6f1f8c35b4f659eca0a8276bc62b0ce23b5c3e64fa78fe619ea7d2c63b1eb13e8e763879c9f433c542a94f9f807a01ca7c4c1a91f2a089c37f88d38fc61c2a382c6bf0fc21ad237ec03300e51a6e46988e9038e24c2347c6fd0e0a1a3c34d86a90eba3e227cec6c301111a5604486bf0d861a3c34a86a90eb23e267c4804e9f3702241d486c31f331f443ac4f978e0a1e4c3ae4f95835207ba7c9c17d02113e461a883ae9f1f1adc7c6c7e30e313e2e21980968daf1f4436b471d8d361c727c4c00507513e1e3f086d29f0b012c3e4c0890f921aa2371c7bf0dc53e0e1e9839a9f031f8437e46df8fc61b7a3aac7e10ea93dfe36f8f7d8fc61b02377c6ef03213dee0618f7981121b0c34a86d702011c0e06281028db31b643df87029eef1b4c3f086a89eeb1bc47b9c7e30d993dc634d87049edf14b47b6c5b10d4f1a9c3d947b58fee1fa43da4f6b8e0a022434d86c69ed30a341204f67819a04c27b2c0890e2e1f263f086be8d431a843e44f638c960ce63f98678866f0ce404883369ec317ac3434731870a1272352c6a50e613d267a487329ebf06dc0dc86389ebb3d4c28a4f5b897a199a7acc7f31db93d5e32385990cb93b76322867a8d3b1a743f38edc9e733ce43994f558faa1c863f487209e9b02dc0ce45198ce214647a687e68fe71fcc353c6a70fcb1f943384f539e7e1e5a3a3c1b300351cfe353873e8d471e64351874706893d46326867a8eef1cfc395c7f50e551a7e3bb869f0fd71fac3384f4f8a2a1dd47a6c7e90f2d1c8e39183450d3e1d0a7a5c7f31e931fd438f4f4785a23c4e3388f130e453d160c68f43868a3d063a08f3f8d3a1f9c33846618c7619823e7c7cf0c553cf63ec87769e77194434347878fea1e1a79cc7f50fa53cde79986389e6b1f643914f33802a005c2a44f31837a0a3c11f4f2f851a08f2796c28b047d3cae31684718976199a233c467011e11c2794c64d065a0bba793c00f002e0e62777c1af04ba08f216ec2dd019203d2568c35b1ddd2b3e21d835b08192b3606280f4958f2b1c566858f0b362b3a566cad10b222b32563cac9158e16545614f25800609c4791c1ef05421bf43f087169e43022c04785069e3f11040bf85068333023c04981989e3b02bc02d4f1b8eb63c663df86d89e2f18f42ac8f158ce21e84789c7d90fd506ce0d881b30c713c4621d83b29e1f10f42064f0d8ca21412785c2e301e93c26333865307753c1e4d6831914bd3c1605b83e500b53c0e22280969e03032c2414eff886e3bf60ba85068cdb194c3364efb89da146277cc0af07c6016a3c6c7e10f19068606280f683370684045819a9def12fc3374ef58ca219aa779c43708dd3bc605a82b09ddf10ec2024eed83be1592771c3551dc53bae21a8ee987a614261a983b48a0b142404985049dcf10d41ed83b49dcb02cc1f0805a9dc7106c770c43308093b7e21a83db0765078e33883430fce1fa43a041d783c6075c00d4edd8c7619c276dc3ed09a63b6633887871daf1fd43f24ed5851e0902769c1b504793b4631d865f0aa61f543cfc7e90f3d09461288ecf8ce21c543e587ec89af0fb426b4ecd8afe3ada765c44d08c2025a764c7d31d8f1fd43f94ec581aa04aa761c63b0c921982760c47b1d7f11f400d4ebd8c76198431182ce9d770a7430c4eb9857a0c9c17e4eb7836a0a2c0fb4eb5853a094232ec63b0cb9) (ReplayFast.packedGroup 6 0x16ca8c2c6a10fb543fe87f8ec2a30712dc8c0c7850d6545fe86583aca2fb0924112517b89a20fba8bbc24b22ed45e602080faa2ef019435e8224a2eb15fc0fb517382c6030c0875049805e41228b8c28d012d45be2e08acea2db122c25846cd879a122c366804ca2d702f40618c4a8d9b1b340734fd382c6043c7e98100a2d3092c1505167808a006a8b2c1a7049a08928b1c26f034e09241135161885e15ac1d44f8f9f1e0a828afc17722bb03340825145887645128adc17906260a3419a50df80c6106486f8140a2b302ac03b5157865e3b267618ec90cf545562958552a2a71e643fe40ff818e04a207cc0ff001e03e28a8c5cd0cf1453e1c3855ca29b18cc2ae514b88f212728a4c28f1ddd451e25d912ca28b0d6c1da51438dda05028a0c63f0d3144fe31f869f091d44f634f84928743190434c4397872e004c1d0513b815a01da89cc355073144de33391358c5a157a899c2b522631ca4167512f8ede1052896c479093d1f463e884168d3b1a743ea9110a2571dd43cf85510c4a1232894c4790941449e1c484a2a1f7191487d5125856a0cb417851238d321ee42da51218c66157c2ae804506ae0e6288fc1d3003544761c78562a2371cdc79a8fbaa23314e42df511787fa13823b6c7b30ed944561b3849ca22714f400d51118c8a1982887c7d7091e1884330510d8c3e1542885c0ef0941442629e853b0035441e3e88414a20b11e427051038c5e1382156c2a5055944062f98096a1ff1d0c1a250fd832a064c04b50fb894a198287cc389093943de1928344a1eb08cc2e050f38dda19c2878c5390abd43be3f3865c86070adc18150ed835e08fa875c7d70f6d43a632190e78fce1982872c18d027d438e21b90e188ca025a7dbc28d06263eda86fc76f0dd143767cc8f9ca1b702a404b4d7f86a60f541d94d53807e01d269acd3502c6354a69acd351a6605ac6bf4d3582d205940b68d349aa7059c0b28d52a1b31adc3ab50d186a20f248664c0da1a230041408c0ca1af05d405b8ff4a1ab04ec0324fd5804a028c7ea50d38a7e16fa868c27504e63092867c025078643361d490cb9fe20132864d0c917b2026c64750c9814202745d450c7806601d2862c2890c36430e21c86068207033408150c189b63b12826c08f011a413429f8608a0f3019483c8190a17f034c1608128a17b18e40d9801b0a76079285dc0c702de050c09450b9825204b406a84e08e1709240d3870aa16f025423550b582e6067a80ec547203942ce2668506a16310dc28645758aea15ec31c50af8a9218e2856c28705610d7e1af835d0c713dfe13c8f7e8df71bec00650ab8fd20e62854c00f0209429e1ec83b8a14b17c434250a38c5a19a2850c1730669427e291819ea13b3f2c033509b8bf61a12377cf870ddd426629c855ca12f17942e150958122065a849c61b0561424604d801f0095423e13d8f9ca11b0254234508b899a0452844c1810669421e17d8165021d42160b98196a1070a1c0c08ff69e07060478150818c16182429f85c4a0ff0d341d3507d8bce025a812c17d204941ee0c8806720f31adc37850778fd20e72834c44520d141d6138856d0c221772781c2951e0541ce22083b8a0e314e42e2506f8d9e1ae2836cfaf032141ae1a98441076541a6341904ca0cf1b740885065856e0bf2829c43520a5418e7dc8f4905f94186046808b0669417e21a83b2a0bb0b3c39087410685416e08090599e321a5a82bc43508d141567d587e4a0a70d4c1d9505180320e6a791c2710ada1844791504f8f361bba826c2950c15412e00a81e4a093122c073504782023f4c08850458302141a81cd0390669410e78982ce84573e5c11550418da6014a81fc6830a1d40f60d981e4a0771a0c19d5039852a1a1281bc435077540d604a8334a067058c0618100a06314ac768502f852a40b622180968e1709bc3858226a05700f4054826902a601ca7efc683052a0cf27edcf150aad3e5e17c83349f2302b421080769f1300ec3fac0ad00e51fc617787ef9e7e1cb23f6c74906891fa61ac83570c711b4e36986a88fc7072437c870c8fc302dc23447d988261f463b887cc8f9f3e5c1d447cb84e23f7a3e1c4291f211f060ae81008f7f09dc7c445558c7a15522abc63d0aad0b4632082d085a7190416944938c7e124a248c63f0921123e31f848e8cbf18ec32f46638c76198a246c63f0919156631e85588aa318f42a845538c7a154a3dec7d90f9d1ea63ec87a88e5f1f6439747a18fb21e82389c7e90e251a4e3e886928f5b1f443d647818fa21e0237cc7d10df11b3e3e886ce8f371f847ed468d8fc21a323b0c7e10f791d2e3f087608e931d2c3a4473b8e961cea394c74b0e511bb63a586ec8f331e6c3cc477b8f361dea3b8c79b0ee11bae3cd86ea8f731f2c3dc476f8f961dba3d1c7cb0f4518ae3fa862a8f671fd43d9473d8e7a1f0a3d8c73d0f611e5639e87948f0b1cf43c247538e7a1d4a3c9c7930f811ebe3c987ae8df71e4c37d47918f7e1e423c1c7bf0f051bd63df86f48d231f8c348474f8fc61d3a37bc7e30ded19c63f886708f9b1fbc33846998fda19c2315c7cd0c55003634c800c8d2f1a5c00646938d260032348c69100191a36346800ca03f056c80f4fbb8c823eea814c6531eb50b7602082dca04f194c3334f1186b63c4277cc0391df1409614a8fb0a047)) (q (ReplayFast.packedGroup 6 0x19aa966c49d259718bc33352c9862a0c647985185879a0f1c6fe8eeb1c0543ae87586609adf18d42c446198c3246143314c918146000a1d5c34d07551a3e05680788007000c3474c8186e2464a551c37108312a6e6408c911add2a5e2ce85970b422d8254aca95153a172c5514a958b9e173454b49c18a6e160a47dc9c114de038447d4a938b1e16742cd8a9a951f2a545498a8e89b7035426d52c787ca4902863c0a7218d068601a81a0a58b232c468837111994b0e4cb837112f54b0623c84e2a57f05ec07f52bd8c721fa495dc54300353cb60da8f2c8a1710f426e850aa57315141fd85bea56f05f419e4605835a07da301c603012a181295ac0c302c63df2911c6470a56488a959c2b51dad488e911865ea48b15c4922529582764a52958c14500e94abe23a848ca55b138c20652ab871e11a283dc02720f53d4e7a9851ca553178c2c352a789ba04aa952c3071ddd4a8e0ae80a51ef14a860528c0aa0db0574050802120d9320609d8135190107a601380bd02ba4a2c04e86b90d6a1a4c0f4879aa53f057494ec0bd02014a6e0b58100a533106c7719297a25a0e6294ac24f00c94a4e14e8348a52308142af528f890a130a946c15d014241b2945c13b013a019a944c0270272039a943c6cf0dc141ee09d907aa50b18bc24f506f804e027483752838c661282940c38f229a128293fc27104ee2fd2836d06d009549f61278068a4f7088c75c52798b9e0cb48d2477d8efa1ca416952778db61e542795275831a1472939c0a304e21e6c7bc86a90002012a613c3c50796309a938c3c5176d49a61e483c71a553a2e9348e8b07a23a3a934c3cd24d13a4e1e183c9078e3a4a8f0c1a91ed515668f085589f2b09dc7ca4c43863204a261bc14b01e930ce61b83bf185d30ae6198c2b0782310a937c271034a093c3828069074a1ae438081eea4db192467191dea4d717d43435269879e3a82933c5370abd162e78991de8b0f162c3168586a4cb007c7c25263878e3962837c13b20dd31fe63f8d6d0272323263fc13b026a31fa930c6450ced497e1fe85bea4bb06949254edd86563b72866c64521cd1f9e3f386629ef70d441f74baf82c63dea5d6c7d517371c841674b9997322ebc5ca813717592e665cc8b9b02722f125ccc13b026a2e62837c06720de039a001c00b0006433292dc74f0d55417615a905ca19f0d3486752598c360852706c0f7063e03ea700ceb31c1638042b58e0c9d673acc751856d1d493ace2b785711d65495e1968f5124ab0d0c929c7490ffd49461758dae8a373ee439387990a35493e8e78fbaa49b14dc2c445bd8b7616f42c1524b84e23daa347c68f03dd49261a683bf074d491e0d2924584fe07ba921c49d01f5490601980a700b548fe22183b4a47b024c047819ea2ef17dc29f85829f93107c3b4c35508091c3e05f81390221136e26d81308dcb0fc42ee87930ed11b8e17d824b0dc6043c000800722ed1b8e37286e30e1e1aec7e4800300c948ee2688114a2ef09bc8bb523986c618e291bc3550086006a91ac4dd15a148ce0688104a3bb47742ee5231872a01042b1522f829603fa916c43f0b6e0d8c203522b8f7216c2914c7b30e3d489e4208813244b038444052238faa1e7c2a852218ca2199a90fc5eb243b1954342521b897a1cc290cc36f242f14b42a851d38c42188c8e9521588f2148c29284e3217644b2909c17322e14846322865ca2570dbc89544898c4a12242ab51498a7241c48a485bea41f0ff4211520d8a6e15723d2c5930a56154420987710f4944e62af855d008a44e220cc0630d321dbc20c520b89da134a3cec52d0f3a1ecc2d852098b9614c42d8437d86fa0e3400d5005801e4012903c32d0689481601f807a9b9b19046e6520397ca379c1e18de8a263377c6f585af1be51e9e89887a6a40318ec25690e6a3ff193c2988ed69ec319547b051fd864a1a1a8fdc367084547e631f82bd065e46e28fbc6510cd147d63298668a3e73d4c28b51f19d8e19e28f7c63b21cd47b62f1861ca3d719848ddd1bb0fa947a60ef855e99c333bc670813718ad479e31d84a921cd479625c849ca3c7154c8f0c7a30e49477e15a82d0a3bb1e4c36351db8c7619c28a1d1430ce147661268249195137367898fb8992b32541258dcca3af14b42a9510f8c7612a43e687eb0ef6443a8eac3ed0b61335e23a848e99ab3354624813719ad474e24791d185a2473e394877ca39b1a6435086128e731ee439c51cb8d321e8c2a850d1884e43428e4c6a70b6546fe34c86178d42185a63dcc7b19e346fc6788139191131ee63d8d6899c71ca467151c7856e3d1a8e2c3271e85470e254918a8d3f1a7c24651c18c7643ba671c7df0cbd31ee671813b18f546fe09a813718b1324609c8c90a37b00fc03b51bb8c823cfa7b1c5d11ec546e611187e51f560bf28dbc1bb037a18e28dad13b23670c8403a4fe98a1a022c23643f3884e0d441d78fe907e546c605c846ca35f10ac1a88571075d46b6214879aa35709f40b68f9ca353027c0528b9aa34f02ac12d8076a34b192c33c51a3816a46860b98096a33f02d48cec175012d466e22183b884af0a0c12b9199835e08f28cbc173050e0cd28cac03700b52a662cf859b15312a4e2ca85990b222a4a8c9c52d0aad464675b8210a31f011483b518d8c76462e3f38ec2a3130a740f15187a1d6) (ReplayFast.packedGroup 6 0x4e341f488ff082e24e449b93b7086624c4483c4070ca60d8c2c185c926a923fe34c87b9271a0fa448288ff120e10cc7b793b7080e17244808363266d1f6631f83e911964b143ec48d18636258c46849a191fe25de0e38973856a0b3a4b1c963082e246a4b1c63f0fd61e84338872911fe071c55f939f0916464a468c31b119625c446848c991924ee41f488eb11be239c20bc3710c7e1f343f592eb0ee21e8420b824d190101869dc831900c2258c070863f07d226344b98063163a18fc969497392e62b124b7c3612471258e1f493b912a901869dc8060891f0704933406180c20c644b1896f01c2123c031914302164e2a247c63f0d321ee43e6877b0ce21ca41f48977276e2afc564848f158525de3388729159525be070863f0d321ee43e6877b0ce21ca41f4896f12e226844cf93b7091e266a4b8c63f273925be34c87b9271a0fa44b7897712ea3dbc9db85c912e2299e99b896d86c64b624b1c3e912c618fc33887290f9a1dc41f492c30c8a105431f86710e5203844b691eb05a612ac0e3845f14cd4b0e070841515972b2c55fc1c705a525b6070910f05a6071c55f4963a77e191431f8f3f0faa1f343bd86710e5203844b692c30c7e1f343bd86710e5247ac16884ab0c52124422f837112c54b0e4b78fbd05a60b442a793a092db4b0c887896ca58718fc3e6877b0ce21ca4070910f05a24b0c9d053bf8c7e26849ce897680c301849dcd34725b14ede29885d10b614e761b887d8a2cb3d144fe47e38cd207fc30e406186320fa49dc82f9276e4e741b8863f0f9a1fac7b787710f4209ec20b8c8100c601840d387e322c94e769db83e9271a18fc4ec939d1ede17242c3861d086602e42038fe706c2049427153b78c7e0fa49db53bd80c6441a9ddc10b21c94ee631f92eb276f1f344e889510ee210560318414a76b018c1295133a26619c29d9c4a50cdd25ce4b993b1838e4c2a9d7c43f012d4bf631784e2a5bf4bf411f49d580c64b7a4aac63f12aa28244ea83710fa3018c3e853ad807a01d29d5cf4513b94ea62e493a7852e18729d2c32d1e854e8e00980748e470cb439153a18c5212429cfc63f0ce21f3479f90e70e521dec3ea86210c8a198c75e848d0a9e24e29cec9d113a64e6e2e88f6e891f409c252848ea7330d8c2a45397a68e101a9cac481024e138a9c9c5910cbd4e461b89222a5db4bb4248538f865a2dba8e9c64123a6439a9c6c35b0876101a9c5c4e306c24b629c4ca0d25de285a3f6c7ed0ffd4e1e2e48f6ea70b14b47d04bad856a2eb29c1c41b0866127423d847908194e06219846ea6ff0634450537d80b608429bdcec1093a127c1aa937981d6006a4e2c59b0b3e27129bbc43308194d6e9ad801aa6eb12b44315373889610329b8c09306794dbe0c688169fff127424f83551ffd4db620d849ca6d7132424f4aa18b361674550536980264d6e1aa935aa6cf004c1aa9362a2170e4488553658c8a47aa88ac4a522294d8e2509361818e03d29afc63b0c7a2832937c09f24dd4d7619390fea6b703d4250535989522c4a22bc457012d3bee3cc8efaa6af1ecc3e253558c9a0cb433c5353802e004c07d535181c2471a832cf4920c9471e32091c6a41310fc1479208a68f0d8c9a352fd85064bf298fc1bd263d48261228019081943ae32390eb24112a062558a80951312a42558a88a69f12ac541534d870e48329a5c177019a04aa9a4c0b708dd1c8e39191dea68f0d542ae53458faa198a9a1c4a91d854d0629592b2a67f0e1c984533d831a129c7a94ed99db2482a99dc7c70c25408e23a852b056a408a99ad33515f94ce6261866ea66f194c2c153358b9e2bd2999c5cd0ba22bda998c0e110394cbe2568a6aa41711d4905532d8ca24292995cb5509da2cf23a1c3490e86197a1a3cf41068d4ca6048819e86070c0c7a48fb8a64f172c57d53258656290a991c1af0ac54c86252866aa21f0384887531f835e157a98ec63f1ea54c6e070858aa6333cd416853178c7618fc4f253158b9e4692989c16f012d4c4679f87d51f794c3e2cc8b44a61b0cac7d652119e7e1f5490850f3a1e64c02985cf1305a54c260ed8564a60f129c2548aa0a60b076c2af530381c21df63be8492a603063409e52ff894e26ea97ec28f0c394bee0da828b04894be61ec8586a5ef02340458245002a04a297ac6510d112a1625384a915094bce253885ea5e3130c333419d82de06727e1cfc30cf14bbe31e92ea891f123c976c62905a14bae2969122a28718fc0709142a5d30a3c30452e7894e12a44e352e58952212294ac18d1ea51b9621586e48dc709cc37151578c9a455a83cc09d20f13dfe0b28f7ea30b0f448c252238b22488a8ecc0a5252941ee04e907a992b476464a47a586da1e92964c0a103213fa621b8fe8a51318d4964527d817e4a22749c02924f93a2e7498e8aa477059c91d4a998b222a628d1c28723453f4e0618fd2a1ab009c86a4fcd803e3f32285c17b0a154a9e0bd92a6a517009c94551a9814646a2971c58f22a945d61499174a5c30cb47a84fdf83023f7a8dac0ad23693f8e04d8fe289b705ec26d52a5851a4a92860c17b21813cc62dc8f309da70a2c76952df9d9e094a96ec409080e11e41aa84a0a5b7047c27252d98866101a96bc445051e025a96ac4411afd0e8620a876f07414b4e1b887d0a5a3047c96052cf8c5e))) (q (q (ReplayFast.packedGroup 6 0x24cc4a28b7320462cf24a2c5d5121e3fcc90f89450c8e2c924a2c63f08aa2a24873493396ce2d1c88789329253282450b88df1421243e0308409121e01845d6490f8baa487c1f4890f0ca20c6c34285c9125218fc7b7863f26362aca494c6510d0a172432c921f0c7e0fa44a6490f925217547f9844b243e18fc1f4892d0b920c6c7b78ab301c2243c4b6492993d618fc1f48929270e17547f9892d94da1a2a494c44b1fe520fe78a92168ebb1e4c3ae45d580c2102403085d5107e0fa44a2831b0c7e24b476c8928928b0c6c4a249278a7a4c8a2eac83f00c20c645d6840907d23db418d85d50c7e24ac49c8ed9124d2806022839c93ef1744325867692ab11d434f483f80c22eb418c883f00c218fc4aa80e1163a4ec44c649558c7e0fa44fb8a1912aa11643f28a010f0e482a204c43308b2102241fc8d1107d410e0e393849fe701847b6483f80c23db431f83e9175a20fc4f54fb58c6218d42c14f6d886610225d6d34726ed2b2e15a864120852b168e88492891f1ebc3ae406180c2123c55f8aab0be60fd47ee4abf824a0ccc80584e2956718fc49885311ed92abe29586471f6925b65b0853112da477a555c68b0d0a18bc18484e294db0cc41998fdc939717244a6cf6f1299174e25489fe891f174c247831b1211174e2e9831900c24e541fc891f0836157431986350c5a078485e491f8aca157c1c991128ba7018422c85d29193489439145d3891e018418c83e90ba6232448f864112f6129481389cb14cf190453386990f461ee49db8aeb038e4e148c98455079629c2533c97d273625fa4e5c98115da26860e3913292f719044bd86710e5225dc94a8ae292f74a544bd491f93c6277c4ee863d031a3dbc2e889e1204e23ae2528f5291930c64030848f0ba6276c56d8641119225e434c87a311d62bc40e3938523260f2c22a8a7691d719043f587d70c8a197c22a932f15c6167c53648c98c824d9494a8ae68ba7279c580898715e62ba432081c7270a1a643d1919308aa29e41e59294891f23ac2e9831b1192249418d83e9123e18fc33886990e521ee49db891d091e25ca475c5d3063623244788061063623ac31f83e90d321ee49db88e908364832464c06108b223224a1c1c10abd240e0e0930a9193234403088c9272a174c22a863f07f20fa44818943140628043e686990ef61ee49db89ff24ce409c329920d094a0d9c1c9848d003611cc0d94943a5fe063498e49038c7e281499e89c891932324070806108aa443c8e988fd895629f2464c061272a174c22a863f07f2268446489bf095648442cc89ff24ce23560f0911e919319148f3469f8c7e1a7a2e9c9cb1206018418c85d312660c6c47588d51286071c464836f08aa23f2499c31b1265174e48180610632174c18d85d5900620040e3863f0d321e8c8c9836f08aa201a2e9c31b0c7e239c49c86710fca1d2439486a51d8e0ad4326832d240e4d5417882d1068617542e980bd2545275e5d68ec29397272c481806108b20c6c9cf84a91231272e481806108b218fc3f587d706364d0c47249a18c7e470c502490380c22344481497181c2477a49dcf3523bd243e8878b12920727bc1f489030c7e20fe7b78459107d241e31b8314907f18fc33887490b92187414b834903c6063441f49038c7e283c196845922c923361578ff2907f0cb45024415831a20fa1d0c367137e167c90b406186320fa4030921f06364ee41d08415119a243c486890b11c2071c29889730e4a1e8c3dc85530b6216442e4891311ff19443424415863201849dc83a107d2105447f8981155e2bb40e38063056a44bc39282ce91ff0fa432088ff1ede17243458325274e078a47fc64115564ef44be441580c24ee41d0921f07d2278c4ef89e10c7a237c20a89e491bf193c465c63d0b223efa1d0c31900c20c6c90f83a111be232c48188d5127624cc1b881c70a560ad43d3855691970fa418d921f1342487c48389710a5a232c48281c7056a194447f82ce920f18fc4988907126d26864e5863f0fd625c479a89a11195272e31f89310a62193c15a87eb256647ac79a848705a1237e31f831b07d2237c9ce88e687430c6403088d1074125b6915872491ff23fc3924963897e199a468c0e10c7e162a1d0c9ef243e0fa41d0863f243e23444b8894d940e2834483c5310d32194447fc7b90d0a17242d848d193ae274420ac651270e1a121d0c63f07421f3479f87710faa10544e989d1082f191c9c943a192a225349c8895280c30c6c03083a1122a238420b93b91215105e1f4890f0c821a643dc93b7121a19c4352938d11fd0e8618c8061082e2604557806313c60fa41d04417a772018418c841680f700f403d441787d24e3420b89630c82234432083e90d321ee49db896d1e7e1fdc3e68771120e3dbc2e48415271a2ab45338ab0920f4e345788aeb0866241a4b6d38d07d225f44c2897f1ede194c2e4896d0b05258e4a789cb13be018c31e9106882f18ec20b88d112c618ec3e687710ce21ca420a89771555258e31d86990f724edc33886a512fa25fc47fcf6f0b92161c0f382b51e5123463e68771156610544c344178c76253c9de89ca80c30c6c0308417123d232631f87cd0fd61dec3d085570c4a14ac246893b094a409a20bd3b9082d1f6625491ea882f0c6418d806111920fa446887d90c7e1a643dc8f3f0fee) (ReplayFast.packedGroup 6 0x542418ab291fb23f45428ed115bd23f656a88fd16313fce1d985868f5319143d44fbd81d612827bac43d087e23fa7b7c5310b9616ca7abc43d0a193d1e2c4858303ea18227a0c63b0fcd3b662228efc9da312b442f4ebd858e0b2400d4b9b912a0fb44374b51a6ee108a5a6c423015a11ba58ec283047d2c26320858a95f711143434af3812a141a571c0e71eea0642570c355080d2ace163853d0c712aae0fd866895130fb42094a6d8fe619da535c62f092a199a533c5890b0a286622183b2942b4d54196925494230e3c9064a0d8c9247aa504c5370ac127de7a0834893c7006c16392bc9343071c78b499786aa102a4c0c9810b361684548498196ca167c54f46279da21f543138b9a928b188c3d34939807601ca46dc38f0ab9145e0c6851680c3018444a46ed86aa4b62204c4c9093904f6153820c80c3018409e86ed097610cc9c18409080e11e41aa849c8ddb1bb446d8060923b13b458448db863610cc2068019002e004c1b0935a8ddb04f4030847909c61bb41d0c65107411bb603092d108f2138c9b386ed25b120fe3208f468ddb018423c84e3027a486c1fa81250dda3c444758fdc8ddb106c37647b58c7a20fa376c06108f21bb496884e311b60fa424e84a5123a18f449c884b252a0cb43da4939940a26044ff491d941e0cb44a246ed8c82018423c84e3027a0c3490d83f5024a0fa434c87b90dda194c31c8f110a5216c42e485870c3a11747f346ed80c204f432086710dda1a643dc92d108f2138c46d8125132e247420d83e90c823dbc2e4847907ea4d8c250849d125a00d4332861d08ba3f9c109491d87d2247420d810b0942036449c93b7163524e69808938932f0c3431c93990022106c9b1491d969a4edc5a247b58f6a24724c0c32d0f6923ae2f78587050a187246dc479071e15944969362827b04f47b688eb13e6018409e88db0c821fac79a841b094203648ef497b89da2c624b4c591238123ae09e88eb1ed9251650787b5140d24fe29e855c91df016c10b48eb80c218ec3f587d7132e4e0a46ec4a523dd236e23d93728f53191c5954743831a1d0a374c479093a44b40a0c35500860e6a09ec13d02824ee2353c06321c905060a0813d00c211e4271810b25a20fa41c784a1241a036435388ef142a14c422c8a0326021ba43dc93b70b62236c50f46a780c2050409e8641071e483496883e90d4e24fc29887e50f664edc2d888db12951a9e1c784790942116432080d909c6042c1f490f30c8248343538b510a6216c43d488db8b922aaa46cc53d03a6157a0a0c13d0282018423c838f0942036424e84a50c7623648f587eb0c464c6246cc061071e483423c84a101b2127425292d109c6115431d810b08b21fac3e687d70dd6236498088dd1eae23a246cc9ff1eae26fa1d0c3090d1105069dc813c827f14f40ea855e827b0184968831908f24e542718141027a190409f89810742268446c46bd9e22161a1d0c47909c6116408586bd1332071c32084790fd63cd43d083a08d7b19043e686eb11d5105e35e8068827f0504590413d82160fa44ab897b08b223bc506935f14061fac3e69389031a1e84375813d027e036412684a106ce464a1d0d193128a0b4a0a0c31900c20e844c0814100c24b4423c84e30c760fa43f58f350fae1e844b488db25de105c2528219093a0d9c1c891931ffe070434d82c7139707cc2a181be92d3272c25293828283115431d847907d21fac79a87d702823dbc2e48aab12d212949b64969a6ca3af433181c70b3e25a20a0c4590c761fac3eb847909c6042c0a080d9093e265e2528ec282831f3437587eb1e6a050498082d305a2265c313824d2245236e20b93651d7a071c34d921f11b5272e9b291eb1d7a24e4323921f0d352606030847925a24e544bd43a18c76018423c92d10742239c29687eb0fae1e8446f88e9243e23c4322898108aa23742cf865d222a15424c0c0610c7611e42718433080e00640098fff094a462a1d0c06125a211e49ca897b0c760fa43f587d70f4226044f58f6f0b922aac22c8479140a43ec24e87310741260631d87cd0dd611e4271810b11d7063498080d911d6127a4bdc43326d2101a4a2c36701b21282499d1e305a51ea65ad93b716a115ce3db87a90ae524b623c88c9808a175602084a080c301845d685d51192278c5768319130224a60e38aca921b0cb40f148c980c22eb44a2864106323fcc499831b0baa018456783e9086610341b18409121a487c99b85c91ede2bcc571890b031a2322486c433081a0d841b1864107d224342e4892d0ca224a497a492d9ede2bcc575832d1ec52436219831b125a115432083e91396116453387e50f664edc4bd890c93971904579898715f629e40e38593270925162ea893300c2277c31e8acf07d210cc2068363128a4e1c99b49458baa24cc7f9843313be18f432c83e913c225144e5892c928b18f41f4939b13cd1ed62e893b70f6a4692493c927047d24ce0308bad126625142ea80611eda0fa44fb85c90c823dbc56b49f7886624b24a2c061175a25124b6d347081525162ea893300c225147b68adf08aa19043f587d715c23ef42cf8a6a929b0cb482e49458baa2b5a499c5d513b5243e9db87b513ed17560308bad0baa0184487865125ea4cb4206836106c624a61828638921f3fcc22c80610baa487c48789290c7e)) (q (ReplayFast.packedGroup 6 0x46f4a0584c7145d0c0e0ab810b15a6444442d88c110660c0c4255111a2221f7c3a4933a92cf4c5c8c58966945f398472a8e17196a304c72e8ded084e0f242b7809b04ee000a3b7cf2722420c6ca138337285607040f0855b03a60e6489c82cb06a628bc31c864311fa50bc26093db28221dbca1185c90b0e07ec731542fa84e0c6ca15855b22423c9c0e9942d85964f22a15c55f0c6a18b4855803928530bdc10b54279e4e0c6ca0f81e103a607e41cc82cb06a61fa432b861b0b0d50963b791ef0c45507e15392670abe18d4316853d215607dc01c941ea8474c5c9ec9111284344cc4f9494d93722534253476fa3de1dbaa0fc2f7042550760598214a7e319843ea877513ae4fc2a0dc47908fa04c2994c08d2651506602180faa82f05cc0ab508d811a4232a0ac9571b9a2572914d2290b65504e12483429c1f0e0c23d84a09b8f178c2e04995a7fa26544ba81af15512a2e29c92670bc64ff42e08a479da61af2517d3fd21e1188e98b8a2f148e2a2c1958622992b32547078ca3049e371aa08d12127721382a07c62f14cd503631d89f6a77b04749de540b85060902a04c283051217028e7d1cf21e12c1e141823c92cf259c583522581164892a03d3df280b4f9430e4a2f945e28e2716ce2d1962093c6e94b43808a1572583cb0712aa2d0a9f0c1af04854f166f68e4b05d6352a8e7c53922724ff27e1c17902612b4e42c88bf109220c4181c223060528ce1aa801a944b0d547704a21944228942558a32944312a4510476f960e1dbc5ad4aa9812a08f24cac5390b8217142f38975a68e10124b3cfc315a51dbe5be8aa915a61dbc5a1462392ce13b49e28fa70c46192c8dc8b7292cf25d44ca898527c2259a7a7ca1712ad2cde2d7822695172b9c5608a0315162cdc525836b239e3ee259ec361080925ee4bd8b10948f27e44ca8a4720ca2cf24b3cf4f12cd0d9631b863506c94e1e0459386a62f190498b4a2fa19a28bc34f540388b244eaa00c2950c194fb69f689b0a24b193489253ff864e298a9fec539223217140d793ea9cc7392c72f86751cc54fee240811d27ee4fe688a84e6a7ef138c08e801aa19b433458853f58232138a9efd3df0c3941961119064a7e74d543fb87351f6527264eb89c88dcb398c7308e171caa39741a8856b0b5e1b92511c32b14454fc64f392af13f54fbe15b91b89da33b444474a21895a288250bc9b50446285a9f6cb7d0446298a9f5c5c50bd208f29f4c2c3058a006a9f3c63b0f52439a7c8c03f1f214f96046808f0c194f8e4b09022a7c326642768994a7bf10e423453dd886e11a2715ce2b1d020bec6c553db8a0a139c08c90b0a7b31f4c7639354a7af0a4c0fb53d5823a139a9e9d31f04894f4608b8096a79f3b0453cc01b01d6127a253c4a7279e29e2517ca39145e0dac5144fc395520dac5834a1f94c60c0c50f430186563f0c18044a795522c1c2538b5aa79f12ac2548a8ca79b0cac51853cb864e216a915d22b111d4bce979887aa793195c31c53c78232139a9e2ca39148e28bc5258f4f14514f0e06480cb0c710cee0b9833aa0cb3ee41959064a78314e498253bf86564c529dec48109c52b6e23f84069267071c4994979895621ea4b0c97909562582540ca8115b515662ac82ce942716442cd8a12a76318bc24e53a78c962ca29d0c08d01160cf29cfc05b04190d961b28ebca73b0d4c1db539b8a5a16c29c9c215232a083a9c8c59316e94e2e27592e0a7130a1c19e533b865a0d0a8e7d1cf255d1e7e3cf933a8fdb0cb43f6935492c7194c4b15387811e143a3f9c32d0fe64c529c2c32d23114dde3f99354a6030cc42f98686a19b11d456f445b88b6112404b4a0d8c7643345074945856a28342529301093d154e4a28552a6e718cc95dc47b14cd15062a092baa20f150c883536d9d824da61bf84a089ab18a426a4ec98c8a3b223d3c7a723254d9e0e881dd003526be49489ae8f7b0ad432687bca6cb17ac90f935ba10618723a5c74b0d6947c631e90e68923473c24847c5a3e21f129a1c0890f2213ba99ec29d24a94cbe31e9188a64712f4910531da5ea4bac283531b89d63e9a98cc04120953bee19291888ffb3bec3fe4b0f89da2c3a988d2e11e9625ca980c0d9107d4bfe31e8f3ea45713b444651f38116024c23750f79e7e47cc3a090f69d770a7475d922b06854bbe1478f3aa5d73cec22292f4a5cf10f428352d39e2a464a22bc44708ad120e00c8482a1ef13ac87b92f4a08718f482152d185ea47da962c63d2709320631f8f1519014af695e8666a58700ec07d52bd87be15727abcf5709cd48e60f1829d166148ae3508744a44b024c234521181720254158520b8b9213ac47f51e781a2041a8f1c6550d0d474e05b819f23a3024c23651c38c764c428dfcf730ead461e14e91bea2cb004400a80fa9e9f0dac2538f4f255d448e93391230cd1450e2e69354a25f07045655123808a14dc1cc835303f61622542c6310cd1185614e861485370064542429985360a640445115887a101a889d1ff090e20fa883c1f30b111dbe23a83ed094e0dac24684130ede1de287dc01100320e62879c039042143960f0856495d3461c32f4a7995d212b453c50bd856a1924177505d960e2bfc7b18af8937326e44e38a03094e27924dcd05d25ce12b44dc505d937e12ac4ee5023915221a42538888950b) (q (ReplayFast.packedGroup 6 0x20a42548822a86b13bc08886df0f1d50ce97f87d4a39f15749f5841b239d50c629f8584a85f3b0424e43f788de0fdc211542d8866179c2df542b880613827d1d3151f464b8aa13c045146543de91084a521ed50962b8856d1cb132461388c90a84705bc05b8f8aa83f05bc094541582de436aa08c021017e04d4050811112ce0132a03c16b2539500e216924881d31b547b980e8a7e3109c1a883a6a7c70f4c83553db817e056c08853d1848208f40de85bea593144c0b092c8a78b033495346cd80421b329d3c3e50166147c9ee52e98b764ba29b2c0ad0866107403a801308094d7e29c85c0a61b179430e52b38bca170292bc53f21e9482678c8100a3d3070410847cf885e06943e751d98b76101a8c5c2b705fd44f61c4855ca203038441f400180020402315c2b70c55435615e832705dd432e2f29118a0cb0e249065023804e4762038c07108453dfe2dd92089d27027c7494ebf813a435274fc64126bd398e32092b29cbf432c1d347cf8ae21f3c9224e5d88b2178c2034d4b8c7e44f2615c0431e4e03da5d6c6510d0a0a5497a4a8b83b6499a540c03500b529e625c8526945f19543008686942f4d947b049f78aba23641be49c980860e624dcc0b71f6126562f8910092eb0a248cf493f8a6e47a2477c4ed1ea11b9601f804302ad1826046808f0c11163604880930c110c0e2e08ed30b1907f618f832106061164181894d11b207f41c7899483fb132c181831b129a23640fe920d0aba14ec37288fd00364ef421b850d012205fc4dc46e5860607f42ae853b063614e42b281c109962d4492088fd0dc9216e7458c2a8dcb0bdc19b8e531cc2392c60983cf144625d20fec303129a23640fe85370ab60bdc372808d054e23ba372c2f703ee24fc157820e83fb07f418188d9129a0e0400d8481023a106c27344a79d5e3a7c1e48c4083fb157c0e0831b13ee129c18d88d913ee090c42d855f060625341c0801b0176132c09986e50ace141417b83371af2385c72f8e4b210e1b843808f951bda07e40fe8bad1c5e304c72e80a313911b9646c8303129a0e0400d8a1706060e0418d89f70996103c3724a21852a187250cc42909a23dea372c8d90486183c17b83371c2e352c725827905d637b40fb8bad076e0a4c3724a1781a2033c9e449b985ee0cdc0fb93c490b7157c0e0831b13ee216c253c9b9094e408c9f18a8120ca288242dc31b11b227dc181894d0702006c06a80d3019a045c1b3810b0abe07042658a1710b6190c31c4a178a0a236412193c90ace0bdc19b8e171c96352c72f8e6304f205a431c8a190bde15f42f68e551bda025c21681a901323daa4fbc3030636157c20d93fc939310a47bf497593922cd24b6c62f0c62035a42dd3f110b525361c990e486070c8418140a7814e01da3b7c53b07061572371c09f0dc5188e2b2855f0a760e62181c8d90c460c0c460876f241a0e0c4a6861d0bda17bc2329403279e126c292815727a2006a4a6c76f0c4648341c188c111b24f3c18d876f151625342f685c9241a188c24d8495094a499c0e083830a6e230446c913b0fc2006c0ab80d3021625b24a6c3030c391dbe31188c111b2265431188c111b20e0c9e78303129a188c1c1846511820c6ca01805b08a218742e488d9094a125424d852502ae042c3b7860d0526006c10880d30382156c4b6c6390c8647bc42d9415148a0c049868a168edf188c1c188c1129a0c0ca01846508a2187418d88d90a724fac2f4876f12e9253631188c106060c6c46c94070c3a4f7c29c93eb236a02dc2ae8ee326f628cc24d811d02ad23061ca90e48607188c4a6920d24ce14dc1c1839503a607e41818a670c5e29e2181c94d24ce0704157920d237a188c46082970636129424d84c90a4a0c0a4a6c623129a07840e98995129a188c18d81d30ab625b40758499285925b64b684a50c460e0c4a681e103a63afc24f496d929a188c1c1820512da0abc0f081f903a6070418d88c1052e4de403b83370606064c0848525278925b64a681d303c2188c4b689958aba18cc29d9379094125b64a681c103a6078418d88c1055e0a5c311838312da12949e7496da6f201dc181923d08d1253615382af0c4615942af83950a7a07dc49fc2f700b6084a460c2a7055e188c18d85390aba157c1c18395237a074c4ca93fd08021dbe9e78a33012e126c9de811d02ea055a311c31b239e1dbc49f90e5241a15942ae853b11820704311861d27ca1144306829305ee4e4a311c8fd0c45230614b876f0aba14ec2b281c1241a439449f831b239e25344b684a51182054429384eb24ae226a460c96d0ede157418d91cf127e43949068565038214ec14b894d055e01dc1539317118206144fb48c1894a23024b6c76f0aba0c6c8e7893f21ca48342b281c10a760a5c1578077040a07e41038243231603ec9fd896d098e0edc517518b866e04cc1818147098e394c6098e611c2e32d47258d0d1af2026c00f83cf009e0bec05f8165021e259e36f86aa929b2534311c62327f6006a311c967284a1ea43114a1f8c8a4e9a42dd3ed143d1dbe3b7885b08a2187418d91cf1e4e448477282f7042a085c0d682930ab60b2c30691118afa18e2569c4eb0a4d216e15791bd054e1dbc793831b239e507c0f0855b040e07e4102839922720d4c42d84a52832230422890fc9183149c801815690b7) (ReplayFast.packedGroup 6 0x294c52c922327fd29661938a5894a70c9c529495f865a0c9c4af55198c0a085a6a0c32d27fd31ae635824d049231ba635cc6b04963502a8bc84b1115207e411880101c2207aa88c34d22c1539627e90a4a92b00ec07e547784fe1afa904c163241150c60bc80d6a76b10749c653318ca649c62f19430a4a300241d3484ba662212a33bcd3d24a23652169c6770cce147c16984c2a487034c0944f0d81662a0233bc2d3086e52c431786310c5a194c786951520e6119422c85230a3e438c337818102f613ec33b85c5062a51dc2028017002646d493882e1248549c60ab880d173e2a6c02d889b29ca544474592708cef52c4786851f0cde18b4a8a90e309f605ec0c0852308b218bc21b93b50cee186c12c85bf28ee101417a8019002e004c583924306365252a85c32d1135201e42d8806a9cb31f424583bf10b929be2a78a6e8cef52c4786862d2a2a438c0bd86770a4611649da818102ae525644d880d065a31ea9dad1b504c2004411e831b0d1d264e1938a3a8cef52c4786851f0cde0b4c1708677064203e233bc2d329623c3428f866f0c3a194c75b862d2a2a119417085bb01f20c6c77793eb29ca0842169d4b105a610dc33384712a161414912817b29290b4ea588f0d097652c4786862d2a2a438c27d84590ca6190c31784eb093a3b8c2df85c50b92186c24e849f008619bc17082d306420974878946a85a73adc10c849d093e0b8406c8ee504220704777831b10760b4c392871f0e2a3b1c33b8abd124a4ed44c95515a812544e2f4861c9e1b18bc21b8f0d0a1a48940bd9442aa23288c63d550f8162543601c805aaa1712ec2865509a2720e5aa83c1d321e1475629891d4aa0b07dc10855038c76078aa80c7491f8948063249200a9ff0af419391b8a87f18cc317943e9e730a7439f4ce79d863ce475c4a9b9536339aa7ec29d281953ee32283388c4318848f74cf799ee4b8267ec24d049633f2a7cc2ab0c3953de31f9188a9eb0bd48fa54f3803e16ac9298cdf8f621aca61cd0810b852f8e2b78c38974304e46424b9f98fe337a5cecb9f17c62e741248ba097c7092c1268be2a9e314dc32985891556499aa77c21124ce07da6b7c6311add53b61f2866e9fdf1ec43834bf5989e153c62d4be1826e06423e1c7c31fde48ea5cfcb9f17c2093c5fa54a18caa14fca5054eb8d060cf2a74c019002e0b2aa73c4c922955396008805aa5070e3c941911ca9c7139ca2e84e0a9c314f40ea911ca9bf0aec06d82d09fc7096c37e4fcb9f963f8a505c0af2329281e5098a070b2a282a77ec4dd1df9338e3248ce312e553763aa877ea9b71d741d64ff19fe24fc2a6cc41d015a10cc23554d784e207baa6ac6b72515534e7f88050a9a302b42108d52a99f07dc10654cd82d24a72a65c52b239553260c08526a98f22b4a62c5951161530e25488a295f32bc4581858f15f153062f9861ca97f16542cd8aeaa97b2bbc2c88af6a97717bc30e54b990762034070887aa96f48ac44d54b58c9a0cbc19c54b38a7e1702a58c5e5295f498430e54ad9eea4e5a6a7cdf11a9e0bac7274ae98a62172c2ca8ae8a95718f47df54a9864e078a831c2b720c50d861b084d9081952962fa853f2949529e14b820ea94b19542c254a389ce4afc27051fd8b9247f22a9c1c70aa552862fa8582a0a30044828549f81463f62a4ec38f093925d62228974a9370ef476854998bea23faa4bc2f7041d378e13d827704de378aa4ac479288552362cd8930a4c323fc8418f3aa27713b49304ae3817a057457140a78066029a749c03d2275371e021849c9acf0cbc15e82fc98f318fc32088388a5f14fc6e34369a91a359c63c4005849e002c00286ff0d6e1bdc74981cb0a5e0da48e55493818e032c27154918bc6434aa47c28f1371523609d8c7898ef04ec09a8c76a91739242b78de4a64b3e8c46352538136013a756c6030c0e11143444e07851e09126ffc43507711cfe75c83270e7d35ae1b6855099ef494c9034ced816e149a674d3251665322e6458e051d3615c47564c8b991637fc2b58e06991715bc2b68e9c98fb31f409c8135191531f663e813b1ad5337e66f8c5c990f321c6284ce798c233a409b8cf699bf33d409b8ce6990f337c09b8cec98f3321c09a8c789acf04e46b34ceb99f2319409b8ceaa91304ec09c8d70a90f09a47c85485802a03d2a41c01f00c951f629c947ca9034f0c07a547f81860442a3ed4091fed51ee8db823ca8f305e418990b8a8ef10f43b45475803e4a32a39c4cd025551c61e883c71abd0d661ac839aa8df46dc797546d82be34caa35c39b002e03d25e5cbcb078e0f145e64bcb97960f246c554698ade000aa33c3d320a55196045809308d5518e0318830a8c304a4a2bc00f28ad517e15e82fea8bb05ec094545b82fe0422a2cc6df0de1515e00b839aa8ab316462482eb18a1514e00c801705961fa2a28c03501f5513e08481070116003c02d544d968a2bac2548b60a89710ec1ad83baa1bb15b492387070f6216921d4d0dd075251260058f6aa88f063440650599156063440e475d8eba177228ac4310a290bce82c82f2a88b1b5c94e544387fa139a313c4f909c5154e313861f0aa5189e313865ea8830a4c302543f8bd6160aa1ec04503c9428e17a81df2146157aa1dc63309c6139c1b1911485e70bbc1798169020150e621e8404a86f))))) (q (q (q (ReplayFast.packedGroup 6 0x40daab7c0830d2955ae1e98c651fae316aaafc0311ff55566a998c50aaab110421d8c6309a2317aa3bd47718c9552e02983bd07653dae7b58c64a89300c48178c64a2d716dc9564fb1806202647d84feba8920eba72ec031021115e62bc85810c71020e00a826d1cba45ac63381f70106312406780d1207d020e04180bb1fd604029acc0b718993fae13680311fd645ac63380151cba07dc2fb809718ca4d6462e807f1e321abca9ec0b3172a0f2402953599cba4d648b58c66a6b3005caaa516ba2d6397291dc0b31ff13fae72e8feb18ce45ae13a955ea223318c83ad23b18bd3fae21c8e5d04da005401880971fd60914629826f18aa41d4aa59548a0eb0abc3034feb84da397400b800f002a3af47f581f7207f15dc8884feb802e003c75e82f91cba09b405d80150062120406a840d1896317c0fb85670afe31747bb87c3207e318a7bbc3191e5a0c5272ecc5117eb09fc633803108723faa59bc6850c5a16fa2d1c2891f610ea6050804c86f309ec59b41cd8166016a018c03118aa0de4a9e8b94806331941bc8b9521ba3134aac8c5102b209c40528031077a0f6c62e856f2aea0ea2018c093011600c4a32955918a209c46328379172a0244772805b232a2fd42b280110026007462781a5039a07bc37f86f70396091c1248c53047e108c2dd8c671fe618445af41cd8ace15bc0e6403186f22e54632953100623b945fa856510c507367738c5c8063183c1bc8b951dca31945fa955918a2313c0d28297041e0de45ca827118ca022c62d80310782317402d80131dce159c0f786ff0e0e1bdc3d881cd0b460b3432c82f686f33194aac8c5106f20284626817102e655ba39fc61b08dd0de672e955918a205641bc8c5d0ade0f241d4827d18b255ac7bb805286f30de462f957118c63974049935918c21cfc7eb90748e7f556462881590d521ab436e91ad235609dc1388c5902fa05e46248c4b22d6134439f8114a6b35564628957118c60f4402986a90d5a3e1c8d5956b18b10de6aac8c511cba056478883bd07a6316c02980250d561ac43a787af28ee319c9ac827704e2314c62a85bb06f243129acc1591f090de62b383d318b60f6463083bd271a103c229934d2af206bc5fa85a726b20de2abcc0912a6d55ce8db8244a11714fc2dd85849cbb024c045957318ce55c4631842d0852317462f835b21160ef41e7914518b6106c9128e5d08d5422eab98c67010255c4631842d18ba422cabbc6a900a555c6aac957118a155ceaac8c51086255caabad55918a210b4ab9cc632ae305fc0c0956faa9a3122845cf810dba3e1c043955918a255bc2b38f9503de314c0d18007211631241758c5902e61f04626508b82b2024c048817702fe312c631842918be0d6c2dd8245081a0be4845556faab23144ab88c592ade318c0bf952caae30604631956f8852512c62f556d87b237faab4c41b24495566aac955eaac302940518c4d21ba2e52aacd56d18b25564624817106823132aacd56d2ad2318cab08f872ab231340b7916b253555b6ab08f872ad705640be8179189245ac08055618d525584632955f0126028c7ea805318b60f441e48c611afe3172ab4c18102ea55646265567a80613cc3c8875aaacb10bc2158c5d18be558e1ec8f10aac3491c5ca555faa663152aaecc552ab70d0462c555998b254cc1a08c54aa6707fc62b50759afe316a817c09722e209b4148828718a6314462a81a9205e07bc05187070e7a41d42d7953318bd555e2b583c929a60eb2aaac57f21a3110c1dd4e5f8792021c03f826d06a243442b38605189e008c72f50d180fe43440119548891f316c1a6848ea1bb4374923c20318ad437662890dd015e491ca97c091052a3164a2ac2eb2a5d491e21c89b91ffa05cca2a50dd9dca31946288c6718b655549238c61079654c486e524798ce55546328c510ada555c6278bf521ba491c1de87070f6214942d186590991555e01b8f04aaab3194308953ea1bb313c5fa90dcaaa70ef41e783b506a6316a817c56f0ada31748178c66a49706a49255551850a0a1caa7cc512a9b0bac62c554baa9602cc5ca554b834e07042bf8c5d18ca159c04c808f00460f2402790d10d521aac62f870901721bdc62a824922c6072c2d68bf506aa106c203422584de09247cb8224aa93315c0fd8c4e9fd709c413b8c551fd6314aaa3c4390d06147c286554586be3b7aaa1c35b1dbd459e3f49166a2bb05640ae815b1892457462555418ade3192a93c16b02ce549c624553f98aa54f61058c56aa7715bc0f75539851e10fc2dd8407003254de1228319047d54d612482a0891f15ac62d8bf50782458424785a486c310f41b04f5998b61bb620d86ec97070c94308856d04e241d42ed84310ce6318c0c08b830352314c146833c970718442b68271170607bc38387b11eb216a27b5c56d04e23dac92e81a9189e4a9462954778ada51daa99c43b0c2215b4138917118a606a47ca8f230e0e3e04124873d0d52313c2ee85ad271a106c62d8fd5172a54c61048c56aa5f0424624552d85d63122a95c1fb18ad41362178c671e061a0c916845d209954a60ac8108aa4f457c62555258c2231541438ffaaa4715c41a6842f075d446e88d918aaa43025ca8fc4372149547615780b3042d546e256887e9023202c40884a91035338615e91b886d30da467053ff865a) (ReplayFast.packedGroup 6 0x45663283d318b62e540188c5117ea045462f81ef18ce035462a8fd50d52094c3698c5884a700c406a8c552ac210d414a89b9012e115c7658c4d08c608ac63186831fd108ae0b091ac83df045462f8c51172a0f4c62d83bd086a00c421581ef012e026405b947722ba31320f7cc6518a215b42158b95004a00c4046902f18b207bc629828318aa5584a3b81ab82d254a4624411598a22fd45ca83d318b6009463283bd07d20454633856d045606ac62a828318a607be7ca8f810d5201420d5cc6518a215b45ca82972ac23f5430882110d521ac40e08f810ec21c747ca81ef0542314c0d5828d04a63164388832d0f6616d42ed422b87a6316c0128c65077a10d401880971ff6115c04c80b718aa4e340278c4d0b5a1aa43b08b832ab504561ad8c6507a6316c5ca803101aa31547ea86a91f0208ac22b938d0b760452115cb9518ca0f4c62d803101aa31547ea86a91f020a3c08acc531f2a159c86840d58172168a041c03101060a247fb4083989a3154aad808318a2109401881150d0614345ca80310a3e3b2c87190690afe3174934885e81070bac3c9400b8062005c72e8c49088631740058c4b01a603540418425085e10b42138c6718c6317c26e840d080a16dc31c867d0a16116c08ac293052a553a041c00b189639746248083017600c41158c6307e604546338445012e02dc8018c4d2546315208ac44318ba1b1c62885710456318c1f984f51cba3124041811502ba435c62643f38d8e31442218c5d1cba31241f9857918ce15c41758c59051a314c7ca87070ebe46bca918c5f1dc6316a2bcc6c70bb90fce3638c511cba31241f9857918cd0fce0058c4b0456318c26e8c5f099a1b1c628844318ba3974624857105d60fcc62c85af051a314a363c6c9050a3154ab08e5d18920a4462c81690d8d1cf621e8efc8d9308ac63184f51cba312486b8c4d02ba39743638c4889eb00c404c8ff4845708ac6288e5d189205ac2218c5d2a66315462b9561040607ec27a8b95189e008cab744f5840631941e48b9484571cf4626822b18aa110c62e86c918ce15c472e8c490106315c3ca80a109e91e560b581148e7b08ac62a87951cba3124018873d05d60cd462c47959cba3124143954c8e7b002c625811b0456315405a8031032d1b261158c5505123ec472e8c4902d61b1e04180bb1ef113d61058b9485db15c408a422baac23974624816b0886317404195410229002e2218c5d1cba3124041816305da31443ca8c55045655842b3800b18c610b408ac6c90ebe3faa005c73d18b21e5411582ed1cba042c4b6844318ba002c2138c5f209a1622005c00b18ce1cf462c86830f2a315436380312ac213d404b8e5d1892058c04180bb0d821b7c19f82f9022a13349c347958016319c018828909ea3fb23c9cfdf18b113d6005843918cd08ae0058c6708723154ab08e5d1892058c04187930d921e5436088d305da31441758c590d8e002c63380311fbe318c3e18c53067a0bb462881a91cba31240b18083002e00c433984f5099a134462f840d0b5a08aa3e1ce5d189200c40058c6718aa1b1c1768c5105d631647ef8c63012e55840b180830f261b243ca86c10dbe02ec00b87c30ce613d426684d118be16ec20647c380624f9419f85bb05f241d23c9ce5d18920bb462882eb18b21b1c0058c6708863174018842d29d6318a39ec2ed18a21b4e72e952c8d8f002c63382ed0bbb54bc6284579852a5532005c2ed18a239746248163088631740418571085e002c175924b18b1002e2218c5d05da31442b88e5d189202ec018800b0132025c1758437086631646318c5f1f2e1f0a005c44318ba10bc1768c510ae23974624816301061b1c3648f710ebe491400583ae85db00542bc82ed2ac231542c0c28503ed0bb62bc85811cba31240b1844318ba020c2ee8c6718ae080c6328b950ad60bb235fc4370bc3147c28345dd8af200549eb45818886317400a842f27ae319a2bcc10b1cba110c2bc810b0b020a442ee8e5d1892058c2218c5d017600c421c8c65012e1b4ca9e45dd888639747d885788b03319408584431cba00c42bc82930b02109404b80b70172557462645819cba110c085857905263ec42b38e5d1892058c2218c5d0106315c10182ed172915e64b68fb50b0618cc06b44439cba312404190370ace3b7c2218c510afe319c63286bf1896058c7b586c70f2615e462c953318aa184419685e08af339746248edf206e110c62886bf1896058c0418f6b0d8e1e4c36086df18ca15fc63381f50b02159c05d8017001e00c4a92873d05f23af42bc8481022a17842ee95550b5a2b3c339850f22213dae81b844318a207d401880991ff11cf619f86730d0a1784220873d012e026436446bf81a603542bc4443a4762e5481b85671cba312400b82eb0886316403e816b02c6318c625844122b6314c7ca8f810d52552a221ce5d18920bac62c8083206e159c76f924b0062110c7fd8c54888748ec5ca8edf206e159c04180172ac23dac22183b3077a1afa7b5d5611dbe397462482eb18b23dac633524b850e0a3462a8c532ac2478291dce5d189255c401890371dbe397462490dd189a057491d8567050e07d41468c5518a2314cab0924aaae331641759247a48e314276fd571172a005c76f5571aae2020421280172a9555c605d80851cba1b4c6245037802e)) (q (ReplayFast.packedGroup 6 0xd7ea74835e9ed7079ca534f59847606fa7aac04309363c9c07d42fb9bbe0bec6f24f4b852207da77ec62f05c219aa76fc4bb0cdd3b360fc861c8eef1ddc1774e5f8c92397631d8fbe9c27144c1a24e0989ea18cca214dd182ae0c6ca0d4dcba03a17126c8c57d207e3d7c1654d1782ba0642680c7c30a923ccc00880f48ab30adc2ac47898caa13f42ff868489ab16443238f5485ff1fdc39a878909aa0bfa66ecd1719ba0bac6804d8d825204bc0bd84e09a8b010c9a9839c9a7f01746358d3f049e35126bdc35f0765358e008801501ed32be1489088994f023484a4c99802a006487d891f0739324602190769087205444180e11085321605792128f0312c43bf87810eaa1bcc1d3808501020642633c42d0a260e9ca6e84b098cb19543444c63a0721a22630cd8d190a09346c84c5f8a9e014492d837698bb0f349648faf07511b3605f86cc8e7310a48bd45b38b661ce417e4c5b818e04aa62cc0c702de04aa62bc0a918ab00ec03a4c5386be0eda628c59f1e81313e240847f03ad313682c819b1b452a5e9f48638806300c454b8c4d0b3e16645af4c4d952e2dac2a58a972721312e00c823d04860a3c95c4c4987fa425a5fac31309b52e56884856088170d8c2054b83a1e2011484c4ad98bca1a1a2ded4910a5e2b442de4aa5854e53024fbc9f711b244241be90e4953325cc7a59354952717a483e4a8f87221282438ce4f1c320bec6bd47e78c7612943f347c3802e004c07a47b385264eba3cad4c315b11e4e21e919c822b04546578c990492329a39ec71111311c760bd92e68e23223c254887a8e0f21b443884a910ed15ce9db85310ae51b4e137824b1ec90d6688c83590b7d09de13b91e08d9302e477946c781c2493c24946b1870a128a2eec5c926bd176e70482eb1ac516d606190468b47088c6b34579893e0f7c250450b8302143227ac3fd0b89123e9b6801a87e71fd421142ed852a4682145c0a509e9089619693ca822b0454709824d1ba10456127824b1b95021e0bc941681070a248494031951e2a645498aa48017180c305843f0b89000e0418c512a66020c628848f172a002c04380030132315413a826f0062319c6298c5d18ca3adc72f85670afa317c86785bd1eb1020e5fa800a8063002c1378c5304ea319c1388ecd18a1002e00180b70016123c0418c5f189a0bb462e8031022a3c42041ce5d1892123c2158429010500c6aa4848f172a0a2c62a8003013202340188fd90d521c241f98c530682089462c43f38d621c7435487610516315400582ed18ba000c04c8eb71d9a159c6338c650c220a841a0824718b24e8479686730b5a176a176ce5d1892000c247842f085a02dc041cc670106318a005c50b001508960d3822480170bb4628828b18aa000c04c848f172a3e1400e80250046002c62d42ed9cba312400183f305d9142e0018e5d18920fce0ae935885db0a2c62a8e5d1892123c9398b94851702e4001400b989e06b4001808d091e2e5400581f70ace006c519835318be31747f08c648357148439e4053877a3c42001c2ed00063174029828b18a209c42478b952ac200c421a83f318ca025c1478c5303563e748f086ad0ace3f547758c5a83570fcc0018c5d086a00c404b8295035631621f9c28b0062319c1f98c5928aa31421f9c00318ba10d4176848f28922e52176c00318ba014c1458c51091e2e54ab08031084a3974a968c5922e2314c17683f318ce3bac62d802500961aa46328f810ada3e521f9c031000631741768c670856317c212805305163144ab0848f172a3974a968c5922e2314c2b38f951e223e04354956a85db0bb4631828b18a23974a968f0318b10bb61458c511cba54b462c8031086210a46338c5f052a3e2a001c00b0062000c042810505d9000e2478b9500a655841458c5104e255040018c6485db014c1458c5104e255841f98c67085e0bb21f9cc4900a60a2c628848f172a55840188c650ade0f2464887cb18c6020ca478c531f2a3e04abb428b87e60a2c629829318ce014cab0848f172a3194308952b189e1c2c14285ad0b5e1c6c62f86ad0dda3f5462d43f380623e2c62f850b07e63172285c0311ff10fce01883f31fea318a1f9cc6500a6123c5ca8031012e10e4633856b04ea549c7f0428584de54d2029c05318a9094e20d846a80a73194aac8053006215b42b78c6718ba0a2481640538a16319c2478b950062168c1428c510b0e15e43ac809718a6094c1438f9518b21c047c086a900a6123c5ca83cf07a2316c63092d52aca46ac6314285891e2e540188fe7050a31740fc8c4f07e616d2142c2852abd168e2d195588b6b123c5ca83c9004610948bf45a38a16319c2478b95006209fc2bc8759012e314c1298f951f021aa42d18c5d085e000a2d1c48f172a554c2478053172915e613f848f172a00c404a84250af2000c7fd8c5c80070f240014579891e0fcc5ca450b8062035227ac2751f39123ea9f953109ea319c0598031091e10d404b8c4f248e3194ab090dd189a0694791824918a60d041468c5889eb02cc018848f086a025c86e84f51899123e05990dd189a00c42478c670872025c27ac2952ab5123e62e8c650c2254c4772848e88af0d7425044438a72158a1f9d56118aa00c41298ffb18ba0f240508c4d0132067c765885e84a7397462495612aa231520f7c3c922c1) (q (ReplayFast.packedGroup 6 0xa3434343038a7e0c0aaaec3271e89552e2cd8e5e8db30af4193864921aa1b64178520b851a4f4484d946e8f0f425caa592b28ee717949868b370b7e420c3168ad889a70fb41b884752442129495787790ee61ee43c3939b2416134aa21c7e51f564932241c0150905426e3178b3d09b2426a935c65524d53a4674a8e9109a2361211cc53907fa171411d823928aa0e4c84c4239a88604941fe845d1fba2a4c11c85c2a8f30ff427a947909c950aea2a942b0035556e27c86330c5a13842db9550aab3407431c55558ca212ecaa9c4f91dba554292bc5f524ad554627c86848f8f185497f87c6aa9f0cc42fe8686aa9b17d4a508f1121a5552e2a294388bbb08642ee554989f2149aaa3d45b22be4b02351c6a30a3955062fa921caa7f05bc0a18196aa7b0dfc24e4fe781723f9aa9dc34d06e954d623884bb250954ce7cc93f0aa631334202552f899a0442a96c637094154ae0ef90f09bf73a1c6fd856f1cf1504e19394131d7154a68da8156a3b725cc39491daaa4f01f4026552582c20642a91c389213154462ca8e5c9d8b11e476254eb8dfe3a1aa61c5bf0b8a0a3ca3d4fdd88963f72a60d45b1f264bd287cc62f097a43e2a53ce871cfa16bc710548f8a7a06b42af5489860e4bea550ca5f0b3a28a24c0c98116ce2a845bd46e3826e1b8a722c06300050cfe342833e9c5338a4722827b1c2138a613782751c51136626c843d16790c060868300a90718f431f8af09a6f3b042504c69a90634dc04f8c68a907029404e8c6e9f3710bc7cd54778916319a1bbc48b005e0ddaa36c63928ab120423f801aa8930c9c52f50558c664152a19c6870a1d370e6e18dbd0ae2365276ec6891e2a149a574c64715d135a65278edd16d9286e58186c714351ba626486e896b32d645bf8a1d221e2c124b3cc5712ce4e4269cc54704621702698cd3102c605740b48d689a6334c40ad81651a7134c6a368d30a82f3adc2e054118a3e119a027c04f235e008400151d9887e4762561c1270902035a188c1790622490a556c0a304ea10bc7c24a6994d22ab41b78ac291eb0cb419388f4950f13b454353d9a7b23b0aa07c061220934f60b0816b1a794fee01c839ea7b7399ca128df0908f2064070884699fb33f400153cb96f22dfc2c78b6e8f7f092c3df53b78d0e25d434453af9e3640ca9c8c0210142012a9c5c3c327151cfe05c846e8dff1cfc37f538ba0fe0094a6953798142026c646536f84664d7a768ced111314db61908922a6b3023c0498196a68b10fc3b4511da93a18cc88e52e78c9613b433d4777864e1ddc1a2524f8cce12949274a2b8556076c878861d0642076c984813f25cd288e5118a2aa60f10e423752f7a912324c09a8c82a5e710fc2024fb3821a3eca974c1db0556159430e813f21e24b9ea688fae8e471c8c8ef81850e3e149c763938aa5ab004c5a852b1864202bc0cb52738a4e05c492952698bf2434a932c4d108524d0a92dc1cf03b2006a929cced032e149a4a3c9370b3a251a569c18515a5493e9278cd69093222440d80e11091415606b85409f6741547d9524d864e517a79bd2431e6e04a24fec9fd031a239a48ac18d1229145e28b92e0a49709f413c8ddea48f4bdc13548a5a6de229291dc8a7031a2062919ceb703ee0a4c9af521ba60e2d5290bd22d09c1294e1968a5286570cac8c546d9a8be0bf481986d91f292f860ad8be09e2b02dc78a520f82b6504262ec02518b947860c09546a13f05d484f517f802a45fa8bdc63322f51b8e0b286e29ef7109c7bd515387b2454a15dc0b90575020e05c8082a35f007c92951ab887e4ba262bc13527b5053e0a78c56a3430f947864c59828631627b3c1771ecd46762168baea2ff003c9fd517b88fe503a3dec6410f7945764bc8898957f140c55f445786a6115a8a9c43518d944aea8c8214a22318ec32089f8a2170f4c82b50dd81524ac238ec4dd0e391d1e020874697c302745f050d181ea03e4021914aa14b09c4a9d50958496520a849c31b06422c1a83ec041003645e40f28383285d094e2198252a0eb05e48b84f8f89ba3c3a032c09f1f1e0192834c3c12a21314e316863518a5413607780eb0a813e0e1a98f82a08f487c6578f609f8f0c247e34fed8b3e3fb281cd4330cb940de19b8e4ea05f486c3178f5aa05b0e3c3b7855d0c6614f4250910b26f1402639782ee8a2f454c28b4ff98b9e47327fbc64723dd25a632389689feb14048524feda2564d127f5c65324ce07ec9264fe9886e022c2864fe18976127a068c0c501a2127a381d2330e06127a7ecc59b23852aae329853724ce2aac5334fd5a2961bb48824f1588720bb26b5c63d0b2614ac78a8d6a9d9f1cec86a87bf1d7138c614982149c3733b42354b4185ca03e24a4cb41021a252265bce1b196e092c718473f8e7e2dd42e88b7a8e7f17342e78b728dff2de45bf85cb16f91bde04d9264857710e439f41ed8136007c02586a91f0e1d540b5842d25363e1400481ed075d00160d2824f00521bfc00286b70dee1a4480481c90576036c41f425580c63b3c12a4fbf8bea434a7d8c53f0a860912067c0cf05953ebe13583191c0d3e5e1fe94a3090203dc021803b241d1e7e2e6879f242d3e062e285bf0f8b0a3c30546138f8a184a4bcc97910bd3dc6979888e9a8b05440cd4d3f89363512636c5250fc131ae69f8c6b18d9) (ReplayFast.packedGroup 6 0x573a2e9c5d313c116961648ac288ef085c10a860505261872006c419001a0d2423b831b0bd6195482395bb0b0911de20c845f001a0c7c20c8349231a0034832889b0636129432d863b0ce21f94394883b08ee3eec6e680d9225a127c239862b0a9a294cae34477947e24a44ad43b187160dec9f4434987620b3e388918c801b003449f8a170832117c16789250cb218ec79f87f70d3a12941a4873c8763117c20c42cf8832117c00683170c760b3c8c684a51e7e1fdc1a49059044a3d0a1a4d2e109d63f5491542cf883246342b3863b1e7e1f9439687411f560b3c1a483b11e8a1b6452643b1864e264c2548a4c869318ec79f87f70e82192430792e1065a56b433c9207086209d4052818708aa3d9432c863b0e0e21fc551937e859f4cec1a18349064e0634526400d88320034167845f0c76192450b906523de21044bc42cf801a499c06fc1c123b50036006883a81b713ac67b400d801a246c0068929119d00362f68419001a117c1d88944801b10642f6845f056a192444185670c1e0ef431d88e10b4a47bc3d78671107e129439480d901b6037c167912d116a00340e1882a801b21cc45788a1113a13b400684771db5238615a86490c4318ec3388729059e1534b008ed687633d8490f8181287e11e41d885068bdb106431d85ed128623843108f61064a117c9d54621883218ec4f3869d08be25e22f6c9431006250c44184190c7617b47b0832508be188450683711e8a273a506c63b13fa3d0a310c621108312a44f445ed928621042f68883128627bc64088368bdb250c50684a90bda1062506ca0d0a9e18824a1c63b128644ca4bcc9e72b5a27724a1c2b52b7e20fa441c455083117b622f89e8883317b42ca888308322a0a2f6c5ed14fe220e2d084190b3217b445b45b3857a16ca43ad2251371106642f8875063a0c7c44185ed0831220e441887512f211644a14979871e4a042b280ed2b5d220e2cc85ed110646324a1c5ed24024c3a43ac8752bfe26ea43ac87512f218ec3f589451e6a18cc4a1897290eb21d42c895ff12f218ec54882b523fe58062398944abff166443ac5ed112510668c685990c760f2c40a8875083220b2562c0e1158929a61b58a68a42f18b490b48838956220a538ca710b2a29d2afecaa503ed57eea51912c8bdb17b442f55ad8fca3b1c970832d0a263d0a188c4f9062117b62f685a1112d0c4618886888bdb17b454595acabef0f1460d55f19caa0f246094ab5a482085a4c4c0ad275917b64bc95ad24ce26240ef876f241a0e5450b865903fa499caf885ed06463af42f788d91d8240fc17b90e10116020c9c94989ab5a25e429b88db231a12b450b8659241a0d9c0fe8989123257dc55a55f9865a359aafbc63b083157d6ac5811909f2318aaf9c0f9000557c630e81f92bdf519c2c355ed9af653a482f497992f24632527d1f9149d57ae2558880abd315042c24af381222bcaaeec55b2bb9485e31984f9242e5542323c64713d9579e04782b0abcb4d7c83885fb0809578ea2a84e0abc31584319849ca60f023404a846c8c13182498355af8ede1574319862d2b5d179e2f38768abbf20540c688a2abbb125431c55dba22a01827a6d2251e9957661ca9108a29b0e3c8a6949cabaf006c88495d58702157248fc5650702247aae9cf3327855746409887300c620aa987c59f261d573e45084a9110157361bd93ceab97515427448079536201aae3d5c716255726960843d2945571e48e8fa69a033404a4055c5803208f2ae1c5470b815706008801501ea15e29e8d3d10b85518689494612581528e23c94a2ab7f489c0e3881eab7b11e431c55bb8c6641342bc55b98142433aadbc44f08c6025a7ffcdc71ffd3b0e0798ec2ab6b1434ad9c17b09cd56c6319904d093d371e6e3849eab5f1d1c25050f3808a43caad6c85f0b3e2242477c47911dd4f6621a8d7aa637060404b5157818e04ba761c0ed003523be496903c865f031c07b42ff865e23bc276810d05fd359e7a181851acd29f653d84ed14f9359e98d85268fbf0cbc15e864527b23b0c9ae87d50fa61f7c8ab81610e6a1cac3a484311ace0bbc7e280a504ed540614e9500ab5700c472755a98bee45dc21d90d294470c9c51155a7a36e090aad2d4571a6d482e2f2920b15b1568e28192f52b4305e4960478b8a0e318a26bc78b09ad482e90587869d5b3ab43434edd9dba1a12acfd49321a1567606b8a8f0035566e17084a0ab332bcc19a50b7811a42daacbc2a30552025aacacc0b06822f7aac9c08d05264df281cc649207156467728210ab1f4284345558da6b2181aac5cfc3026213fc3444ed98d123b6434353578992128a7b7c2230b963dbc9ab8614ab13514c1cd55878ca23b7447f558598c6021c3445583842602c4107550f8426543c10740b18162016aac0c1f31d823642718c2891c613aee2cd8ebaaaff519463148f7886e1a2a41ac83511ed55f627f845aaaf70c1c3c355798bca08cc3c38684906b038441a557789f2445aabac45915b713e43138adb09c93d267a48976989317941fe8c4924be4f443169571851a2b62ab7c5e5201e1a14317862d09c6456c9595103a2065542ab5c5e509f25544aad900f0c5e4acc8ad8626aacb0ff427245b3844616caab0d0b909c929961b88a648c43188434f555f8c6218d41618ad91e5e4aca703c2451c0e)))) (q (q (ReplayFast.packedGroup 6 0x46e451c53cd9cd6307c1e78e8093274f344c955bf8c060a0c6a095bb8dfe3942ad7c5a10b3e22c2628ca5318a23502ab3c2831131555e0188c231cee0f1c7404c4d91fa0cdc725832d1899533e19b819b044a0bfc63d880b103a205c8fc8804a7d30a0c9e8c859057a0a0c112883110b222cc45f863d2371393652993751e2d2476727891d1c993a2e32984c885830b049f48c4b1d154dd646e859314a53e8631e8fa0a47f0ed491f9145012a4f42523c52f2922178c52348a191664dd445053eba7d616fa8cdc225233552d6048808b05613e8e19b819b044a36bc82c923b24023e8caef5431983e0f0c739519b8a0a52dc73f51518562533a7abced304192aa61dc8aa92335100e20194a29d1718d41fd93e89903193479f87f716db45445974b6596de17345b34b2b990216542cd8b62944f289c595859b1645247648e8a269657289c2cd89e0961708f400543fb87f6171254fc5cb1615293e7ab84e2926f24dc5b7491d949e18ac2c7891d164518ae3158b2a949f293c2c78b12949f18ac5a9497b92f62cd2419c9ad16f6297c58191f916fd208646294b510ad0bfe40088211052209c17f8832933b293c4ce496592ca2a7a527cb6d15de293c5b24cf5933e16744d64937926e2ce47d98a5099e7030c8204c2b893630aa672c71105d631ea619c4d1187d309e30e845d08960a548129431012d216e42d8e8b184e30ca63ecb9f17320f0c63e800319e604dc67240e9817a03a494e4cf399e60f0c67a46138c9a184aaa9c9611061538600b839ca9af176c740548d87d21e92a41ce531cc151a632b9166a3373c448cd543f86fe119a72dc4c31ee2216a5f9cbf30ada15bc72d4bf39bd215ac6f94be397c62fac2b58bf2a337466c2e3519d84e2467230cc8190c32206a005c00b0b8150d6147823ca85340742e053b18cfe195a995c04307392f8e2b68be29a9b0f0c7014a8d9b8a326c1268dde950f39346a682eb1bdd29f600b801301ed29ee53e8a7b150e2a323cec79d23ad498e010801f000530ce7458c329cab10dc2934e53a4c63052553caa71661184e2e6861298270e3c2334b17834a0014a6b4a95952a2a0a513ca27162d2c3e839919b11fd2a9e2ce8b2094eb3e4ca2d86889493292472945b39126209442785310b9616ca51aca35044625f2513cb0f166525965538a75144e47e44b24b579cb637cc2b78e6695eb2bd47d18b00969f4cac5be4a4998260f0c72a419983324d22312c7e51d8e3d4c5a78a49277e2d5a2a8c63f0d321e8c1b785510c4a1a7a941d283071e383c5a8803d1a6e53843fa53ab802e04a29bfc4791e1e0d542735369a72e2b6c270862f2be94c3e1498686859f14dc1674381858a0b0c2b183810726006a97cc9bb0956276a95dd5eb10c5487627c921ca4df0e3c8944f0f88f24fe49604851895221425b4cf0f00c12d765b28b5d24f22da2423c847110d48ae65390daa41354dc18a4415882a200a521c98f24f6290a903c38f0ac948069bf8812a3cb0edc1ae849ca12b026c84a43638c660d8a188c6310621427e05b909ea2ff005c8bf516b8a7657528acc63b2905449e23d936898bf008c62f46d3813e1b4a2b9c5d10ae5411e06192089fab10bcaab4f6182ce50d2014c02924dd3d1e1e494689933004464c4f33885a559a1b1c36322d53b6e009806f00862d4274ace951d460f0c6224d659cee308c1e18e6e964f528c203809301fe5722188c6370622189a51dc36f06da21b2506c62f2575277631b847d08f64d9c17349878c6e4da41618ec3151e4fa2141c00d1cbd06fe0068f4080b307cc1078213037e0a0c02c82b0801b2834593800c859f1954a36400d801a0b3a20ccb01147649ec4c3400d88323594006864923de129431d86710e5220ec4b981c12bf2277444d4d6583be499c006c00d0b2a224a643cafd160a260c2d18a3699032db42c88b7684cb09948ac4c7787123bb2068c0d1020d227e7d9889e926b24d42ca948c801b003444b4ba18caa554a49ac93d0b2224d24eec5370caa28241e98edd0b0613fc3008eca90832e8442089dc974312a44ed4b27913a106219fc43708720cfa517c4b90caa3b7427f8ecb0c0228bc1488a7f0b0e18cca3391e4962b2c9c2c88b1e961717345b14aa38c5e18cc7a34a59865a22d2506c00d1122166c44b434987ca0852006c00d063a00341908419089e118c22a800d08be0aac50683490cb24ba45518b0b03b2073c7608a590af23ccc06280c703364f0c32b867d0cfe060c1564b0ba92e3adc561c29304d607dc00891b4954753e40064a91866e066c0c14a7f8b0e4be42c294672761283620c84551419296607a801b06f634da506c00d063a00341908a0d001a285c19b841908be0d2432c8a5903b2073c76094f90af217bcadb819b01ea1f0c80d80c725b2060ca51850494b30aaca4b94f903e63ebc8639428941b0c6400649e78b2223724f0c91d1625273e31986350c5a035c4bcc17f02fa1a224a2c73d231924ee09284e6855b0ab44ca861c91bb0cb452c400d86921064006889d87123bb432488dd224e036431d87eb127620ea006c00d1139250e17b912a913b224c441c591112121ce164833302420c52274c4810a06048c27447af973e15bc388cc8718ee2e846b246d9a27a0e2432dc8c10c663ef4884462b961613b458a45edabbe3d0a2f5c7950b22) (ReplayFast.packedGroup 6 0xc5c19b84432b7e43c424982c5063a0c5c1cb861905ce312c9954493858a0c7430c82e701e63c34ac185811c623adcae14443858a0c5c19b84430506180c37f8d411ce21de42b186350a760b9c24983b71cf1124e1e183bf184a468474144438bf20b1418e8317088600c430c82e7092648fc00c85b28c330c7418b863505862c2c04694091d92505c1074493866e03642498e6f1cee35941df91a11d0117e61628317066e17e407980ed0c320a0c3018d41172a1de230cc5f901da03cc162831d2b063adca14932700b638c2162c2c529ea559a2fcd52d05cd155e4ee84a087ef0f341df8c1a858b54ac162831729ea089419b84c72b910b1618b831d07ee277425082c503a20c0ca13841b28ad106631e859f154216745bf8fb3167d0c0e29f926923321712162c3f713ba127c25284a1062e53d442f853f066e0c7418f82e70c620b0c1628987298648145198f1100720c0c10b85f9052e52d477890bf044a2a9c63d861887ef0b940798317063a0b6c1fb81f32b050fde29f8ec107ee1704769823d160e02349cf43f7a07e560a160c317066e0c7418f82c103820b940e881df03ba0fdc121865d29ea155c4c98a350cf2189420c93b3091119e619b8a350c062672312c9930d323cfc20c87a30fee0dbc3348965152a190c97186791539155e69b8ec106ce127c2528225066e066cb028337170a1a643d18557232614ac5b888a50c49197618e82c103be0fdc18b81d104860a0c0e0833710be35044c08a3510661a7c34c859d0cba1e8c8eb8af493030c7416081df07ee0c5c0e881dd05ca070469b836705062c8432ec63d1e2e26049698b6087ef119c16082d903ba077c18e831f062e197451383f720ee0fee1ce862d07f50fde3fa83f7011a02e4554c0b32255264e5118a5313260dbc7264a27862e0c7416081d108ce19740ee81df05ca34dc11293350cd218b420d95c68cbb077c0e88317066e0c74a7a853f10be571c1fe8aa911fa2bb4513865c955307740e882e5083634da48ec337123916ce91f854515510e061cd9457146615149f542c188ce16cc173863507020b042d982e70566119c4c38d690c0618c418b8283066e3d5c33487789eaf288c6a09375264256e26b4c31705060c74a7a926710be4564419869f1a821fac2ce8d690f42486490d8550858316cc17382c30c6a119c18e831f062e0b047f6938122a22c2c2e094091ead4e0623385b305ce261c18b90f1066e53d442f8aed18a13fb637e803900aa0fda628c4cb26e12bb66a08a5315da3fb44c94c4da702108a2d9cc510b660c5c18e831f1ac63dc42618f0d189a581c8cd866b01fe18bc527519b866e466a2d9cc51062e0c7407980ed27ae089444a85b3112d4f5e9eb9582ab73288c529855113254f5e75b93d6ab5735043bc53d7a03a50a4149800a98a353d4933831710be0cdc2648ed118a2392a9b8c8fd1c952a1654282e6990f0c5c2648ed1190d4cd619b95aaa66751542715031a0620cb446351f98b3a164c45b4ec99d924f5c1075151a64e3b248a882930419450eb018990990f0cdc1128e4a96f30cdc1128aa71d012dce337873c950f52dc5434a9f812a4dc252bca9f14ad2d767438e790792309254fc9a716e647e45bc499d933a3cfc3fb8e51153e2d72580cb0126664cd257ac36f15fd106657a8f3f0ce21fdc39d8c87228610629e5c56d0ad637d2221c1df08851a7e5288b6f133e4f2c57844898d32352c34f87a30911312e2a283fb98960feaa75c4c52c1129361938a4ca7d73e0404a8b0aa64f0234047860aa01315149f54ec985120ac23cacec90f2938c6718860b2bce44aa51ac63d14691b4e21686d28ff3193433c90090ff12c06582932716012bae2cc859f15d552f621695b8a77f02e4158510d94a6264c51188dd26ea18f41b794ca96cf00c47434779806253aa32ec4c111fa14144bd8e7e8927294c6a0899315da167c1b784930ef21dec3d187dd221a1972564d5bb15922bc25b0c2831a822d9a57ec45f148d2bd657a8afc967729445b58b6f277e2d8249ec93d14aa3ecc59d4b03a97a2c0a576cd410956264a51ac63f171228d457656118586160610b85810425583e31693eaa3830a0c37f935516f12d9e5288b67057a4702ae3c5c5286a16fa564c36b06de2b22addc36d06de2ac29e5d1f916cd470652891b9133d35a6ae3898492d325a446e4a278c9218ec8e08f3f0b3e289c2d087f71ad13aee44b8ebb11214c9644c889711223f6444d5031918622e499288b296db0a0c79f87f7166a2cc43268b6c9ea3193419c4e1f8506180cadd4b2b96564f2a6d6c225066e3d4217fc225066e066c28294b705fe36b470f822311493d460cd8505296e36b47a89058970b066c5c2497f95ee3ad44bf491d8a0a2472764c5eb2062573a5adcb5b1e8a252a28bcec9118e206c28b88a89f473e8cb0588b92c1b163c461560b8b362c528abc2252c152e1631e920117092a4680d91570a0a2a42b05c33703365812b04c73d1c95581e048808b22a158169008d9e9177237c45d56039c4238e41258cc093cf294c4f38d40ac0340742f193c89d933b2482c90fea3a3022c8e84dd9831a22a25c6c505066e0a0c6a0897b1c9e2e347368dd90a9e24da553d5af154d57fe1968abcabd74d6480655d5812252d48954e1d9cf638742d78e82ab93457472555c795fe)) (q (ReplayFast.packedGroup 6 0xb6602c82ff063a0c7c03d920505b60b0c18b8347200a0b6477b866f0cd20f8c31783fb26ce0744a13900929c63634a6742d9868e01ec8028ee500f60b6c16183fb03a20b621fdd61105cd0d1e17f82db13ba15e217fc07b05863b9417f839721f6077c2c042ff80b20b0c03d8ee508ee0c7418f920505b60c5c19b834720a2515c4ee8581160e0774a1394e31b1a372c1fd8edf0336089417f8c7b10090fee03d805905860d1c77290510b02515c16cc2d928d10d1e0ef88c107f50b96a95828280f701641a3845500f619bc1f2834700b20c7c161845500f619bc18b82db0cd218c417383d91dee0cdc1128e4f08ee07e40cd948b2bbe367a03dc2e500b20d1c77682db05860c7418f831700f6117c19b822522b2066c72784c50f9a1bac249407b80f6547403c4493903622a443b883119e21a9a1a3c0591dda0b6c1618317068e19a4317863109420b9c99c8dff221a155c22c83370925155e23291948927393c1fb83b11c8d0fde1fb8c19079239a21fbc3cf0782306a1d8c85d14ca218a1a3c2e50586016418b834708b2217c1128337206e391c5648aeb0b3229a21a3c337098608949b842e58aae0b6e16182e507ee0b6c46c85f885b70c7c1fb804305ca0b0c16d8d6301ee40042c042db87ee3b9416183f705b60ec424c82e50426160432b8f5e85b70fdc02182e50586016418f83fb0c4a126c337805905860b941fb804307f60d1c16d80430cae1fa422c839a87f72364a8e805b0b010d1e1fb831f0c4a0fdc77283f709320c5c42f82e505860cdc18e831f0b02085ca87801920a20a5c75b8f5f03720edc32182bb08361704a5182831a822e145ae86710e760fec7d38b4f0ba2577c1a343f780b20fdc22f82e500b2124c01a951d00b5124e172831f0926358c161858087ef0c7c2498d6305ca0b0c18b831d07ee1604a768337044a53aa262c5eb27cd0fde53e8337098619bc112885f0c3248fc78683f689270b9402c82c301e6131422f849310be195ca8e958300b6160400c8f5f076e125c42d44c585ca159418e8317098a19e43ca93e88cf3131402c82e52a3a0c7c0cd80f305860c5c19b805b042e160400c83b710be089430d8d6516ba19e445290590ba2577a33ccda7079e2f4a262c31f01e60c7402c82e52a3a03b416d82c3062e131433c87030ef21e5625e866e8e0718748d082a70e051de62f48703092e5802381d14b152256da33cc21704263adc0419428898b560c02d8eb7042e0aeca1442c3a9ea016418e8317098a0b0c33c81df27d119e618b8059098a0b0ca7a831d24ce4fa2262c7030cf2131402c831f008629f449f8455073d1c0ea7a8059062e0c74776877927d20b0e18e83170bc614bc381861d04ae0b0c17347798cf253d402c8eed063a0c7c18b8d6327d21c0e2f1852f160e187233cc4c529ea016418b8337063a0c7c83287030506350422f8b850cf20dec1c28f3f16b61fdc326867b12f62c9c1ef912c8cf3155c18b831d00b21314381906529ea0c7c1728679171a0f948a547038a7e178c2978ed314fd19e683282131da614bc9f4465d83be11641cb46198506350419b8c50898b016418e831729ea291cab3444393ba4daa160c1710e0501661608317066e016477b84c5088656fa2fccee50b011316160867900b23b9477b831d0cba077c992444380b20b0477b952b2649016633c82c1063a0c7c18b8059214653d4334866f0c5e0f8c1128778876319bc25e94f5063e0b946b1883280b30c5c19b831d00b20ec422182830c061bfc6a08b910c31110e1d88059062e0cdca958225088613142fc81c120621ea43ca8e4a898b0ec4262483387c61602221c31f07620c5ca958a7d0cf2010c1cf8f9700b2089448e43b180b219e41b382c1062e0cdc1c493ff1c3e19e4160838907620c7c18b915700b23e8c0e085f8876319e402c82c107160b6c07684990885016602c83b1062e0cdca7543b1862e089202cc67905820c5c19b831d063e0e2402c82831a822e143388b5b0e7632045218b7a80b30c7433c82c106f614fc1d8805905ca277424f84a5231a226202cc2e700b23b0a33cc2c1062e0c7418f8eed0cf23bdca7a86690cde18bc11283e50ef30cdc5c295d51e7e19c43fb873b1b5a293c085945f109d1a7e71688248cf33bb4992465d8426085c0fa94b51d9518661418d4120ba3cfc3388a570fee1cec8d283fa8bf3186417345b3865a2932244c0a119e5110e32b955887f70a0c4d8828316fa49ec53142c5a8120ac2160c85f058a0c5c19b831d088607040e881df05820fec12185f9044a28d42d9939d0cde0d9c1128337094a3b943018b5d1602122444845b3858a110c6ff8381062e0b1422181df044a0cdc33c43f78cba0fdca1843fb88860e0418b833708860c740e882c50b66077c0ee82d905820fec11286799aca47e4456859711610fee83b83fb072d0e0605991948583110c0ef82e5058a0b0418b83810bf212ec9678fe08bf3180c14183372b550e06160844305ca0b1418b831d03a2077469b82d903be0c7c1c08ec11fc2127c32b8679203a3b94aea810901ae04b428f91168887110c2fc8a848cf3106ca6145f98582110c2fc90a3063e3b7c312ca7d265517e62218a85088617e4312465d9cd230641e38e6a8c4b0b141608443063e124c6b185808bf34684337449389763bf424e4443858a) (q (ReplayFast.packedGroup 6 0x2bf43d4863b2a064ea419c42db88be217a0e4c05905ea072414188c700b20bd418b81c90506350416d8b5514962d2c177831d13310bbe31e8ce085b70c7402c82f5062e07241418d41060622fc41885a30c9a0bbc16d430380b20bd418b81c9050621620e4c31d03910bf631d95ac85df1cec39a87ff0e82384c33d42d58a5618f43268f3f0ce20ce439687410e764354a0982d485b72c8431e8859118e0af43268f431e7e19c419c81e3031e062439687970e76145413a808905e2411ca2f41f58432042c70441c9863e16b402c82f5062e0cdc002860f039207d46a08b851166216479f86710e5a1cec15e82fd043214bc45c852b0c9e0bbc7a181e320b20294385833905ab15b47d041f583ea1ea416a89e71cb90b563d483370d1e0b5431d8e5d0b2217b216ac19b2402574464441f5a92207d42f1852f1da6161c568908b0c8647bc252873d22960e2c7c141f5866e217c52382d51a822e140fa88b31ad622e216ac7a910be124c31d88a121cd0726002845505aa0c5c19b805905ea217c16d8d4103920ff45908303098a132c88284eb0a2d072602c82f51da20c5c02c82f510be0b6c0e482d5066e350426484c5833636ac74085932bbd124e2cf94aa86071294afd88fc85b70c5c02c82f510be0b6ca4d859f062e0b5402c82f5066e25a42648e8085b748044508a5321fd0b56002831708aa291a0facac11e8a24120e4cb4b03922ce42768b6e8393480467b8b6e800b016417a82d505062cc416a800500b20bd418b81f5060631dc18e81c905061bfc6a0849305b60a7492a931486070b54141805905ea00140ef81f5062e35045048a8b071207241818493053a0d0c30b87448927261432684198c7e0ce2181c5cd135653dc57f41f580b20bd416a831706060c741418d4103920b6c98a87ff0e9221a41a18597053a07d2181c93f00090b6e14191c1134e0cb499e42d5aa5600120fac9a70b9e49e43fd86a10c2a20c2002c00500b20bd418b81f5063a0b6c5b58b7f0c7a0b5216dcd4105b62dbc99789b085b70b5431e8b3b14a2267ca8087fe83eb0c7400287a900b20bd418181f505b62c7c2c891c28607016417a800505b61ea4a8842db86060b6c45b43038f5207d216dc63b1fb20b6a16acd4105aa0c0c79f87eb0ce2192c39687410fee1e8439d8339262a26b452f90d5282615b48aa430396ea4e144d342db93364e145af41f596563972002c31d0009072614189b114c62dfc9f68f38800b001402c82f5062e072402c82f50506350431e8b6c83930a0c249938f16d6267c5b7933d26a9001618e81c9000a07d42528059062e131417a82db0b920c0a1fdc62f09410b6e29f84190b0a161c31783d5094107d602c82f5098a072418b822507f617240fa82da87f714fc1fd84199da617021fdd2850b090c0e112918d05b5072602c82f52a1645640e442ff82764a3216dc2db16de26c49978b7e85b73d4431e8b2083eb192431d83391cba2c8c2cd88208393209475d9238834b225caa58890800b0c7c02c82f503ea00c416684c505b64904105820904060c5c19b81c900724e74112805b1cee376c5c78cc11c7237e499381a5000a49145b341c9866e08946ed8b8f1a32330471c8df91cde00bc12781a503921be435c90231e850b6e02c82f503ea131417f82db06ce217c0188317066e089468c939d2aae53442928cc11b5e04ec40a881b2446204a17fc85f03ea0c5c19b8dff044a0b620fac05903ea082417a820b0406559c18e8f0d062e4904772853f05fe283425042ff90be0cdc263822522ba3a0471a8cbd1bae56bc1278cf483eb0c7c0fa42df879239ca16ac99f271e18620fac31d07f653440fa86ed00b20bd417f885f06060b6ca3382d5098a127c28f9105062e0cdc6a082df0aea07fc7968418898b0b8402c43fb80b207d418182d52b350b5eacb821085ab18bc319847b20be2a8c21c858283eb0c7402c82d507f60c0c02c831705ae519c0fa849505be131220cc419228513162f5857485af14fc17182d701e603b424c84c50b8e18e220cc94719ea350419b841916d624dc14e8b8a8bd714fc769903f0b810fee1818059062e0b842fc430385fe016417a830307f6217a181c3170bd60e5c20d831d0a7e571c1818c988bd70c5c19b805905ea17ac42f43fb954e0fea30cd18916d50bfe324885f2b5e39720fad4670a7e127c89682ff0c5e3b8c0fa858322ee0c7476990808bf314fc89484a10c5e11ec53381f303f607d418e95a91da634dc2e09081008e107459e45eb844a131c8ae93cc8b8f171c2bac5750421171e29f81f31da615f451985c68aeb020c2c344c59e2215d4869449396ca2daa221cd5717820f0c6ae43fb917e230c45988c70f3e22cc1b78888868f376440d42ff893e18bc9b942db80b20bd418b82ff05c2132416d42ff80b20bd418b88fd09962de442f42dba25a3b448cd42d987ee3592161d40b0c3901ee8a2923f0032402202cc05905b60bfc16c845500f60b6c1618059068e110c99c8ee50cba0fea221c05905b60bfc16c8459190d0d1e02c82db05fe0b6403d82c3062e0c7c1a386691dca11dc1fd82a71f3e07e40e8822510be0cdc76f819b0c6229ac89384432b3a400c19b841b220a2a1a221d15f28b6551c63d94b7102a204c2c98e84868f016416d82ff05b2116416d844285ff077c2af863505cd) (ReplayFast.packedGroup 6 0x71216ac6ab00a107160e881c505060b5431d8b13123606349d28b231e8a50341938297147e0c64986898b29fa2c7a16ac77705aa1fbc3ec47f1858e28d23f7c1d1038a1924141863b16461fbc58f8e5f0b2a2c6c1b8926b1df6262a3f7c2b52ad617943b891eb1612440425280d9093e2b5a3ecc1d1038a27aa3bbc1c503a2246a3b8c633128918861f482190b8915163ff93548827191c32f4371a4ae151216ac64923de129431d95f8838b071449f82d5038a001472f8a4911c20a0c0e8859b1492104c15a86490cb20dc4494862111a206345ac8b031306529492b81e70eee28da310c7d91221104e324859b125e23443108ae4838b071472f8591082621e450b8ab68827001432c863b139a0ad4494896b055626c40f387ef1e51071672f82d503a20bf40e28591050618ec3f587cd12523cd43b889730a9e104c3f889408827104c3b949418cb218ec5a9894113523d1418c89e6838b0ad431d8f3f0fd624a439687410fee3cd44b981c5065a4cec79493551e86029479147f1a922104e1f4841285fb1644141800505fa1fc450b89ec8fe300144fa42fd8c1e16b434e82fd030e239216ac2d50fe224fe72f859b15711fc652880051cbe19242a686210b3e217c2cd82830ace16b4476818703c728bc50e41878c764e9419681e3030e062c49f8fa504ea10c48ee454d8b361924141863b13e20dc42a68b05056a49aca52832503ce1fc22a6c8d110310dc62cd863b0d3a3cfc3f5872d0e821fdc79a8f3d06e2244499d92e1224a4d54a6f93a504ea10c4951437186e24bb42438e630a9a25ca30fc63b2956187c8e54a51800a074432c84930b36281c49a864911a22c0c310c2b50c410b5616a8e5e949b001422f89c29497071c7d043b194760ec2524c59b13e1291e00289f09487127c6e3946b093928d62a38f5886c710fc1b14a3388f654f2518d0f91eb5289e0029580941b449cace49dd800a36424d8c005292d26b614495929357001481e49a782ce49924cfc3cf18bd15ce3258572933b567c896499ba58248bca304993a7564b622bac5751cb9261e05993de92df53a44b749819466578a4b4d0c30d0925969748322928f049c9bf45e78a7217142f3935e928b426c2df493f8c7653ea49bc17f258104a6a328128892303842488970923b1e242fa86551f7e55443b449178bca4d7a484cfcb212123de0bd80968b8f08ec18785c6919743c400648a1a6be446411e80950ed11fa63f488a0918f120c7af48bba21251b245cc5f526bd22a621c88f68c2f08cc30b9578914306cc85748698bfa17ec04b4863844621468dc91fd2391099601e8264906746dc7034805900a2422410c63520a9201623a89168ff7193c59447c7a4de4a0a3d0c5e5212e16fc31687448f3f02e42344797a13200322a2c5f5296655048f1822f0a891e56199845a8ef3163c3e347458a2e55c417242f5810642b43454059975a181a002c2f5000a016239ac63d1fb50b962f282e515b11c2e21f86848e0749ec52246ff8b8a16fc2fe91988df313fc87146a7abca0d548384005a5a2001233cc9851562018c489465da8b6318a312c1f71e964c3a30ccee10ee5185e31692b28bf3149425145ed973e0f245cc45eb8a4a127a17ac2f5000b001444c45e18b9218f48e645c781ae006a2a2c4ff0669145e76a8f690d0d145619a8eac898b0c9c4ae44038b82170c2a2840487ff04b40bc82e782f61a22172d0890d09001618e800483bb3e245a8400585ca00120e8d0f1050507266508c7305d632f20d2ccfd19f500160d284c5000a285c02c40f387ce03b642d885e80f7179456c868521064c32002c3170506131400280ed03ba074428a807b1d8217ac18185c70c5a40241aa83ff256646647978091093a1784807407b834a131414180ed000a17940ee865901e64ae422a845908ba0e7442f807b232a23f42618a4881e714540e88005060617b42e340ed898a001414185e5034a0c5caaf82e7063e072407980ed2852407476985bf0806145c22a95828807179407980ed203a16fca148317080655bc2008ec30a0608dc4668097016608320e4ca7d1ac60a0c0e485c708aa3c342c045ed8c5a402428b92b28bd7179422c844b0bd64acc3168ad9208a1a122f5d1991e5e0244283900e8b8f0c0c770960e8b472c1c9864585a69e2b722bac61f1f41131618b800505061314177c6550bea14fc2c285f50caa5504657868683eb49340fa8eb885c3214451841a585060bbc0d28575000a1794ab58459062e0b84181862f0c5a128451285be8aeb0a0c0d282ef0cb20c5c28a80050bca15d422a82e10992128c24f83910c5e11f4760942915b21a1411b90888aeb17942b6c3030c5a4acc2df8517a61a2c1c00c8ee08a2b00140e4d56f0a0614040e444c58c921314a638e5c898b1924b058e5c89271924a5542ef8cb20bbc4a243038bca482c34242ef834a196422f915d23190b562cf82da8487552c44b41df89f2556cabb947920150726466930c800b0c7402c82f5062e00140ef90f10506350446c83370486216441888bf057a088c5c491b8800b0c7402c831705aa0bd46a08a53000a07241418afd11ba1ea446542d5863a0bbc02c82f5166a016417a82ef062e072400293d110b222cc4188afd05aa22e2177c31d000a0724141831715fa0bbc45d88b485df001418b81c90506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b022d3c53f29223c4499b41b3953226ea0d8ce2f1c96385c65a8da30dc635e20d6cebd0629033e21993b90a72426487885a70ed20d54067845f08ca5424a8a92c11f16048c46a40cf88664ee429c90f121321da41aa804511da06c40d6909921e2011429c80ce8363313c54b40cf83623af406741b183a651b2067c1b1019d06b63df93b9213223b487884330ed214e489e8731035a06cca8394270b4a08920eac2570c3906ce1aa85392786075c8bc41ada772426447690f10a7201141aa81ad2786447a0d6d3b9213243c42d384330ed21efc23181ad008a46f49d681d50e6d06b69dc90990f7e169c219876911da14e426690f1008a0d540e9942728aa02ec0d681b30e1e476430e85a504ad1c3e69a909907c20f4c1de860f26be186c3878cbf1982327465c8ba30f9632a2387cd350e1e30846008bf70da6306a387d1af01361aa482086dd1a661c3c66d4ae59bee307c7398e7f1d021f2c71a48ed8f7e4ee429c909921e2169c0e9862f08661da4a1384e302461ffea8a95b6835b07e40d691ed24651efe9dc909921e210cc3b485a70a72542423c92c103661efc0d68fff1d1648ca3dfd3b921320d54219853921e21da4a8484790b4e4b040d983b3255211a405c80b3211a1cc432b81d3225619947ff41b38c7206cc06994268b4f14e42d387312162545487145a7886642643b484dd21e201141aa85390b5a1364398860f0a960244045817502fe13ec8859225077a0f841ef913d0ffe18742f191d9236a181447686590cce18c418a87bf044a169c5a08c7a8f7f04cc11285a78f7e2e8c65c8c9d1952328c660856f0b4e06a47f790a48f7f2b9460d8c0118462f9c5fb856f0f7d2b967e694f32c052b7654d880c91db01140e083550cae06cc54b9427278654a439e8cdd153621244eb88028fff426487880450a72186c2e0825d1dde2ac475e8b410b8d1cc6398900f0bca10f484c861d0ed2140ca3e4731a68e101c88a843f0d1519762ae853b0a724b622dec4271f39124e328945b0cba4bd20dac731001a167c29f852f2922178c47692710b0606d41ad8493048616f2249c85f08f21ffc249801b07aa3ef2476c6430e622b748f847318e620a0a120c31b04811e8e82684a08e6340e425285e3292214bc32c8a170e6223b49bd81b504760c7c35e8587066e117c56887a305ee353a56ec4a5001a56c429794910bc6090c476937b036a29fc35e48ed81de371c896862f0b791cc64768011002a06d4af486bd0c5e1cc2564c04507122aba4f0c9e116452ae600282f6956f0edc42d4ab1863606bc11e82572a264f8252bca5707820f3c5eb4aaf835e00140f24aa78c824c2a551c03d236919760be865c9543028c1388f468b4f0f242d34a9d9f0e1d54216925125352a4624181b2950f05cc0ba92f4950b0cb44554a69a88e223a532c513111d298e290941f09c529869ec885a94bf3cec65788fe94af36c41e48bd494ab164c08a4a518c3649823f0d23d0fc1293e79093dc949b003ca704a49a47a4d2251fc2871e7514563288515012613fc02c4a3792420eda51ac2bb24c128be21c88fe943b10e43054a1390923432501c015001e07924facde9085a37ba4f6c3e90f39279e42395170b9e210a0e3c63d038d271632093ee935f196c2ae405980b223fa44fcd4b113d26a692d826a934b485c188946c90cf02349c94819903231f443349a3906221dc07c884900f2391440d498f8ba229b24c1c8d9129a575a4bbc4c901ea44b24b8c539239d252629c88da928b0934708494198a64e742ae493fabb2196a2eac1e5287a175249ec63f0c82277a49bcc4d08cd24be0018cfd049e340a490c7c308ad0436086918a92231f0c89347ff81de0e2c25047a3a2be24dc3ff45558f461552476ca33279e0e4407784a291c300f43fa489f913e2b9a46bcf1120a6108a44fd2951225215e50192e513c9071e3da8f17299627bc0e389a28fff11e452745f7a96617142fb8b3c8fdf0244049860c89275734a17424384861154249859f10bd078e317863303c51f7e2cf85528e8b08947274737a77a50aa385c34f256915d63c9870a8ae3490421141f587fa046427241e38e8a4aca06fc00501bd061e73b85711bf1037e06f831911c20a0c72f87ef030e166c0fa94a503ce263c4bb871f0e56078c85e41f58b22166c2ba41879cbe1fbc06f82830b5a07d418c859b135e16442cd81871252235a0face5f0b361fbc2c881f5050515160e391da83eb16b447681871439037e72f82830fde037c177854b2c15037e3f78e5f0b360a0c2d680df0c7a24440fa85450e6e1f7c4a494428fbf166c31e889e8e6f16442cd818714c1151629f88570a8a23120fac9110fde238472f85910b360a0c06f8b7714aa1ffc3ef81f507fa129439b95fb1e6a25c457b47ef8fde397a488ce5f0b3e217c2cd80df08aa24822a2c1f50a8a497a3f7c7ef01bd238606f8e5f0b3627c43f7c59f0fdd151639d85c90a8923460bd90b08fff166c2c8863d127a2dda3f7c45510bd15d649489a48a9b46ec32f41e3864a49aa06fc005038a44bc4e681c501be078a17ed12f0389078e2ba81e305fa29220f1c2830aea167c2cd81c503822abc2d687ef14262714476818703c615323f7c283038a29348f6845f2922178c0fc86bc8fb3010482580f48eef4144a1e4575838a07042ba41c5800a) (ReplayFast.packedGroup 6 0x2d6215fd1af01364272089ca33022605446c941139be22b1c219891f08da2cfc64d8a33026604046f38591077a030c06c81131bd20d3453f8ded23422f948d78fcd0d52091c3aa91611be6186c6f0824f049637145588dde8227326c09983bd07b20f6c5688ded0cde2f9426691af18ba1aa46f786dd246a35cc0ad8113063e044415f883f1082215a59fc15514652b1e6f58ac714fe37b2563c1011bce16448d083d917ca37a4213938a865310dc6f4891f014205747eb90cf0d522fcc36e879b23c209b46f28097065205ec8b98d7294ff12940618b7294f701445f241018b22030c1ef8b731bd900263aa8f87074e00240804a65a042350a01ac0c5006a3832519c0c314b925ee5ac8d4291671ab47eb8df08cd7144c8c183a88b2316440618f711bd9164606184c289131224a6288b289131644b064359a036350a061c91f01860d646f384890cd6415c23493dd087237bc882897b2342480c53d88ff099125ee6f48b4b1bd919ae1ac84891bd619ac8a580c312f627865cd888c92f725ec77a8df121325294441466b86b2379c2448deb069e030c24291a1092e12f45f28df1133e37143358a3321322782519cdeb001a21dc2088aa3193527866f88deb0ee6529456382150822099464d466b92f619ac882448986b2030c48f843308d211b42448ded07b212f432e8df113c24b64954888293c312246f691a117ca12141ac8de70186247c21984691be20f646f4834d133e371432e8497003200143e183210ba925ee28294b71bdd1226061843306b212948a58b3d09390dce7e78dee86b3030c48f849b221637b41ac83bd07c20dec6f883731dc61bb4219846d099602442448def25824c4c5328d92891305645f2821b1ae605d40bf8d930912350a265c60f0b5a37a448f8097152609b46f98bf3085e536a1b9c35907c22f941de80c3123e442c6f4849b1bda12642428deb06e6132c6f7843708da1dcc282866bab6642c2265c35118ce2d746c9814f19350dce061891f221637a46f5835106b237c41f08be5077a126c6f68485001a0dcc23684391be607bc223d4dd09690dce92c837286b3030c48f910b0936010c912908d08d23e2c21c835906e737c4337858717e6003459440c38996030c6f49467086a28cc48f8de7093a452c31786330c6e19ac9ec954507762f949a68a7f088e3c7c8128372888f18bc3358d43088e2cfc6c94447923e3bfc17683739bde1a244bd824313c1030e2658a331bda103c2428b531b262d7c6f3914b077e0d346338b4f1bde111c283815902f605fc6b98d430186040436a86db0e9e1e141b9824309692d7e1c284cb1bda2d0442f4b59a06635ca5a9c4cb16a60e145ac4b5d878e2d6e7f891ae96b337b47728be516ab0f1c42f4b539bda379c8a58eff18b240846f78d731a864ebca0144cb881e121424d8d451bce46845f284cb1b252d3e82f8de916970efc42f4b41878a37c2441c8931106226259fc3bd081e121401283a90d521aac7c3874f06ea00243e044cb939602842658025009a1aac3a7953b06ea37a41a5905e899700941de83d9009a37a4355874f2a750fee1fd935709950fee29284c307f619a259dd0a900b52c0607c80f50196127254ac26504252a2e8d1821487c70f8c01c9583040e4e4a52ec00501f128a68af8d728ddf04ec377929e9447457c6a14a1b97ca37a44f3c3c91be1272e1e78df0938f0f446f849ada54e35ca48fc0b30172085244fc16102be37bc8f08de48d8f194447f90890d0d0b0e76a82c28b9751549ea801a83e307c43124515839e272a1c9c1c111950a8e32984c683970c840028a8b25d2076c99f813f21e24c142b292070c5a0d9c1c98319273a227c07c81cb0cd2199c25286fb05460cdc28a8a83108e33a468a8d1907923b945d94515866e001407c85150b961b1c46e859714451b1e68d8d150c222a541e48d0504162eca2e5c8430b2e20d228ac33701f214544f382251d0d145619b8d2f123e34642e785cb160223d44f786c714b90a8e28a8625011a0a8c9be491f866e237468c46fb8c0626b428a41cb8642481c07c8565273a43c4123854b098e45744e38ea11bba34ac44c8a29108e210c422802d123e069c87581cb01760d4437d49c786ce091c0068b2926da271c2cb8a1a913f076c2b28a8b267e0d9c982862d240e0c8400290f101f23dc42618667262e227c4218ff71091227e695800d113d2ce68b892d728652ba6059846e9437286c7834a29908e21244218ae91089271e18c936d138e29dc9a88a2896570a0c1938a5a964f106c771846720a20e5ca2b9237228d2c7e050904e963735041218a52906b20d442e44b7840a19ba14cc4bf2b0d09461df94030eb61e0c25b41cd806646d422981cc84371374a1c41c38d7610a404e8ebf0112070c10d829904a11d2e1a784110e721d2c0334b13886e4c6a585c6330c6a035a583c49b28312c167a5831495fb15941ef913695873adc56194f8927b18f449e4af5800a20ea4accf2912b12bb624a839c925f4bd428f9220834b24bc0d24aeb80225212573c00513e52a5e00289ea8f9f0e8c54b8201040e2fcc6ea8df10f9e399a54bcc170ad630524ddc4cd0a0923b62688f608f7f446456889c08f7b07047b544d78f7a135a111c22324523eea387c1db03a11b8e88c853921320b4c30e843308363b8c4669139024a)) (q (ReplayFast.packedGroup 6 0x37ba1b9c433123e0d541ef821b08d237bc288952486b3007c9c88cfe818b37a40c2801f19fe35cc05f813502b603145f2802101420d6437986f10d5a1b7c0268111025e480a1acc1851bd203145f280a1003e33fc0108d7302b604d4219891f0322144423483bd07be01346f386a90d5a1d547c3828b206641fc6a1817f13e903166b98433003e247c1f293a708d237bc0628c9b006654a403a41a1803e33fc09a80bf1bda06848248be5065f08746f342fb803e33fc207841d2516326a145c91f1f1610cc00f8cff0dc2407c1458de10eb20a1c17d428b803e33fc05f815b0dc20444266891f1f1609446f980a5068206446f2828d065e37b41458de906b60f64567916f0a7e0eda145c15b085e0a2a197c5110866144c2838dee84a30a2414a8de10682379210ec35500720f8494c41a1803e33fc05092c90d9a37bc6f393e31dc637a426683c7241d044e0ad801f19fe02fc6a1811317ca0284a2286cd0dc2379c088812f899a3b8a089c01f1a8633fc05f8ee51bce41243658f87253d0406aa18de881ef02f493b929a819710cc288891f0196364c292816f262609b407b816b0206350a07bcded0866007c48f80f70136027c5f28de101aa1d648d18df31bca19d47998de706aa3b8c376841b225a4d7c9fd40f7885a3e749a18f99099a500c7718de6819710b400f8cff123e058404e813b209e064413686f31f161b5c0bb929d1a85031600f8cff004e10b428880bf02ce04e40628ded0a4a364c04e8be120f2413c378824704da1b7c088901f099a0be410e8ee12b8a377a062c01f19fe02fc2168f61099a3b8c6f38081a80646fc8244035a71a4ed422988d68047247c7818def003e33fc78a84391b2641d405281611ae604d4268819128b2315a00fc1131bd2008c6f3801f086a020401a849d0c5e18dcaa28d7b17ca0ef40128a7a806b032c6a180c50046379c00f8ded006a06845f283cd025d02060898de9086a02041d981131bd2008c00f803506ba127453e4081923e00d4040845318aa326c35786f50196350c28890211b262f8451440cb81ee007c01180cb093a040207bc0231bce007c6f680f703af0f2c6f840f781ee35cc00f8ded006a020428890330db61e14258848514b904be01a891f235e326c49c831d292903de011801f006a03dc62c90bb2296075a07bc2511bde007c6f681131bd2008c6f38035010214446c9832f17ca009409b866b0d5e1e0c25884850506075c07b812f1f2e01040e2432f87b6217a128c023003e00d486092bf093a075e18b80f8826f00941d441138046379c00f8ded006a020428883bf0202121424e80cb0226350c258877f0eaa3e1c54e93f1206637bc4d68dea82270404011801f093a032c2428de7069a37b41df90211b26319c1b940d182f23792011c01f1bda00d4a338de929a2326c0118deb1dca2d745f24023a8ce37a400f8ded1dca2f941e38ee517ca0d5420d86ed006a534464d8043235e1aa43578f870f06008c242839f21e2034406280c712f503460eb80fc8047007c6f680810a2212c200fc2510046044c00f8de709360d4c46b89c8803f0cbc48f8081006a03445f280231936007c04d85250a3e364c6f783591bd610a41a78411026e35cc1f783a70ec90fbe0638deb006a0fbc1f884cd025e316c0bc8de506823784041830f22610e9e3569090826f04dc3a5435984a2044c788432f848e247c040803501a22f940118c9b003e094428885250a3e0f646c98def02c241e418c81371ae63c4482f80c706ba3632011c91f010200d40688be5127231541978dc50046149428f841d1b2637bc6f5826704c202840b084291bc2377c1378f84865f247c01a82691271094608982511bce00d4a688c9b0936010c040851f1bde14946c98c2b065e03dc20d8d73292637ac09b84d1101d094604085251b26147c6f7891f006a03445f280a11bd20f0c012804d0d522a741ac4113810212e4080c03514b9034654084b914b900d601a81551935030e7728be4806b00d442b405d9bbe42546f040358186364c02e8be5003e026c01a8de7010204cc2888be10de61bc418f86ad0d6e46bc03383bd081e3d544e38dec818700d46f381330102050c6b98a6502c6148c6f790330daa1b7ca3f84cd09a23b8c6f5405d806a3b946f3403580ba0204288891f006a026c04f809d17ca37846c991a10326148c7d48ded040e37bc22683db1be237143ac8de90a9e2a34128959703a220aa01ac081018637b401a8d43234204cc2888be50a4a364c0688d16806b030c6f680810266144448f80c51f9e37bc01a8be50a4a364c0b0819101a322cc3794035950212e401a40c3894a030c6a1810102262f940688034822735cc0408511079a46bc35786f517c240846c941019446030e040802b026604043ad86bb0186019c6f4840f082237ac56884cd029635cc0b185b4820304cc04085111e321bd48198d171ae6050c6c940c3869a0efc015851128060e9c9f88def010a10bc6f585231be6364c68b90790de2091c35b808300ce3784207824b2a72377a040c0c30b220ef40808de7158e28cc0998113081e107464d802b057e2f9401a8d430102019c35c86d72066215e0a58d72810316441de8a330266044c2078ac7083a326c0808de700560afc5f283db1bd246846f680c3006a350c040809d2492364c3ad81431e32) (ReplayFast.packedGroup 6 0xc8405340e980ee364c0299563009101de00f8cff00ba379c0178053123e01dc64d8433083a14948a98c6d08da37a41de83e51be203a404881031be604048344103883a10cc54981532746101a080d4d317c903a6029843300ee326c20e8c6d077a454c6f4805d1bce007c67f891f0f26508c7fe8def13ea35cc6a180bf00e90396266840c80ef0174029801f00fa01dc1de8f11240501de00f805300ba33fc03b8d73027201f45f28de7005e0afc7e6840f048e039203ec52507ca0fea03bc05d1bce014c00f8cff0206350c05e81ab1bde01dc6f489f525361b6c3af907f00f30f046f84077aac6014a03ad29b0db61d7c83f405d80a6070c21983df02c9014e00f8053193601e4019807d00ba379c20f83d70435017603a813300fa0d6c21d805d1ae601dc6f78167003e33fc05f8053193637b482486cb0dba0444266841d080901d60298c9b00f200cc48f807480fb014c64d80790066247c03e8075883a01d203ec0771bde37b46f48079003e33fc02e8d73017e04cc040832e80f301dc6f78053193637b41f48be5033a028c0508de11b2610741cf82651bd20f1c0a9801f19fe53440e28de70916111ca01407780ee014c20e8c9a80ef10f400f8cff00ba35cc05f8053193637b448f80e91bce040403c8077014e04cc0098be520921b3420286cb00fa13348334101803e33fc0748de7005e10f402e8d73017e014c64d8ded123e091c0808013006600f4202911517ca371426685ad079a483c6c9879304da08bc6ef81a7044e1c343568693009a0d341cf8de88203014c64d891f236503a60298c9b123e46f41908d5281a3003c04dc31900e502160668fce80bb014c64d83e9083a01746f780850266431c3478be5033a028c1338de0810b021426f8053193601746f7841d1bda026c9fa816f218e53446c98be518ba379a04dc91f00a6326c20e8f8b013601d4347800f1885026e0428053193601746f7841d086637b41f48145277a364c04d840701a22f94050819c81a300cc053801b04a234e204dc513003e33fc1a5835506b6379c6f4848b077e1e02042c053193601746f7841d086637b400f8cff26ca3f245688405028a379c6f4834b1b26122c1df8c6680bb13740a6936480a737b400f8cff004e014c6c9809d027604046f7805d1ae613747718de7091602146a18ae30a221c72042c4dd01a24f1202ec0531b2604046f7801f19fe04ec6f680bf02b6044c0bf805d0d9e41240d08de70de23b8c36f952e80bb1bcc14540539bda007c67f808517ca026c0298de9078e46bc0748d7302721b3402e812f1bcd03a604283e9075a03a46f7405387d202141d68def17ca014c6b980e98a461c72029c35b003e33fc09c805303dd0216aa1801f065e37a46f680e9043a350c1df80851be1087648f8171167503a66f48ded003e33fc1de821d1bce37c424580851a86427c6f794030eae3dcc93e8a28810b37a41a6801f19fe122c0c28027123e2e1c05e83ef1bde05d42269249075602145f9929d01d2416c96b86d50db60ae46ef874f0f0a069c1bb84d509691136245875b0f06146425843efa80e3c6ca01410187d20eb400f8cff1bda02740b0813b0a26064410e86f31bce3e64a018100875b2f9404d819c873f107478883db17ca028c54a8de0833b37ac2758ded003e33fc5f28021123e10cc1cf819d08d211b41de804d0d521d547c38761280e350c1f786ed221637a44fa8df109960eb40ac817d17e61b0c6f285bb24950fbe219891f08da37b400f8cff1bce122ca018de9271a2b4489683ef1b26144c43f43ef8b5a183c48f8ffd04da17a46f984310bbe19d45458de4833b007c67f8021123e103c20e841b1936379c1e682bf026604ec09c8d93033a35ca1cfcded003e33fc5f2839f08a6106c2518de7079a122c42e439f89d637b400f8cff17ca008402586a90eaa3e1c3c694071a860e7c6f394031bd22b448af83a7a3ce138a1cfc51117ca007c77186ed225a0e7c22f95090a720e5a1cfcee3099a13ac00f8cff0042247c1298df107a637a44fa8fd509de37cc0b690251bc90dce1e482fba8ce37a210fc0bf1451086e1aa929715a107be00f8cff004e46bc15f840f15a2086c266805d1ae5070e1ea8f1082cb106c0248c6d1b25043e9a288a080bb007c67f8139017e1aa435586dd0d6e017408840e5803e33fc6b9813917ca026c01080bf123e379c3668ded0866558c292846d1bd2480c1a68fcd235e37c435486ab0eaa1b7434686b703de068c02e8df30222043c91684cd05f2087c7b69515047a377a02ec01f19fe04e448f816702ca37bc6f2843d2426468c02e40d186363d9a065c15d003e33fc05e813b013a009c48f8b87253e1bbc36a8f190a221adc7b9928b01ce03942078411090a379c01c83e107324f741a58def03861a5a062c41d05f6326c35c86bb0d6e027436786d70dea032c6b995430189032e04e801f19fe04ec1cf83e5251e49f2062c0c502f6137435f40c5803e33fc48f8def13ea0584360929d04da350c0bb8f8a809337a4219891f018a01245f283e5274e11a46f780cb193600cc03b8321218d01260628de9003e33fc02480a106b21aa435787550dea0344099813b19364d94a6884dd240637bc54e8a2281a310cc48f83731bce0e7c2368df120d237cc30d82511bc23e2c1a080d0873f144428f819102c2))) (q (q (ReplayFast.packedGroup 6 0x350c9638102820b104483d41038a22008c00f8cff00a6379c01780491bd6001c214816109d62f9458f8f9d02661ab49a5804d09c2480c23f905e810301e401180491bd6014c6f3834f003e33fc01780070852058448f808108ce11bc207843501d23e7436087510d6e0dd49459203258e326a074c079013a028464d92c717c902060298de7009237ac00f8cff010205dc6a180bd0206326c06180a1014a2f946f082ab0197053437e40c3803e33fc05e8023009237ac003842902c23de2040c02300a6379c0248deb000e10a40b080810316030c5f288b31f39030e0658c9b258e01e2040c08100a6030c40540cb8046014c6f380491bd6001c2148161003e33fc04e841101d1030e00f8ec50941020603c8053030a007c061808109424b1c6e840c38046007c67f80531bce00bc0248deb000e10a40b08be5010b02847c2408180f2014c6f380491bd6020422592c719361044436408180a6012448f8469029a108a03cc023009237ac0298de7000e10a40b0801f19fe37b403c8be5010235cc061915f0109030e0248deb00a6379c003842902c2008c03c8be5003e33fc245834f077a0f6c6338de8810302fc09a84d1209201fe9438c5680ef2fcc6f8402380fe014c6f3802317ca01dc4e5885e80ef007c67f80531bce00bc0248deb000e10a41de804d0d521abc3aa878320fe37a41ec8ded0a2645b2011c0491bd6014c6f3834f000e007c67f8023077a0f6c1f28de928ee37b2011c0231a86007c67f821f0046350c48f80811bbe492c13d80768103008c6a180c31bc209b40298de7000e01246f5801f19fe032c6f982811bca05f47fd8de9020a02046f692c7193610446f8928b21b241a2082c01f19fe04cc09d8fe31935032e0248deb000e10a400f8cff01aa0aec0bb85111ae604d447640c3923e09cc13a80779bca40946f9402384da01246f580531bce0d3c00f8cff005e001c2148161017a4a7c82d86d50ec601dc5f280cb1936030c6f0826f0046377c107825f15621bf2061c033034601246f582071b8a069c6ef825b234e08fc20785ad07e1008e00380491bd6247c139826f04ea37946ef8df3004610e4288851308de0f946f640779e321abc1ac405380a63b945f283731be1014e0298d7300ee05dc06180491bd6001c00f8cff123e0084050804d0d521d54115826d012e10d49f88de880ef001c00f8cff1a863b945f28021014201343548a9d05f5014e00380491bd6007c67f84d1241e030a003c0491bd637bc00384271bd2014c9f18de680a737bc02980491bd6001c2138de9085637cc03b8ded003e33fc0828be500420ea4355874f084a247c245834f06ea0fac9078d7302f6094404b41059bde014c0248deb000e109c6f483db20d6379c042817f20be005c0824085803e33fc6f6848b009237ac6a180bd2482040c64d40779bda0ef483581d71bcd001e0298ded000e0ef46f780771bce41ac09b407780a637b40eb8007800e37cc03b8de502be014c6f68def003e33fc48f808517ca008405083a902261aac139924b0d6e378496b811102f6326c6b9825b026a1b347c88de6810b001c6f980771bca014c6f68def009237ac00f8cff123e04e404282732496378496b820702f637146b980bf026a3b946f88de70a9e0d3c82483770ea61b4209ccdef088a014c6f6801f19fe02740528c9b1bc2186c6f882071dca07346e285652482379c8d8854f0d62122c44040859bde001c6f9844500ee37940298ded003e33fc48f8085026a35cc0bd80970512056a042c15f0d821adc0888c9b1f3a1d4482783410a22378415d83e11be202146f34111803e33fc75f8341048e020c6f0400780ee37940af8def009237ac00f8cff0b920a040038de70222326c013809d0272044c9f18de906a23e6c3e7815b8682378209cc0071bce014c6f68def27c604de5a08de882271f241d44111800e379c7c8832129a1040e208906e800f014c6f681d7000d03a6a6a86c0800f014c6f680771bca057c140807917ca007c67f848b06ce001c04e80a5193637846f880850e9a1d548348de907b6081c6e28565094629ba042c0491bd60d3c00f8cff091600bc1bb83750a9e103c1328dc4800f01246f5815f050201e45f2834f003e33fc245802f1f3a1b04367875111a60dd42078411193600cc86380a70266091c1a090491bc2001c8d383791bbd01e61e680a10f9204da03bc0531bda37bc48f8181086e45c46ef80771bce01e45f283cd014204dc3568f031be6423c0ad815d1ae602146a140799bde247c03c8f031be5031605f8d7280f301dc6f78181123e10dc8b88053210637846ef827b009237ac2d785c9003e33fc6f68de7091637c41e5861100f237a41ed84a30b8629ca03cd0690ad61d7203bcdef0302247c21b91711bbe014c6f680491bd64f8c6f483511be20f1478190831be644c46f18bf31bc24584308875c80a701dc6f780531bd2031403c8de6818b37bc48f807700a637a41f189e717c901de6f7885f07be01246f580531bd2109c00f8cff123e379c21b83e517ca37c405090cf1fae2fcc354889f0f3609b404b817b02fe35cc6a181350651014e00f805280bb56d428240538882147c1ec83b320e6115c8fa84c08093014cab180e9193601dc6c9801f19fe04ec02e8de7005e014c024840f018a2f9490182be81d310740744101a18e) (ReplayFast.packedGroup 6 0x3a411c855f0aca253431986350c5a14f445d81270dda139a074c0e9022203b209acfdf26b504461fe8e090b8604942f48fdc81db03b45528abf1fb903b607680e908b204441538fdd0896049409a850b09c9044618c80e9063603b430e8111026a3f7414982110dfa04deac88422826b0494483893a82231174781829509ca04947ee40ed81d20c5c1fc806109ba040c0768011035a060422c8fdd066242c2081c0610c620c540c0868108b242c2076c0e9062e018426e831b07f20fd418c80ed202a040c27d8181062a06b415986350222115482f82bb1f69044650b856707f20fa422a861d083a106c82f8a670b9200741418111026a132476882f7036104d60f382830c1e19a41018135026e1edc4c6939b131504de79a872f05a2256209acb9d022a04d42d487b10d66014209ac2d907920f3c52b83411c75044606c9129008e130c42482030cdd040e7ee88cd297503b69cc831700c20d841fc83e9063618e41598ebd060a03f422c80ed0cce044408141139086545c48788448207129422a845909d6130c54780d90205044631e8641170a0cb450741039eba040c168871f1d8e22ac451864b065a19ea081c9ef140a243c4ff40ed8836115422c828309d63a7ca7380ec81fb140c5528fdc81d30c3c07440ed91fa3d7458c40e9863203b41fe92df046a03a4081845901f9040e2818fdc81fb0c6418d80ed07fa0fe4074836109d64b7c11a801500223cb41fa8455083a106c86b831720be46dc32181030ca63fcc74f82830b9225dc00a801101fa23f42608a6d1536252a081d2df046a06f40dd801500221b1430e84eb06c2467c18b863901ea44a449e86570206129433283691eba2462082cf5d11f1040e337820b1ee2201a076c31906360c2c183830f09ca139c317847908fe03b4211845908aa112c80a8c91073a0044082828f047e0b4c47e84c115b903b618c831b061e1394273847f020611e418386fd08ba01cc008803f08b211542258105051e08fc16984c101d9041627386330c5e139492f86872a6e02442864103888211541d940e9800a0182073c8492be5032e37b8b1f14ae521c64640c5a4822a040ab40c39d6e0a4c22281f7012e00540dc81b7254e171431c867d27c902fe04e809f1b39026e48e9098810300ec063814901e901f6319855b094101e600c801303c901de3299123241901d689790f080e318141498ecc80cf457ca2d83a680a743f4024c4f92aa20a543444033965235040134023804650945ab4027a916393a00fcd1f1b6604ec662400982f62c2c00d4007804e002400383d31bcd001e01383bd003e33fc0118be500420b5400f8cff006637b4245802317ca01246f5834f004e00841de8df1133e37140038d93123e1d3c7b98375081e104464d93ad0266051406290488067009c1ec8008804f217c0138de70046272c5f24027a8ce0022011c0071b26007c0118ef900f9008e00494670046007c67f8ded1bce122c00483db1be219bc1e58005094629dc006909901be23ea011c01f094633fc6f68de7091600241ed80491bd6247c02d9241232a21740098c9b063e0f2c1db8411107219b4504886d1112220403885532aa500260038d932032008c004801f19fe350c05e80491bd637a41a88427000e364c01993f100a61b543b186b71ef60fc426685ad00ea37bc2688d7300ee04cc0a28c9b004e019c04f806b0d22378412381a304422c746ef4077800e364c0b783bd0256003c78e40759a86002402986d50d6e1b7c03b80750266020403c8d72810304cc0038d93003e33fc0a2897519363784013809f00cd01e60038d9302ea247c96b8ddf003e33fc05e8fd3210e0be46f28295207501de6f480491bd60d442138d43001200cc03b83ae80eb001c80a8d9280a701246f58de91a8600240198351084e0ebc00f8cff017a247c94d94cd1bde379478180768067007c67f80bd009237ac1a88427123e1d5c3ad87631e320fc494d9033299a16b46f78d731bca3c0c8988bf51f6e0c4c34088328047350c6f480491bd6007c67f8be50042286c01993f08013007c67f8d43017a01246f58de9084e001c6c9891f081e008c6f384111936002490180751bde10dc29190d708da2a8c09e40338eb61d7c78c86b32a4e4a72004c01f19fe02f40248deb084e001c6c98033218e437478281331ae637b40b183bf2092002436540239a86103c6f480071b26247c0118c9b00a62f941f0807f1bde05ac03c407f8a464f7203cc0071b26014c5f28ef91bda007c67f80491bd64a7436d875f16824fc2029c0491bd6279c5ad4023800e364c0a994d0800f001c0b080491bd6007c67f80531bce00bc011807900fe0ef41f283d917ca37a4050804d0d5a16f203fc02300a6379c00380491bd6007c67f807f19360274208928b04561ad203fc07900a601fc6f4809b258e480a03fc08100fd026e011800702c201246f580e92a6616f2040c049123e417c1ae8013002e053404d8d8c80ff01fc0248deb00a6379c1a78007003e33fc6b984d118ae1b9c3b5873908220dac64d920f24822f9203fc01f19fe014c6f3802f000e01246f580811ae602fc09a84d100fe039a040c0531bce001c0b080491bd6007c67f80810a22041464d80c3014202945f28de104ce032a061c01f19fe01246f5800702c2014c6f380810a22041464d80790186)) (q (ReplayFast.packedGroup 6 0x116401e801f132e058c22f804f00be37fc4f08e9a80bf116402f404f82c6116422f804f00bf409c25d8076809f039c0198527000604d422c80e7006646d4232845108be058c0898dff02ca54d4890813b003e3c9c0bb86650c7200141cc834b0abe00f44cb86590a96183c288810728a60c6c182830d063220d4698818318fe207c04b81fb04da013c5d38bd702b62ef45f581e900be413a027c02126f2032c027886f07d6203a0bbc113000604d422c80330a2236846088107004235248da82ff1965059600f845f01ce116401980051eaa149a09dc45f1bfe116401e801f132e27846924003807a11644f0816308be18b4002801f1e56116431a90ab007e0074793853b139214dc629803d132e196408980e70066152c28890c9020e000c6948eab1b7e33446b08d3d0ddd000e864860f02ca013c0998003079236e4692813b1991013e0bb83c9009e337c2d541779b724a346ad4165a1922f6461e8bb517522efc0b086ee803f058c32c811308be039c22c8033007a152c30785110aca48342ae8dff0c5a102c334800508a211941028177003e2eb497a81fb254a3e4c9848e93033a04cc18d8c6302b206ac0b28c3d18622ea45fe86d3180905960d894f3195a059466741b187920f3c74441ab9b7e30fc66894751ac106761918333012d007e984801e83270c6c112400381f220d400194f31769007e307854b0226058c32c845f241a37fc01e84590aba102c0bb85650c5a19a400282050c3a1144a008e93033a07042948f2b0b92064c36286350066089418d831501f2042c00f419d9cfa307416c94f31975007e0d0819d003e0dac0d9886a834320e454c888a833b201440e8803101e135c40b4177a612058c2b2920d0aba18b4334845f000a081430e84511bfe07040898459007a0674a608176833b1724a008193159627bc1f689fb033a26f20c9c19313b226dc0cec32d05b1064e54c8abc831721e454c883682ef058c2b2845f0aba18b4334800502d61194102861d0b923cac29481c101ce116401e92f5132a0ccc0bc8b0b01b205dc0c589cd12d6088c516418b93de29040c58b0c82ef199c252817707da27bc42a818ba49e22120bbc87d10c220f41b5877c82d715942ae853b11a9059e1e4885e82c7058c44c416599921f2c64f4163807a0a0a0a4c28313de2cac7d68a5a827b00144b241359686157a089c45f0aae3b942b240e788be039c27f8aa521c5039e28f803d1fca044c0fe866f226e409c10280e6822700f47f2818102f64e1c28f88d9000a4ba496f813502261fbc09e861d25220c8c31a8314827b19bc01e845925d2001414189a28227236401e92e925be0014460876f1fca05ec0c08112826b4e1c22c803d25d2236496f851f000a499c81381e105063f940bd818113461dbc089c1ad0645039e3f7861c8067149429180331e2a00cc0b9861d050e0cd418d9252806700cc0ed80e708be33b408980050645044e089819303fa265434540e7806633b4228902b08b2044c01e831b062e0c64653814d26260c5431b82dd0506127c09a80e6822700f40198525204e114491081130cde117c29192910c3a51043f7940104121574a33925320320c6c0a38d35044a2b9409cc09f10bd044e31685250ccd00ce0198525226d04467258e49078e303a019cab9022202d4933803d08be114430d852303a2157c2b286350c5a14f4775868503fa329c8d193132a6e0c540fb80328223187493381110be217cc87e846524ce04440cb84ff02e644d4344411188be00f40fe84650fde065a01ec459170600f2082cb351246287c58883011489027e0b383d1078e39da031c8031532207201ec1050c3a11945498159261a14e4878845f23da50b41dc91b5022217148a4931f254a0c6c185830f022618e409c81651d6e00f43329392807b196430e85c908be152c30785110cde49cc2938209030a04f40a4885f00c60f448c29471078e00f2031c163013e018c0b3d5f71845018e03195fe813f302c1e28c0280c709cc04f8f6500c61fb4492416382b60f142168c4482b730d42148c308293217c0a48ccd078e2eaa0a4c3c507a22e9a09ecae50bb6052409e8c728293056c0a48c4082b7217c0ad8e3f1d2e058c6c3415b97960f245f78c3b180e09f40ad4165a61a195a0b1c27302b7027c4d34149894e53ca09ec2eb194104e629c81110b8a43c48a4830b020a117c8f6930d263e044c31c82d30cad04d643b94631035044e76091208223041430e8465152614e4a8a855d08be033ca848a2516265682082c45f020a14e4878855d019e542495292b326be179c7e38fdf2581041630d9118820707549af40fd97e64f6a076c31b006d03a67018d5f007b0bac73b403781d20c5c18c803707fa044411c8aaf00f224b409c4037827a05241b080e906320c5c07680791f1e0fa4275814d01fa405408188ef135624f4020803d008a00dc22c8455026a041418a86690cce0acc0fd84a51e2235bc089815b18fa3d7441f88e482b73d7441f89be820b116422a901509d63c4426088fd10b62a6c082414d835e4b7a0a4c13d063203b4074831700f21164225813908f203f402e413d81d20c6418b80ed00f20184a07813988aa2804470842281db03b49ca898281db0c6407481d325be0784a2a916b01d2078475e8983024e139c18a83f5030223345108fdc81d3) (q (ReplayFast.packedGroup 6 0x31f40ab8819100222443bc81b4828b012427c805301fe0164aa484bf25ea04643288c62823305e4ab2946480cf03fc316955b038501260028129009e014caa484f905ee0124149944103ee004400a806714f2117c1ef83e507b22e54a8c808303660c840dd40678526131c0ca912901aa3b94a8c4049800a0bdc003812900a603fc027954909f20124048808b032a29e422f83df07ca0f6430380672132046433f81b303760c840a241b39a22343c5d88d091a1633bc24494bc8233060c08c81bb19b20bac68341958116131c9609105225205e4376900f04a5012600282f7025203fc06a8049283a025a024c00505ee04a402780532a9213e402485fd0c5e138437684a10692131a094c0ff09f223fcaa8868b000a18bc31684e10c4e512c0bc915b05ee04a407e8b290b820a0a094cfe705222aa47c540ff89f210cc21c9102809f13e402995492926065407f956f03be013c52e84b902524b02027c195009e11e452e404f81fe556c0ca8311009e194431c404f836603fc27c8317032a014c55f80d50bfa3b2caa491a129262c1c02780f501460044a8241b389f203fcaad95510d1618bc313915b0b8103fe0ca84f9037a116422481c30c5e189c0d9868b02f20c2407f41b380a606f427c84590892070c31784e10dda114c02c80052a9206548d090c503660a4c26382f7014608320e1c0490c0e55420dec1950386554421c81bd15b5070e27c862f09c200143e192d8837b13e434480492aa205e48708606832b065431781bc832b06540dec14b0c4d065627c8689032a05e408f8c62832b13e4344831b20c20c7c0ca41b9aad655d20cac04900a613e42728f8b08fe55248d08321028a55ac22c92d8828b55440418439009213e44b481f508d60a644a1405389f205140dc81950286189c272862f009215d402941b9828a001427c94930a4a43420a4c26b0645051627c81450a4a561a0a2c1492ad60a0c27c8005165206e40b981bd2aa2051431784e100c2512c19a829105ee509400341bd837205cc00281490be20a544ca91a3015e250a0a2c173000a55ac14184f92aa218bc270862700c2456c8309197066a025417b8197028a0c8465b8990837300140a4956b09f21a24345862f0be217cc270862721fa0184a0f801708b2101a0a4c14909f206e497a86890d1618bc270862722be05bc05b88690f660a0c59481bd0912353a0ded2f5157106ee42480df244d06e605b817309f206ec1768295087e06e419a41bb82e6065caa8862f028e189a0dcd2db032d052627c8003029202d417a8319232e1a2c144832126b206e20a4c00309f2052427284e102de18bc3448c63009255448ad811f20e256320a4c4f902921a2c0b995510c5e189c47f800505ee456c9af82831652512c00185252846494c1488331064220c442c88bf11862fcc7b74145828a48aa0a4c00309f210fc0a490fd0c0e077c29c81b919da02bc0dd9555097e44e20ddc005128506e627c931305da402c3134149887e01242fe862f0c4e05241908319283e005c0e58406829310fc04680490c5e189c27c8bad0bfa512c3168293052a02442e483e903722b8496e8149023e065a0a4c10b05062ca40028003030a0bdc2b082830382052401385310b6251243dd87b90e924a4c8a089848373001427c83f9028e0c8c9ca86ed11aa158a0dbc5950b322a0a0dac81518fa21920d9c1df08b2181a0d5cdbd1b6e0f0c5ef418b8f1a13c20bbc52d0e69056e25e889902b6225c3f3813b02ca05dc3f3800d027612940c5852f036a0864673885283171f9c09d84bd110505de18d87e70276059606f889082c703b45b4415b894a001441d815b0b3604ec448415ba376198a09dc3890f2d044e58086332461028e23c84e3225224b49b040638ca611c202fc5e30b4d00f601e800308be217c228805f0a4a147c90f80630d0a186c1ff83232bda028c080c61b08ca117c080805b232a00447d740a3814626245618210814703e41cb8c7d1019018e32884c680bf117c141922101f2457417b8a12807b114422f84f915b600f40bc816f25ea013e2639548807b264c85c400388be017c0018459017a138427c800308b202f402f84e70216138427b84fb09d6028c01e804f0032005c009853b0ede538c311855d062e0c6418681c106ce459c46686430c3a438c2e485ef00c606840c5811318f2210c422898f1095044e86f8824809f000c22c80bd00be138427d84f7119a438c30e829308ca139c051804f01cf3b948ca8564809f28ac002804f0421017e9a3805e81470c6c0518003063e00f422c845f08a207f49cb80bd09c2139c28f814b0cce54d4321822518f2039a07bce7b1c6a307c7398df7084e2a82073cd671135032e73e8c23198239dc5ae8e80817b11e489040a3800600f422c917f063613e4228936880bf116401e92d8809f23540938322806700cc5eb80a5180500ce05180a11b35007e00f842908623a7200fce9908563a92001c45f02c6000c2af805f00e2117c0b1801f0226116401e899700be00cc027885f07922784449856f17d901de18d94528067013c001813508b200f400f899702c6044c22f80e70066144402f81652a6a0e641a58077019602f442f40cb9e4e041a05ec9e1112622547558dbf187e35841d281610042028405e8f7901ee15cc0f5905a80ef265c4f08d28809f) (ReplayFast.packedGroup 6 0x266a044c0530152018c190819b0a22329c9ac831d048e00d406480b501123adc55c825d04b2083a05ac0630642329c0cd8319016a16ec291958e81931da420287c30941022633985ad0c5a17049598ab9276219f40188e591c9e38647328279085a05b4279878f0f22234c044822901324c4c43840b586420c74488819b00c6329c9ac831901e6032485086870d1216dc29093c3093d014e05480630642329c9ac819b063218bc23c847b08fa2cf402980b5019203ce8d193b681934c34a6c89a8816b11e459e862f046216ec760958f0d0e0e442908c8501e5014e23d863300c60c84653819b08b2002c1188ec1072214942518fa900a6217a054c0630642329c9ac819b063214fca50833b015204048d58139016a467c131931325820324317847d0bee1624513820110be2c6c1c882d88193032455c82132a1e3ea4250413980c65284054810123560c8418c853f033604e40f980c908f211ec23e8ec10bee01bc4d441399572083c5058214819340fc4ee80c90bd50406031853f0b82160c12e82590c5e2ae410b8fa9015e016c01c84a08153178c29782590c39018e190819b0a4a018c054849f08f611f492d40a980c603640e0831d154e20ea031c321194e4d640cd8319063a086c03192c109f6467c29090db04d644b4122801521a1018e031832103360c740c285250a460434251849d2bc23b6c31781c51dba18bc18c831d0cce3a7c6a08f4280c702a4190831926b2329c10d819b0a4a148c92981730202087477181010642494ca338ee50632053c1098259055651941c78ab92b0e018c2c68223044a04e2111c84f1c56089c5f1822310be294c16f422791ba387459242238b1e164c541421d8642494ca338ee506320c7497d826b055607fca32866f071e0e44111862f093e03d400a821d0441088e76e822190be2c6c088410188a60c8418c831d0442561c41d82250c820402110c1c51131087e55c8212843b31942c0414f84d64bec10840a98642066c0a780a918aa354c2fc414f8642053c55c82670336114c55a414f8642066c18e84bb29a2128c0868edb029d086e9899415016a491a106d3191e1507d658194bf15f107be24488b7115a166c59441eb851228fa0f4ca871f190796328878a83bf20040c68828808b01144d541a784de069c8be41d795723982020c38f0f8e4474020810c83ab3dd420341cda2fe0c8a0e1c7eb1e6a1f5c4b983930cbd06f607689110f8e0e3c0ee410d9602128a014c82500520c6419b8319006a0c84328832510be1674320922108e2129444686710aa21cec426810d101500a6412802923ee0c6442f859d0e8900a6412803d0632103c42f859d0a960b341908029125e0894611890919820984133826900de388471c8ddb293e1aa438491630386018c07c8d19037a545a0e1c5ad1bfe1bec16c8b27294d040629381851e8500a618c840f10be4904104820b289e080c46b8029125e0892014cddb1cee38e46608d551bf200a40ac815d256236ba01ec825007a0c842a5845909760b34521862f08e100f619082cd08b253e42a5839710be28ec07c8319007a089419b8e6f1a26164c0e1884300be04020e1c43907ee37fc2bd95ec807b179401e41bd8b9a19049bb41bba44e0ef41d841499e7e1fdc3a087eb0e5e0cb44868345053e05220d5ca570355047e2f1811e82c7058caed41b986ae2bb20c5c093031506d601a958a836703b4624407f816e01fa0d2c6490ff5065675e85c68317025419f4149856a4d549708acb1e5210c40a2c16124b9040e08190f081cf02cc073411f8ca61f8c99840ff9f260c5205eceb50bba1852035c9d50c421f42033c5251491014e80b8ab6809f0ed49ce853b0ab901261b6859f0c3d011e3298669204e48347f583d506a62aaa01ac4f9009219546328035008e4b0201ac03500922e84263845309f2012463295410f12195456d804782f2019a01ac0490f1213e4aa0921d0c0200d422d8adb0caa011c9de811f2be9011e0248ba123ee00d432a921d0c02116c90b878909f2550456d8097015a02cc05c84bf2aaa319419285c9243e0c4431c93d922b6001452e847322f6441c0fd89a504d6011c1b3804f00a606944238c792311014e41d84911045013e13588cf034a211c63c9186806b01245d084bf2aaa487427c8c650caa487c04581790c4e1394319863729b2094c01a808304c60c8418e82590a2a03e4a3691f70416011a01ac4f90092487c5d084bf150e31940bc84e529b2189c55f808b2a8200d4062804e806b01245d084bf01162a1c27c921f18ca05e4272825328ca217ca6c86270902103caa0803502fa2afc0ac95550ce614442668053017a04cc190831f1ed203ec8bc801d01fe295c0a2844318d605240358c7107922e5a0a4c18b0d6905169468b9d023201ac35a86dd28fe04a65e383c1179104665d283c1174d03fe08a80ff0f1e1b7c35b806b190651fc63a40ff89e23a5205ec049174213e463295412aaa12fc55f81790c4e139490f94d914ba014e043804fa3ee45ec00281fb29120522024c4f901fe012432892f5175a013c232952102f206e2027c4f900924bd40299549097e194407f80590232013c033c30918c5013e094804909f2014c07f805909ca013c5d69549097e4bd408c8097015a189c059845b00ce2c3caaa85c9028a0c6405e950910be))))) (q (q (q (ReplayFast.packedGroup 6 0x82491086590006152c30780d71f26406406792fd296e098c02885ab19a63abc6228eab16ba3a8a028c7b10d660144604834117b90146931805084c732fc61094f31d09097e515825b866e033c9fe40f781ee3a02127c76f25b244120fcd3951301051609395ca815702ac30e400d801a27a432391ef095a174ca9189c2801b18ec00687eb0fae104a052d35525c210c419682b50e921ca43528343068a25cc79480a50289061e9e58186839b0bbc16482ce83533a142898dae813321eca588895000a20ec55294b10ca2547c9cb92210352130c231809883530ad431f9221094a19440d481c10aca157c1b38529158a2554413880f04460c6c42741a9800a31e4899883a82fb20fc314913e8223040c1418b29022205f41b38565038200ac002931702060a0ca1041118056001498b81030506000c56a825b13ca261457f855f056a14c48ff87cd0c6618b411190cd0dd628e418d8111006e139c4898679277505f60158005262e040c14181cd056a06a45628923063626440be8b2e839b0014081828313e506a615a8ac502060a0c316855f1246070418d89730e3e3eac4c88703165d05f62988223148904f6a8f8097132a18741438686813327dc2748096805705f4015861d227a3cc423186d9227a230404c813c805700ac12f810300061dbc96c81a908f2139c2648479000a452c6e3849f039a30da0d4c17d04be000c9ef80b30c3a17cc0d4855f0a7a53ba0d4c00302fa097c52793df0166022c0fc876f0056230446c8ec1035218e42ad885f099229820d4cebd18c505f60fc81198c3602ae05c86870d0a0a1c589407d84ca02ac8de8564805707e4333802b00fa157c2b2849b295e24fc2f88119119a08e44e7411983f200ac001807d0aca52bc2f8855f0a7a1dbc12f8103295a0e542e5831b1eb64f7c04581e480fb07e4333876f1eb6097c00189af072a126caee8aa511aa52bc43a80d32a5100ae00181f90cce3d6c12f800506464c040158a6b156601c403e82af045102668848873132901f600181a927bd01c61ca876f1d7a5772015c1f9000a0c8c98080030cce1dbc50b8f5b161e47dc12f81030aba1594493863300fa23247858f8900e208241028acd26c602ec43993df1e1e1afc04c826310be066c0d581df02c204640b6802b1c86389c1258ccc8057093c1e1817d00562eaa08cc119085a0f241e08be917f215bc13b411984ce09cc1258119079e330a139ce3b079e300a133cbfb079e388a131c19b10be3a540d581df04c23894665824b1c8109861e483c11859097e0818005205a06f419141f98caa19440818283165218b489e88db0ede15742af83b706ce097c130861d040a07e2130c6550ca20a0c59485c9038200141308abb165e2a243b691d484c3444489989f884bf18b43b7855f0aba236c081800511aa07364a381cc84bb157c0018207130d06a605994ee82fb0f0c216834d17fe49fc0d48f7c82db37f46a68bf08207040c865934721320e3c30c891721961cc48ad828d258205b48444103800a245c08190f1156203e2081d0cb268e1794865853921e2157412e8103261a235420d84330b4a23340be80ce84bb3b8c2ae425b8382001456589e483f307e430d80fc84b31114341850a84a727a48318a3c84a313f459c424f9b0a38f46ac919d1bf908e60bc817b25e908d62c987b4846355cc241824484570c64631422988d24f7499642278ca2199c28f921e81ab03549304223856e218a110c5f3054a187210ec6490a99086e29c9099229e1da2087c1d30a72426437f8387021d085e125824f1b91083e9c1840683e715f40fb41dd9cca15bc72b41d7886e23da0cbc641120506362c9885e82eb3ee442741738bca040a0b6c91721960c1c398413982b61ac204fd4d701d2217c04f83c72b2902fe05780bf1925028e1c78565213240b48b580a303b9048e0fe88f082234d1c0b1410d8e663f12082d44b01f9040606f831b01be0404082832112b5041614185ad020218ec32492ff0ce2237c3968ece8203151457a40f39e1a3b9425040c9920a063456040b59572066c6d2834701be4802057c0a1254102a62e092f30b8902268608dc726c2127a037c4411e11018e0468fd080630c840cd831d26b2014c01884bb24420c840cd831d26b2014c01884bb06320224afd806f1f52018c6539013015202bc001838f1c3502be18e832100a602a402180f50f860e6c22c8c39015e3cac2df40af943a16e432993c2815312ec42d4089863a0c840cd935900a600c425d808902ea267477192cc81130c8405b819680df0c840cd831d26b2014ca9a803080a724841d940318642066c018845900a600c404485c906420c6403780632922066c001831d0a4a485452186330b8a086412e81c502090226190819b0006018c18e85bf0c661494521406f80c6014c01883210336179422c80ae806302240e5808900c6014c0548fbf10be00c4190819b063a14940378ee51572394c0eb40af8642066c01a8063194e0c6418e91192b1e1dc42908a4281530c8465383190676014c031935903360c74292900d015201bc7728ab9044101be086806f084502a68a4911c81130c84af5405380c64f041908ca703360c640298089067602a40578ab910be2c6c2928110815f3ea40578a8f00b502a6190935903360c6418e8a430192148453192c10246) (ReplayFast.packedGroup 6 0x274412a8297053a4c344f840f7806a037414180f715b253942f2868509fe1be422c8787011a45c207bc70f0cb20a0c1b881ef1cbd037607b80e701ba001432a86430206000c4f895111125040e32a889301ee039c06e86550c8639740028a070b320b6a07bc0dd01ed038e7a081b711250376081810b01ce00d40028651262e1954321888d112611d473182b51cbe2c243f285330a6a15a407180dd0e560bca085c65115be0514073810b000600d40028651262e1954321828302be07440e080bd0f2e1a9c10c87eb0d323cd438a897f0b2a25cc4f8415f81ce042c00186510c8618b432a814d0cbe1f5c00293170fd505368a78a71036e168457b40bd8cbe1f543ed87130d42338c4a780bd13e10516085862d2609042e0738035000a194498b86550c86042c59490cd13ca4d04578410b800a194498b864321ce00140a280df0642042c4b0885f0fbe4be20a2d2bb0217397c07386550ca2117c0fa40e78206039c0028651262e43a2082d0990505040e328889881ef194457340ed8bca040c9b7817281cf194439e40d7918e1892067c637248653a49fc40a3820a446204fcea91d5e13446c5409d887e013a04cd5cf23dd01c657d8688809f00144b7840c808f1ff49734009800a000c51580090056027c22a80988013013c00190b1008e013c0c0817f02f623640018a3108aa27dc28280cf001e005ca2a93c701f200244b692bc808f013c0c0817b0126011c46c8a2b00060b4c96f809d0fde45ac4a6861d035a01c4191902d0985027602782d3000611a43cf940480fb224c028c1871bf5013e0278071014602740278a2b0146115403e83bd00a201c432c854b0c1e081410386690c5a15741ea8c111cb253cc65940a3800a28ac05180d701da260c9de832281af013c06b82050cd218b42ae80a303c223640fc804f01ae01c4051809f0006097c12784c281af013c03880a3000643c42619207049d028e027809f01460cdc54f8071055e0014515800309860c6c04184690dc606f2051c0a3013e011c6ff805111b2013c15381f71456000c04180e7296e08945428dbb0636511a051c04f055e01c405182050cd218b406b40e79cf239d40c3862a81af000c91e84c311b611a2051c0030aca48f495584c280a3013c0288071896e44da028c071009e039c04f938902f20cdc15392b7153e23640028a2b00060144460876f1d823af400d80d701461e7a028c07101ce014204fca2b0006027c91040e79456000c51884551f260264518804f27120cdc0bc89f715fa001402782050cd209944b6409d87be1592038c04f00e2081489b856507be28ac46c804f00e208142b2913725ea0e8c153804703ee000c261838f019e441404194b71c02224a038c0030cd219bc316855d00e20f7c26140718cd218b42af81c125ea001400188db019e441441d94b72622226a028c0030985013e028804f07ca039a027c05100e20f6430e843928ce4834027407180a218740389347013a042c96c85e501ed042e0288071013a000c20d84c311b2001451588c11d82028c25040f780064f7c9d080ce813b11541ef865c80e32364a78861d087228ac32c80030a96183c03885650aba426487286330a7602741de84551d2603dc18d93f70216500411294b704c5042e5158051097a1154001809881ef027402884bd08aa28ac0018099000a014404e84bd29e201c42b2861d038217240d094f100e242642b281c10c3a014404e83bd097a28ac22a8e93087250040b587ef02121574319800501f218d406b80f70c7e014400184a5150a511c7a940f78216001400186590a96183c131883b1f5a52dc093884e813b53c403890e521321574028861d1456000c261802b27ca196c1f993de80e301441ef8a2b000611dc332809d21e24ff403884c2813b01441ef861d087228ac001809d211a183404fc02b0985027602883df00060e3c26140518c3a10e451580030c1e44dc81386670cde488410481e10c5e18b42ae8f911dd601440a687ef27ca18343768109033e09b404f809d27be52747b8409d800a488446c86590a960ef451889f7013a31e444988951ec6226a04ec0bb013a089418d814514d252dc6e0409d8b561eac3aa8f87013a03dc1a087c118dd03de64693f1191d02762d587ad0e3653cc04e8bcf17a246a48b4409d82be0d0404e8c050b7a300a04fd0270cce18b42ae8eeb0cde44dc104861d244201443f7810900064f940cf86ed087250045158f9103f619642a5860f039203dca6b809f077a53cc603834117b5027e30e9027244201443f7810900064f940cf866f226e07ec21c94010412535c333862d0aba1bb477580f70c5e13840c9827710bd014681386670c5a15747758a2b0cde488430e913703c207ec10488d9000a000ca8a805104e609d480d907d018e005c133914d279e4b049ef88752742027a13ac27300a2199c3169515204e157477592210c3a44dc0f0866f03f6082446c800304ea45343b793cf225a4f7c91288752742042404fc09f04ef52dc25383c514d236ea13ac0510cce18b42ae83672442187489b81c111b200142e48a2b00063dc44b8883b03420c6c981880c84e7014442f4267945609944b840518cce18b4a8a9221226e00141de8455146256dc4fb825f02420144132c31b01f1014681386670c5a15747758a2b1f2219bc318862f226e)) (q (ReplayFast.packedGroup 6 0x3482089c10f185e22441b7887a821f043c08984d10251044e1308c34821f30a41e08c3081af483484c8058810f021c22d40d58636561201ec03d2442147c47f85c90976001463c80d701aa461c42340d7800a20ec8ef8035244212ec0028c790a3e23fc2e484a5111a1c9c3bd8cd701aa461c44340d5a442147c47f8439175a19443448029000a11940ce403d904a00a691080d5005208248fb402981aa076c25d80d5064200d425f8651152200a40028a4d231e0c6416540298a3e03548fb81fb097e12ec06b826910be091c002810f244e00a42ce8593108e487c4214029800a12ec91386510a3e1a247c984bf10be05b474a883b007a00a40dd8c2f1ab23a3c0f68cc6821f12ec00280f9097e147c06b885f021e2edc69183c31a4d043e25d800501f200d406a84bf0a3e149406b88ff087209a442f888d021e487c23282ad063208e463e81130b26224a089c651000a2b5c473924f11e5043e28f84bf02260c640874113a8ca194411540d791fe10e418c812281ab035c154922101ae044c04980d4822712fc0f58651012e13fc3448a5108d60ccc19081cb021f091c08740d78ca2044c135814902ca23fc21c81130ca209ac0a481651dba12ec5d688ff0d120a6401a813b066608c47bf8145293211ac06b813682cb00d427f825082934884328851f02921a220a6c8171026202c26988088293022c0468319066904ee04b917125dd044e91084bf097649040898105027300d4328822701ae0842091c651000a57b2089d221048e116418c83210396043e00284bb006a2234328883b109e00a4927887a805320ec25d84bf244e00a44234105897e147c0568a2f08d5040644884d3112902a681780a881e30cdc112807c8153226431d800501e24d3409d80a9034a129487740f181c62262054c0a9070a127408986b0815304e481680a901c7040444840a981e203640548a45238e27ca054c31b11320a0c1c2909902c901260b88156808300440098548806f038c1c08049000a048c0208037072a0412020c7c31c1d00de0a48123000a0c8c02480e300820a0c29c810f006e053405495470b4a23520a6c1af1d8251940848194821f048c32c8ab90092001414185392902041442f849b021e05344a0416b886a014a020c123000a01244a48041094a0e3c3cb8f40829b0ecc2bd843b2231048e02482830cb2048c84c88d9072a0e0c26493ce8247196455c814900920a0c09180e3020a0e0c1ca814d279e0c6c0b5935f04ae4664769886682d714e4a1a80a90a3e1cda0a6d50700910416082804882931c3c0244123a05a0122071c1d1009100de0248003029a217c07181bf009214e4982804921e2052402481230cb2053400681fd10be000c07187a921320d9c8788003001a106c88c93fd0b9200dc44686610faa1f4c3ee87751d8e1e649578ad50a3a44ec48a4123809214e40a6816b2a12524442f804900060534071800d0f5219843ee87990d3a0534024800303a2070442f80e3000a275c091927513d105ae84c80488247053400680490cb2000c0e881c110be038c00289d702450536024870f009200ac141853921e2236c12d80490506196401590f1029214e446c876f11823b0475e93c8829352442f18ecd0d790126448885f00922244121886e828b17943424135919226aa087d4832be20f141e88c108217523c91941038012119a05ec641017903de2cb885e81db0cb438f87211d8e1d049708ad30689037e25d838f293a4474251847d15d641f205ec0bd014903062bf917500320ed2052cf3f0ce21fdc05240bd8c7a19c43948f3f0fee1cb4325852b1cc64d548ef832d224a3d0c48680c10bb2175c951409b8c821fcc0a440998a62088a035c63d1e2600144f78fc1000a477c4f7400d85060514006809901360374002806b00f602f2035c00d0136051406f80990c9201ac081918d021612a4577890b0e860a7418c897c80d70514006809901360374002807b00d602f606f89e915aa2d244958b4501c21654936406b8cb201ac05e8935221e07d205ec21d00d7037c4ef89b313fa12a49ae400d83a207048c6810f001a08ec0a280dd0a720a6c27a81d30389003632c809b01da001429c80dd013200349af90710bf643c409a855d268e07041b383191d7a192431c946d08e6579410d88fd0cc21f543ba848d029a02f2006d0f10382001404c80ed00d6026c32c88fd0c92275c07b9511001901ae32481450466196404d85390c7607440e0855d229e0d9c8f794370e0e01ac408409981ba026414185f5223205ac78889c082d722e42fa9267269a48340d787bf071a07341be40998136040404c4145863605120afc0b30421051604d8101028a02663248098828b07448c681c1021f026c00282e11b9a2102085c659021651342ca8b488217196425481f51cbd040e06e807a81ef275c4f840e38956546a04dc09b0642040c0858e5f01ee0a0c1778b1505060bbc07b80351196043c2c280e2821719240818e5d05061654177889282070c6c04d40f781ba539401a82830bca1164342840309fe119459c409b81360a0c07b800506460374aa781032afa1a22081c283013603dc002832301ba553c3ca409b81ee0bf414181031cbe001400189f10a7207140e0863b0f2e165404d836712a6274c03588e88207037c14181c50382001431d895111ce) (q (ReplayFast.packedGroup 6 0x4bd47908f3b013a2c3c114842324820b64193884e8083488403d402f80f61944333807b0ca23d6c0048a17000a52c40178a6b009e56248289457008204da027c07b142e19447ad8b0f20c200bca868a6b02ee2a9419a8239006704642078009000a34fc1b394b110be194450b80352b2200a40e087e9048e0c8413482b3006600ec2f6883b102e1e9c409403b97be24246494033a40222943d3883a805f01eca58800520c219447ad80a7005e082c920805b0022003c0098e0713523f0c0628322805f01eca58849320c2285c3288f5b161e217c053888d001200d400281ab031608a408c81e5009e108c0488239030200ec2508a69064201b41208ec1034600bc06b80331d220f0c5ff8bc318162f3413780af175d00ce1e4810e805f00cc017810f079e06c474684d11b0500be74a8e911a4e390c06a8d5f1d363624214802f04de1c2a01dc03b02aa3402053c07b0ca2037433383e5142e01ec0048651019e04ec06e8f5b02be05cc631809922fe3fd446680a701f6051410881f12b6d05164d584db213e54a207dd17f000a004402080570c4a0b2c31c821109b62a8c84f8156814f00148bc80a701f60514108415f82e2026409d807b0ca2037400280cf02e6199c25280091eb624f401a8a51274e118cadb89951e760c94148806b042207040af9295147a401c129417182e601ec04c813b02e255820b9c07b013204ec0b882390a0613920afc9190d46077c20a89c5109d037603d86510cce01ec09d803501ba3cec830822881bb285c03d865102e611e40bb80dd0be63fd40048097019e04d4466815e82ef3d7c3124173806a130a06ec07b006a03720b8c651000a25bc0ea413b88ba115403d8651006a05c409d899482e352bc03d413b8cce0376ad184c2819f033c22a80cf00f6117432880350cce130cad1813c819f01ec3288a17000a0374067835f076d0376155807b0ca2199c1f280dd142e04ec1358211236a05160088624827701ec0e781d9027608e42819332827701ec110865108c63fd404b40cf806a033c03d800910be08a41cb80b31cb5033e04c807b0ca2002450b8005064211e4ad18f372876138c06795bc81bb026403d86511fea4bec28b8e07035e037497a8503027602cc16b40dd806a026403d8651106611e406e845525e1037604c807b0ca220cc01a85171c0e08b4363825922b611fc0ea84e4813352c403dc09902ca06dc06e81450c5a01ea0a2d2b30b4617942df92b3036605cc01a8237028a2b6480780e70a0656dc3744145a56608dc2f285bf036655bc34084d928f503760db809902ca17942b681b7013205943d084551dc606dc04c816503c600d420480dd05ca2bcc0a240d58586389a04cc19101aa001404c8e9f036e285c0e580350c1e05c40e6819d0c9e0adc0bb8dcd1e7e19c4a5491c50e5a1cec0c7818905e23ae414294450e3505c60068f4924f5035600280991d3e06dc0e94099832206dc50b81cb0a6216b4002802b01ba4c5c04c81710392035204cc02b142e072c2988005056e193c04c81950221026650b81cb000a4c5c06e8098832b4c5c0cf8177090e3b5a0c8c1b7000a285c0e581a1032a190415a8929001a00ac0889113032106de51580051d3e00d40e281b72aba06e20f0ca171d6e4acc31685470c49074e0d094ff02e1074650b88d92bf906966e48c970496373a0bbcb0902e101ae002893d00d6229487b8b4682730db40bb4035806a009422c81a4806b009401a813902c900d601a888d004a285c22f81cb07da000c00687a510bd04e62078003001a17940e98371027207440e5862d01ba12e42df948d10bd074e2f2840f006a074c0a286872af60c0a0e9c40f006a17943168655256616fc0e58eb715a22ae407e41d1806a17943b881390c5a03742df8a25093904e601a861705ca539409c40c981923d0a08ec11d111900360068b208193003406441cd801a13120e5c00d165107260068f4e838b00349b641c3801a12ba0dfc00d096906f600684b28377003459841b9801a29120dbc00d163106d600689f2834b003455d41a1801a26d20cfc00d130906760068998832b00344ae4191801a28e20c3c00d132105c6006895682db003444c4165801a2cba0a4cd811d0a134473e40e3a77a223201bc47911190036006803701c62274006c0e3001a191457a863b03850036006889a827308bc2f48402826f0b2c31c4129a2522232089c7a30c710436270888c820b4b0444640d7874a224a06ac2bd10a1029eae99450810f0054ad2404b9e7e19c46e687410e76504a01ec10d065500a68798211037226aa012c029004a488425d800504c900a601e8035004a488425d800526a63c0425f905f0a3e23fc21c86510d1200a4a37804b0c6a021c6488ee329e241c402c4087800a03e421c851f0d12021c063836302aa4184211846a810f00140da92c306c6108cabf404ba78618e407d8011059500f601a8025244212ec00293531e02468401486510a3e23fc0418009243e1794ae987470271009601286512442147c47f803d0052020c25d80d5020a029c7498138804b001491084bb0ca2147c47f8439007a04cc3448325175a149425f885f005200d4446851108b2021c7c8924129b2116c18d81590472213caf6840f000a20ec06b81ab022602840c886f50d5e1d9c0259391004a347c88d8d1d1432) (ReplayFast.packedGroup 6 0x1441d888f0a36213a011c16d0006194c2388019023e29ac3768023016a234408640238006519c01f802300ca51cc093945680cb000c0b6865328ce199c002910708e20064772811f0336126c535860f29a2159c2428091244a05e4207837f003602ec09080d32ae60c8c12394f9055640fc112812b00ca46a4792827105421c6c38c87010d6e3e540348ca280cb32a46cc906f1a09008e0b680030ca611c400c89bb0cce3b9408f86ed28ce47d40cd8005093629aca68803f0ace04940618091244a0dfc883801b00460b2418c8a0d047e03fa011c1590032183c1918247066e23d4155814f004607ec8d4812b1e4a09c415080650e2e32ec8d68cbe82572f9c0b38df4818705b4001865328ce001401f80c32b12049e4758fdc818705b4001865308e200643338ee528ce066c002849b14d6534401f8109104218e41648126807f05b41c580030ca611c41c8846714d6006491280432162017c376810d28ce001401f8039001e1f8409386e50636030a093d473024a238c49280bd123504965cc8167173d036e18680b48007000c0b6400d800a02f441d4003824e003409283df071629ac00c80031dd6224c44d888f065a3d6c32180050256511c023857901ea031c06d810482570cb431e801906360cdcad68e730ad60ce2093c00d00122242092c00d00120494448400d801a225a076c3891825003600680f7112500360018eeb07be0e24093800c80a300dc24f400d95ea1904910800d014a2d8a006c0a92442183c9838a1d23a20cf415a88b50b9e0cb43fc81e700a1000e0018389001a03b454b81278b1e224a076c45f148d003622f81ef0c8254d406c858a80070034a9a80d909760094002800301d904960c688928007000c449818d13d61c8c59140ed91260034002953501b212ec01280f7166603b48ef89f0801b072c00680f7000606ea006c1cb031a003208cc4c7054619a2088c4332a61043e21b90b2820300dc08640ab815e018203cc5fb015601e459b404d877a013207dc3bd0385039e1de81be81bb0f0c42f40d7879a217a06ac3c110bd033e2ce885e8193133428740c5899a04b2061c4cd02610306271888c816b139c44640af87fa2232055c4011119029e092888c813b0fe4446409989ee223203dc503111901e6280888c80db049c44640318062217a035c2e30419016600c8eac80af10cc107403580320162019c29303e500be0bd80c2805706940158ca5049232aa015c2171289008e7198d7709a238da00cc019005d00760d5885e80330c6400e8a1703c20c6c00c93010c4a0b1c011833305ce3dda011ca170c4a02ac30d951f00221fd40e886051d6e00d409e8fdd2b6e26e4059885f0182414401981aa803300740f0865102ca001450b8319006a039c015862f06362a940fb801100321fd40b180232b8200d442f922523f60272011c651001a285c0e580352b6e217c2c980b4803b0c6403683330126022c0118057063601ec97a8503003a19443338009261a00d40028f5b08d200a4488821111c22d4200ec31b000a03e4036833300f64bd428180570c3a4c3411c8651142e024c33390a712f22a1c00485c9000a00d418d802302b2024426183bd08aa1a3c10881c121da01e403581ad003a0014446814d18f62e643888b9f19ca09f466a8c69244e210c34a87af084e1e7203dc05700462ae410a405780da186c05583330d1618c4011808b0122075c18a805721da084c5288ab880af01b4199861b0d1602ac318808b0122075c18a803501ce00ac3178a510046001411d85d5043d008e03683330116024450b803500ae186c52880ab0d1618bc31880e703ae140c18a820b00461dcc77184a123420262011c1cb2a6e0064773802280af01b4199808b261a0c6c37e80570ca2199c97a83e50a064e9c02d8ee525a9015e986806d000a285c0e5816500ae115442f807b001a164c0da9043030d027650b81cb046a003203dc09111b2260c11f887280af01b401a930d244a0f6c1f283e10666022c0488abf1eda01ec04c868903ae0c5402b8364813318bc24e80e680f7024487689b080db2a9403d831900d901ee986877301723e2a036c0991fba00d418d868f2b6e3d340368a510452023c04e807b102d027600480050636217c50b807b013a24c4480869b0271027600480050636285c29882110eee01e41da8009000a217c01a81ab03be48042c98a4b107501ee00486510cd2199c00280350636285c03d888d042223bc261407b8ca20014266885f042200a403c8a031e160ed40958c7c80db00d404c95b710be285c0e5816500f602e404e802b11fa01b204ec00d0b2647a4962407b82ca3f7401a831b142e072cadb8005132a025c7c593dd20ae322c4548685064a039c015807a813300d418d8fdd2b6e285c00280b3132a025c7c593dd20ae08a4454868503960594192862d01ce322c12e807ba81e3a7c44683ed019101b650b80090221013e7058e0509a235d2020ca810942130a017c07b014e2234017809900821154004886f020221ea020c03500f61944333802f098500ce90095df14aa077a017c0a700f6194401a802f1db22a1cacc8c62805f01ec3288669142e01ec32880a7006a00bc97a931d1e4208e4020804f14d605dc3288f5b2a1a29ac50b8b0f006a00cc114404f80f6285c3288f5b10be029c01a8099005e)))) (q (q (ReplayFast.packedGroup 6 0x2360048067021902160ba883a81070144076810480e727a4453809b115501c62ff84410315003e012800e804f000c1f34017831610e401a400f80e2061a006c4390315001e0468073001a0424049800f0256041c00b83bb002a02440fb808b20323e4c80d945b23ce457c0b480191126009c003822503ba0c6c0688369018204b44924079824a04e2039c00f025600240068005289e0424083811b01220aac895405981320162008ce9b1d4613446c4400f801a041c00b800f002a04240ac80930116024480c8f9320360674008815502be07dc30583bb01060c6418d807300f1020e00380fd11ba39446078d071c92367c217827f0042021203cc00d0212024c083801702aa057c1dd819d0122182c00a81f72032406c8af836901fa2052008c12b011a0034a278103020e0054084809301220f740fb860b0261003609588930206226c0068009000a00444f880790b921744596810b014501e615a832d142a2a643de87f8802301e40068103001200442e780f700c628745c980c480f30034004889700f219043f94079800a0034046815b0c9600244f889db0b9e0cb420c400d80f2003444840798206226a02cc01908ce02bc03c4011810602340a78005002252e4002808d029e004407c816900b100460738083011a05a4008811900b2149409980250a22064c0cb40e7804a039a0cbcc0f1a8e41b46cf4119811a001441d8083029e03648b281970b01004618d8010810702340a78169023100460da808d02d202c4009814f02320edc00882070402009419b92410642424c04180fd11ba374c6588e15049a20b20dac025066e02340b492410166465419082250d3d06ce772857083634e8485a40db98c6024c01a40cf838e033a005c011002a407411d800a8047036c01141af87763ba40b6c47b0939007e00f816c804b00940b64123824605b206fc0df02d9047e08f816c801300240b6406f80de05b20d5c1e902d90696593816c83471b1c0b6405f80be05b201ac03502d9068652f816c833f2c3c0b6419da98205b20ccca3102d90656169816c832311c40b6418f92c605b20c6ca6b02d9062e47f816c83134cdc0b64187a5ea05b20bdd22102d905e6814816c82e73cac0b641719e7605b20b4c4bf02d9059e333816c82cb19940b6415f8ca605b20abc65102d90556334816c829f12ec0b6410da04e05b2073c31b066d0136026918101cd0256049808f012a10dc086414da73a47920a2d32302d904f67538eb116aa311a066c0cd02d904eea9a816c82734bdc67540338066187209bc16d0ca2062c9754103a3ee05b203cc079020504c607e8892825b13b448c412ba3ea05b208dc0151406160208bca3502d904367c5810082072d3423340ffa24e123c2a08f5f14cd037618c831b03bd009e2b3956d004d032e065889a81af03fc06e8c1b01ae39ca06ecb4b01ba307a07fce6b18322d5473440ed8286066a067c8b514b222c430988ae819713b4447409998c601c481a90b2811b19bc0b6408782da28c4081403182da12ec966808702da0c7425d80250062000c20d85270112116404680990632534411280ca811b05b401b80b5293a2c9c24e408782da0c7425d80310a4e0224067808d006e021c9e08a42819f05b425d80cd80124b2c521408d82da0094a32808c819300dc057805d018f02bc08040c581ee3fe204cd4c90119012e320804a80e342cc03889ba811b149c72a80c8810f00dc08280b5093a02645704065818e51ca02ccd1100b234249ce8d0b02ce2ec4059950c80b303546ff8d0a809331146198bcc807f0e24a86808d041243c404792670c0e14241ca80b124824f4c1358203000604540c3808d0d8e03c2011c10d016a034ca2e401fa5ea4bac02c80912165000e001816d0ca611c400f800901d9007e0b6801f007e008c00186531dca519c0248095011e024c21c93370212150482688210af2021c08d842108963ec419082b1018901260b6801f007e008c00186531dca11c403286350a8615048268579010e10840248127021211bc39f8a0d011a0c84062811b047903162bc8135005601de41780cf105501262a0811700922082032c16d003e00fc01180030ca63b9423885830b120a4c7af800500ca19a403b811f1eb6186c0fd831b048a0e6c1908421104a00ae5ce81670055030e61081671ce9019606180650c71030e1bd943e80cb006c9e780d3278612f403380870842055a011c00302da194c7609467220d007e00f800302da0f7c813401f82da000c3298471004610dc0328495003e006402f86ed00b9007e0b68065092a008c21b80030ca611c48f98b272166007c05a406582da409c0014023a8ce05b4001865308e2066c032816d0006194c238802300d1019600f8ee5020a04bc061806502ce36e42688d6c80cb2f142688bd8803f519c0b680030ca611c40118467081e066459391f329a23b14032810f28e6031406680d3018e18e4294853f1dca01a41d086090b0e030c18c830f061219a409a80ff02ce4de40ff801e81ff2e045ec8bb917a6133c174401f82ce498c0158d3b003e36a46468e2902d21c12061cbdd02ce36ea032c16d0006194c238802323e63b14233837f164e534401f810d1de61b24858808d24425534252806900ca01b44f14065800a04342759573064609ac0e0806480d34804067923a80cb) (ReplayFast.packedGroup 6 0x1c01180b52896000418c800d001e00640bd815b003e006c1c78012803705ec0ad800702ae05dc00d402380020c64006800700da029c184850d02e200bc0ab801902f6056c00f89830035007e0ad9410803704d4014400f80020c6c003800f015e1272007c14f0335001e000862f0322001c18d819a800f18bc0b3815b000a06440c68007001a05ac009400d86360002003c62f02ce056c006808b013e4dcc0008637012635ec0c6808d006e064400389bb23e60c6c30e87ef14d2030401e400d8c5e059c0ad808d248200140c8847b031a000405989370c3a4f7c54981630365001e3178191006e006c003801f001e043c006401f8c5e059c0ad8019032247ca007c6330c5e006c04f858900e6064401b8001001e42cc1988035012e1fc402a8ec0803718bc0b3815b0c6e067c0388d7a800f18bc0b38019092e056c01b8191031a000400e803f23e60c6c087920100d248ec2f0818a8003000400d8025000e28440434007804600141918001003604dc00c81572782076c09f9309003e036c312800700f60b5a01cc84f00962092011c01b00020094020401b800a20ec0268043000200140ab9453007600e41cd802300ce159c3208019004a29d40bd924100e602c4a868051013e125424d808b20c2553488380471066026400d8a0d023a0124034826b00ee318463582eb192900ee000800502ae0134a2983670046019c0218019004a05ec0288495220e04dc23391f300c6000c20d8421081e0e4404c81a3016a006c42780d3023a40fc19182d7048e070401d855924010136011804300020064012815723e602640268037025206844ee85772785013600080250032010c0268023000a01442338067003a055ca52804726e6161c2e485ff057611bc10880ad0382044c2118069240227b44524051800201c4091404d8002010c00c8025026e2ba2024c26b022a077c6498d951b3a2c5c6c740478c6a53a453340238086000400c80250046119c000802502ae011c190818d07223b944d581770053045c1084023809200040bd8043003200940028157033601342078047031a05dc772813723e6000ca68841b0e7e02640118211005218e40e082470a52021401d87250aaa4802026c0010086006401284668093010c1b38046803f00040ab80db004a02640c0801e808f000400c802502ae04dc8f9806300b2181c0d14043828a0002020d02d010d00fe9408086802729a400e4001866e0004288801300ce089491e9329202200fc1dc889b00860104276810528460402021c0670a22061404180471125010603e8e751d0a3be406a8e6c8027004c02084eb0332089444d864d0cf61fdc97f88908083004c0008337044a056c0b380430c5e000c24e402182b60f8402440138002144419b804100423c3477280b300b604a4009905f044a032c7428e6d01aa39d201ecdbb1b8203546da402180a2000ca33804d0936010400280010a220cdc112884f107601f473b8daf1a32308c44d80cb02c200844b3803d155a4fca028c041009a024419b806f044a014402e807c80a3000428880cb00a2511a03ec0c31d0901be048800501a2007202ec00501a10146082814b0251010611280010a2226ec01b80c7009a024400284372bda3fa4020801d094201744b793dd019242c40008337288e03ac077801b1ebe441c3f7807c809b059c317849d0002144419b80c700060894021c1a91d0100061128337000201344478067090a053c160814d016e148c02180510946127c09780a1018a543403740c59cf639fc2688d7c814305bca0d406f837a1dfc7c3806f16aa39d46a894071a2901be6108bbb280e2eca021c067029a010c062404d80020cdc447814f0a4e04ec03780c51e1a000c6118e8116aa39da01fc15b015e0122000c33702b612140b3862f0af2127480d803f00060f847408d55184636bc07d80a102ba1dfc0268f870001034621a95ec818f10dc858956900b90126024849c818b3c3406b406f829e519c0b6806e8183130c06580c7012a11a2013c15b035e009a057c03f093e01263178166807f019c7758048800f00fc003406b80d6001a051cf0b000d027e101800681230594003408d8416001a03fc1ff000d01ce10480068093012405b909f2a7e0412024c04306f602a408880430092059c316815126b205ec033819b08be3e02024c04302f602dc001909f2a7e012422f819b063606c411281488093059c31880b7000a019c0bd86032a7e05446538aeb210a07dc90480f08087010c002808d00e60e3c7d4809100fe04bc0244091a13e0412046c14326c101ce0398fa9093202dc20d8003213e54fc00880b480e73ea400284990282290c0a180b500fe01260018011813e01245aa801080cf043480b810d0a4a01cc3f08073021a130c048923d2652057c18d80670032404404680b7262604140a98005084625bc072408d821a48f40338019202206c418d8073098640640488005011a057c24d94531afe12541c88153064204d4ad380ff028e038c58592ad0312186c0018149022a257a033c10d00e6019a015c02b02290246039810d023e019a039c09101461154086800502b6023449e84a5030a01ca051c1ab0219024618d91d3000a0234086815b127a12940c280191ea600140ad893d0b663d0a039cf53000a01ca046c0090a6e02340c7914f23a5)) (q (ReplayFast.packedGroup 5 0x9406f841b1f02033a00bc00f001604ec80d814f000e12740018ee5004a006ca338011002e04f40028dc701ea02ec5758e5508d642dc9d081f729ae03a45aa842f17862f7c6058c0d2545006e0058011000a053c22c80cc802f003c005814f000e1274772801128ce001409d803115d6149c04487c31b8e395401280011fbe06b4147823f032a1f12008c00b032218c40a7800f1caa149c012800108be004400b8fdf0f8a001418d808906290046005846108be05cc000801106320b1200bc199001e002c0a78007093a3b940c8863102e604ec29380010022001487a800d01122bac035821123222c12008c00b029e001c24e845f0332000c1b380250002001418c80ce80170044005800701e50046010800b803637fc0088091003a006c0058007000247cc2338063021e0c649df801f02ee005c10889490269007e00d801d08ce103c8f9800106360044005800f003e008c24d80128047006c00e800b23e6043c000831b001e001c01f84a1034a000c5348022803f043c000831b001e001c242806528e6128405d800329a2032c6698dc120de34b2008c0050016001c000817b1b8e127c4dd801106364d8200ec01b00020c6c013800b003226ec007801d003e000c0658dc0804f001451b40239b8236fc2688d70803f000418d8a68803b000418d801b001e004a008c01b029a006c0058007093a000c01180108037001c0ad849f0016000400d8093089e0c6c032815b02f6059c54f8631000e12740008319062a484456491908037003c0ad8007093e059c80d849d001604bc0bd89bb0c5a000400d801d0636007c0c18027060e1712013c01b0016056c003849d00060074000831b003e04bc0bd94670fde000418d89bb001e187403f804f01963accaef8dc0803f000418b800102b60c640b38007093e066457587d9119a00cc108401d800e056c24e8003025e0d9c0b3862d02f602a40cc800108da0c6499383170b7e033a00dc15b000e371c24f800106360c5c9b0400b800e000400d8105020201b4053944b003a056c05483e707160dec0bd8fff00ae40743ff93070015007600d810128960004082806d001a003c0028095003e008c00e80a30102009c18c80ab03be0c3c39f802a804f007c00280230102003c00e80010f3e0c640ef830f0055008e20d80870281007e0038001093e128401f8091083606943cf861d061a48b431c401b812a0034003800f00020c5c01180b52896006c7f4850d0a1605fc00f84690332056c1f38dc7093e0dec5708027035a03642dd8eb7107600a4aef86768053003c0008dc3240203742958932803f000418b80a9019202740b191f28037) (q (ReplayFast.packedGroup 4 0xc000883b003202f444d400391220024000c0031136002c0008003118a001c0028c79107601d419688bd1ec60292005c005013620ea003c0031136001441d809b0006001441d88c5017a22c2001c17b094a001441d8003000e05f4070880c800704cc0014007800221ea001c00510762034190831b00710006000800b02f200440af8191000e128403f82bb2bdd00060018011001a002c0af8179000a001c000801300be003c4888a8f0942278c75e861d024218e46139288801f002c0bc800302be064491240038002004c005815f032200648588179000a017c0308101002200fc006800f000e12840b5831906ce3b9400194d1002a515ca398079102620ec4d08800802b00340058179000a05ac09380138022002c0af8191007e00340bc8005001e001c00082f908ce018c207831912222a3c250816b008a4efc3fa8ee5000602fc4f18ebd002a18e429f823f0056077c67c8d9d1b1e324c6cb802d082e069a008c00b02f23c34005815f032200340b3849b001e05e4002801100a6004a008c00b02be059c24d8001063205e4002800d0f860644047893920be10e421989370b0e108c03f93de8017000418d80110016003c0a78e550036007423580b9002d007600d800f0016053c003849d1dca0044a3380050062000c1b381731caa) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33305 : (runProg 6 (evenMask 217) (s33305,get4 s33305 0) p33305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u32 := (R (R (R (R (R Z4829 u12 12) u43 43) u76 76) u96 96) u107 107)
  have good : Claims4 f s33305 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4734 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),Z5399,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1911,Z6830,Z1911,Z1911⟩,⟨Z2869,Z7615,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4862 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z5676 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6928,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,(R Z7792 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z5007,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5785,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2441,Z7103,Z2441,Z2441⟩,Z3501⟩,⟨⟨(R u71 Z751 71),Z5273,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z5969,Z1744,Z1744⟩,⟨Z2659,(R Z7368 u116 116),Z2659,Z2659⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4770 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z5522,Z1030,Z1030⟩,⟨(R u104 Z1963 104),Z6853,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2940 57),(R Z7658 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4883 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),Z5703,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6967,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3335,(R Z7828 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z637,(R (R Z5026 u43 43) u107 107),Z637,Z637⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5805 u43 43) u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2487,Z7149,Z2487,Z2487⟩,Z3564⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5302,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1764,Z6720,Z1764,Z1764⟩,⟨Z2683,(R Z7446 u28 28),Z2683,Z2683⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4793 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u69 69),(R (R Z5555 u43 43) u107 107),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2021 71),Z6878,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7715,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4900 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z5736,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2289 u107 107),(R Z7007 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3384⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5050,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),Z5836,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2547 121),Z7204,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3615⟩,⟨⟨Z864,Z5357,Z864,Z864⟩,⟨Z1821,Z6761,Z1821,Z1821⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7486 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨Z265,(R (R Z4841 u12 12) u76 76),Z265,Z265⟩,⟨(R u94 Z1110 94),Z5585,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u104 Z2074 104),Z6897,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7764 u28 28) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z459,Z4942,Z459,Z459⟩,⟨(R u94 Z1326 94),(R (R Z5760 u43 43) u107 107),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7058 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u7 Z714 7),(R (R Z5249 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5855,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7281 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3661⟩,⟨⟨(R u84 Z906 84),Z5377,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1857 104),Z6794,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2850,(R Z7578 u28 28),Z2850,Z2850⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4740 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),Z5404,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1921 u69 69),Z6836,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2875,(R Z7628 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4866 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1165 71),Z5689,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6937,Z2145,Z2145⟩,⟨(R (R Z3260 u125 125) u128 128),Z7797,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z5012 u43 43) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u94 Z1476 94),(R (R Z5790 u43 43) u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2450 u107 107),(R Z7129 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3517⟩,⟨⟨(R u32 Z768 32),(R (R Z5278 u43 43) u107 107),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1752,Z6457,Z1752,Z1752⟩,⟨(R Z2663 u116 116),(R Z7381 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4777 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u5 5),Z5530,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u7 Z1992 7),Z6857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z7672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4887 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),Z5707,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2254,Z6983,Z2254,Z2254⟩,⟨Z3351,(R Z7838 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z646 u69 69),Z5032,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 Z1555 32),(R (R Z5809 u43 43) u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2507,(R Z7161 u116 116),Z2507,Z2507⟩,Z3570⟩,⟨⟨(R u1 Z823 1),Z5306,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u3 3),Z6725,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2691 u20 20),Z7454,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3787⟩⟩,⟨⟨⟨Z141,(R (R Z4797 u12 12) u76 76),Z141,Z141⟩,⟨Z1077,Z5568,Z1077,Z1077⟩,⟨(R u104 Z2058 104),Z6884,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7734 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7016,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3390⟩,⟨⟨Z683,Z5055,Z683,Z683⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z5840,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2556,(R Z7250 u28 28),Z2556,Z2556⟩,Z3619⟩,⟨⟨(R Z885 u20 20),Z5362,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,Z6772,Z1828,Z1828⟩,⟨Z2825,Z7505,Z2825,Z2825⟩,Z3829⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4847 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u94 Z1119 94),Z5658,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 Z2078 104),Z6902,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7769,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),Z4947,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u27 Z1353 27),Z5773,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2347 u125 125),Z7064,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3455⟩,⟨⟨(R u7 Z722 7),Z5257,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,Z5859,Z1718,Z1718⟩,⟨Z2617,Z7298,Z2617,Z2617⟩,Z3668⟩,⟨⟨(R u27 Z928 27),(R (R Z5383 u43 43) u107 107),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1871,Z6810,Z1871,Z1871⟩,⟨Z2855,(R Z7590 u28 28),Z2855,Z2855⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4744 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5408,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,(R Z6841 u28 28),Z1931,Z1931⟩,⟨Z2885,Z7636,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5694,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),Z6942,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,(R Z7806 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z621 u5 5),Z5018,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1485,(R (R Z5794 u43 43) u107 107),Z1485,Z1485⟩,⟨Z2454,(R (R Z7135 u28 28) u116 116),Z2454,Z2454⟩,Z3527⟩,⟨⟨(R Z780 u12 12),(R (R Z5283 u43 43) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1756,Z6597,Z1756,Z1756⟩,⟨Z2668,Z7411,Z2668,Z2668⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4782 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R (R Z5542 u43 43) u107 107),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6863,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7696 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4891 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u96 96),Z5715,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6992 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3357,(R Z7851 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z651 u69 69),Z5042,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1594,(R (R Z5814 u43 43) u107 107),Z1594,Z1594⟩,⟨(R u57 Z2518 57),Z7173,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨(R u65 Z845 65),Z5312,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z6738 u28 28),Z1797,Z1797⟩,⟨(R (R Z2740 u54 54) u61 61),Z7461,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3800⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z4819 u12 12) u76 76),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5575,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2064 104),Z6888,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z3045 121),(R Z7740 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4931,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5750,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,(R Z7025 u116 116),Z2310,Z2310⟩,Z3420⟩,⟨⟨(R u94 Z690 94),Z5202,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u1 Z1672 1),Z5845,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u54 54),Z7258,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3635⟩,⟨⟨(R u84 Z892 84),Z5367,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1838,Z6782,Z1838,Z1838⟩,⟨Z2836,(R Z7520 u116 116),Z2836,Z2836⟩,Z3854⟩⟩,⟨⟨⟨Z293,(R (R Z4852 u12 12) u76 76),Z293,Z293⟩,⟨(R u7 Z1135 7),Z5667,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2082 104),Z6910,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7775,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z485,Z4951,Z485,Z485⟩,⟨(R (R u27 Z1364 27) u28 28),Z5777,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R Z2424 u43 43),Z7073,(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3470⟩,⟨⟨(R u71 Z736 71),Z5263,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z5863,Z1729,Z1729⟩,⟨Z2632,(R Z7305 u116 116),Z2632,Z2632⟩,Z3677⟩,⟨⟨(R u84 Z944 84),(R (R Z5387 u43 43) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1894 u5 5),(R Z6816 u116 116),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2859,(R (R Z7595 u28 28) u116 116),Z2859,Z2859⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4748 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5414,Z1023,Z1023⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6848,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z7650 u28 28) u116 116),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107),Z334,Z334⟩,⟨(R u32 Z1184 32),Z5699,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2171,(R Z6957 u116 116),Z2171,Z2171⟩,⟨Z3325,Z7820,Z3325,Z3325⟩⟩,⟨⟨Z629,(R (R Z5022 u43 43) u107 107),Z629,Z629⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5800 u43 43) u107 107),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7143 u116 116),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R Z806 u76 76),Z5296,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1760,Z6715,Z1760,Z1760⟩,⟨Z2674,Z7435,Z2674,Z2674⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4789 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1064,Z5549,Z1064,Z1064⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6868,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7703 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4896 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1244 57),(R (R Z5722 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2279,Z7002,Z2279,Z2279⟩,Z3375⟩,⟨⟨Z657,Z5046,Z657,Z657⟩,⟨(R (R Z1602 u91 91) u96 96),Z5826,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 Z2538 121),Z7193,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3594⟩,⟨⟨(R u65 Z853 65),Z5353,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6749,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2758,Z7468,Z2758,Z2758⟩,Z3806⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4824 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u94 Z1104 94),Z5580,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u104 Z2070 104),Z6892,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3071,(R (R Z7752 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨(R u94 Z1319 94),(R (R Z5756 u43 43) u107 107),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2332,(R Z7043 u28 28),Z2332,Z2332⟩,Z3427⟩,⟨⟨Z705,Z5207,Z705,Z705⟩,⟨(R u65 Z1695 65),Z5851,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2586 u54 54),(R Z7270 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3645⟩,⟨⟨(R u84 Z902 84),Z5372,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1849 104),Z6787,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2843,Z7536,Z2843,Z2843⟩,Z3861⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4858 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1143 7),Z5671,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R Z6922 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7781,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4995,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1447,Z5781,Z1447,Z1447⟩,⟨Z2430,(R Z7080 u116 116),Z2430,Z2430⟩,Z3491⟩,⟨⟨(R u71 Z745 71),(R (R Z5268 u43 43) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,Z5868,Z1738,Z1738⟩,⟨Z2655,(R Z7358 u28 28),Z2655,Z2655⟩,Z3712⟩,⟨⟨(R u84 Z997 84),Z5395,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,Z6821,Z1902,Z1902⟩,⟨Z2864,(R Z7603 u116 116),Z2864,Z2864⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4735 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),Z5401,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,Z6832,Z1914,Z1914⟩,⟨Z2872,(R Z7616 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4863 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R Z5677 u43 43) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u107 107),(R Z6930 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3257,Z7793,Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5008,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5786,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2443,Z7107,Z2443,Z2443⟩,Z3503⟩,⟨⟨Z754,Z5274,Z754,Z754⟩,⟨Z1746,Z6029,Z1746,Z1746⟩,⟨(R Z2660 u116 116),Z7370,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4774 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5523 u43 43) u107 107),Z1032,Z1032⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6854 u116 116),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7660,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4884 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5704,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6973,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3337,(R Z7830 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z638,(R (R Z5027 u43 43) u107 107),Z638,Z638⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5806 u43 43) u107 107),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u104 Z2489 104),(R Z7150 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3566⟩,⟨⟨Z811,Z5303,Z811,Z811⟩,⟨Z1765,Z6722,Z1765,Z1765⟩,⟨(R Z2688 u20 20),(R Z7449 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4794 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u69 69),(R (R Z5556 u43 43) u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2022 71),(R Z6879 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z7716 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4901 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5738,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7009,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3385⟩,⟨⟨Z679,Z5052,Z679,Z679⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z5837,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7217 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3616⟩,⟨⟨Z869,Z5358,Z869,Z869⟩,⟨Z1822,(R Z6762 u116 116),Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7488 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨Z267,(R (R Z4843 u12 12) u76 76),Z267,Z267⟩,⟨(R u94 Z1113 94),Z5586,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u104 Z2075 104),Z6898,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7765 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4943 u43 43) u107 107),Z460,Z460⟩,⟨Z1328,Z5768,Z1328,Z1328⟩,⟨(R (R Z2344 u110 110) u125 125),Z7059,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z716 7),Z5252,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5856,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7288 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3663⟩,⟨⟨Z910,Z5378,Z910,Z910⟩,⟨Z1859,Z6795,Z1859,Z1859⟩,⟨Z2852,Z7587,Z2852,Z2852⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4741 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1013 84),Z5405,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u69 69),(R Z6837 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2876,(R Z7630 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4867 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5691,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6938,Z2151,Z2151⟩,⟨(R (R Z3261 u125 125) u128 128),Z7799,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨(R u94 Z1478 94),(R (R Z5791 u43 43) u107 107),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2451,(R Z7130 u28 28),Z2451,Z2451⟩,Z3519⟩,⟨⟨(R u32 Z772 32),(R (R Z5279 u43 43) u107 107),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1753,Z6497,Z1753,Z1753⟩,⟨(R Z2664 u116 116),(R Z7393 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4778 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u5 5),Z5531,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u7 Z1993 7),Z6859,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7683 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4888 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),Z5711,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2256,Z6985,Z2256,Z2256⟩,⟨Z3352,(R Z7840 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z647 u69 69),Z5036,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 Z1557 32),(R (R Z5810 u43 43) u107 107),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 Z2509 57),(R Z7168 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩,⟨⟨(R u1 Z827 1),Z5308,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6729 u116 116),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R Z2692 u20 20),Z7457,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3793⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z4798 u12 12) u76 76),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1079,Z5570,Z1079,Z1079⟩,⟨(R u104 Z2059 104),Z6885,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3029 57),(R Z7737 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4926,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),Z5742,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2294 u76 76),Z7019,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3412⟩,⟨⟨(R u94 Z684 94),Z5056,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨Z2560,(R Z7253 u28 28),Z2560,Z2560⟩,Z3620⟩,⟨⟨(R Z887 u20 20),Z5363,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,Z6775,Z1832,Z1832⟩,⟨Z2826,(R Z7510 u116 116),Z2826,Z2826⟩,Z3830⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4848 u12 12) u76 76),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1125 u118 118),(R (R Z5663 u43 43) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2079 104),Z6903,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7772,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z473,Z4948,Z473,Z473⟩,⟨(R u27 Z1358 27),Z5774,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2401,(R Z7066 u116 116),Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u7 Z723 7),(R (R Z5259 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z5860,Z1723,Z1723⟩,⟨Z2619,Z7299,Z2619,Z2619⟩,Z3670⟩,⟨⟨Z930,(R (R Z5384 u43 43) u107 107),Z930,Z930⟩,⟨Z1873,Z6811,Z1873,Z1873⟩,⟨Z2856,(R Z7591 u28 28),Z2856,Z2856⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4745 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5409,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6844 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z7641 u116 116),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z5695,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u46 46),(R Z6944 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3321,(R Z7813 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z623 u5 5),Z5019,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1487,(R (R Z5796 u43 43) u107 107),Z1487,Z1487⟩,⟨Z2461,Z7137,Z2461,Z2461⟩,Z3528⟩,⟨⟨Z788,(R (R Z5284 u43 43) u107 107),Z788,Z788⟩,⟨Z1757,(R Z6709 u116 116),Z1757,Z1757⟩,⟨Z2669,(R Z7413 u28 28),Z2669,Z2669⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4783 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z5544,Z1058,Z1058⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6865,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2961 121),Z7699,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4892 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1235,Z5716,Z1235,Z1235⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z6994 u28 28),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3359,(R Z7852 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z652,Z5043,Z652,Z652⟩,⟨Z1595,(R (R Z5815 u43 43) u107 107),Z1595,Z1595⟩,⟨(R u57 Z2521 57),Z7179,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩,⟨⟨(R u65 Z847 65),Z5334,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6739,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7462,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z4820 u12 12) u76 76),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5576,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2067 104),Z6889,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z3046 121),(R Z7744 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4932,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5752,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7034 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u94 Z692 94),Z5203,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1689 65),Z5846,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u54 54),Z7262,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3641⟩,⟨⟨(R u84 Z894 84),Z5368,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1845 104),Z6784,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2839,(R Z7522 u28 28),Z2839,Z2839⟩,Z3858⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4853 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1137 7),Z5668,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6913,Z2083,Z2083⟩,⟨Z3211,Z7778,Z3211,Z3211⟩⟩,⟨⟨Z486,Z4973,Z486,Z486⟩,⟨(R (R u27 Z1365 27) u28 28),Z5778,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R Z2426 u43 43),Z7074,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3471⟩,⟨⟨(R u71 Z739 71),Z5264,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1733,Z5864,Z1733,Z1733⟩,⟨Z2635,(R Z7322 u28 28),Z2635,Z2635⟩,Z3707⟩,⟨⟨(R u84 Z947 84),(R (R Z5388 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1897 u5 5),Z6817,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2860,(R Z7596 u28 28),Z2860,Z2860⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4749 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1024,Z5415,Z1024,Z1024⟩,⟨(R u104 Z1951 104),Z6849,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2914 104),(R Z7651 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4875 u12 12) u43 43) u76 76) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1196 32),Z5700,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2177,(R Z6961 u28 28),Z2177,Z2177⟩,⟨Z3326,(R Z7821 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z631,(R (R Z5023 u43 43) u107 107),Z631,Z631⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5802 u43 43) u107 107),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7144,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3547⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5298,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1761,Z6716,Z1761,Z1761⟩,⟨Z2677,Z7437,Z2677,Z2677⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,Z5550,Z1067,Z1067⟩,⟨(R u71 Z2016 71),Z6870,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7705,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4897 u12 12) u76 76),Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R Z5723 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2280,Z7003,Z2280,Z2280⟩,Z3376⟩,⟨⟨Z663,Z5047,Z663,Z663⟩,⟨(R Z1603 u96 96),Z5829,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2541 121),Z7195,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3596⟩,⟨⟨(R u65 Z854 65),(R (R Z5354 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6755,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2761,Z7471,Z2761,Z2761⟩,Z3809⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4825 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1105,Z5582,Z1105,Z1105⟩,⟨(R u104 Z2071 104),Z6893,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3079,(R Z7753 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z446,Z4936,Z446,Z446⟩,⟨(R u94 Z1320 94),(R (R Z5757 u43 43) u107 107),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2334,Z7044,Z2334,Z2334⟩,Z3430⟩,⟨⟨(R u7 Z707 7),(R (R Z5226 u43 43) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5852,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z7272,Z2596,Z2596⟩,Z3647⟩,⟨⟨(R u84 Z903 84),(R (R Z5373 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1851 104),Z6789,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2847,(R Z7537 u116 116),Z2847,Z2847⟩,Z3862⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1145 7),(R (R Z5672 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7783,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4996,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1461,Z5782,Z1461,Z1461⟩,⟨Z2431,Z7083,Z2431,Z2431⟩,Z3495⟩,⟨⟨(R u71 Z746 71),Z5270,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,Z5869,Z1740,Z1740⟩,⟨Z2656,(R (R Z7360 u28 28) u116 116),Z2656,Z2656⟩,Z3713⟩,⟨⟨(R u84 Z998 84),Z5396,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1903,Z6822,Z1903,Z1903⟩,⟨Z2865,Z7604,Z2865,Z2865⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4737 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),Z5402,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1919 u69 69),Z6833,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2873,(R Z7621 u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4864 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z5678 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6933,Z2136,Z2136⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7794 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5010,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u94 Z1474 94),Z5787,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2448 u107 107),Z7119,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3505⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨Z1749,Z6313,Z1749,Z1749⟩,⟨(R Z2661 u116 116),(R Z7375 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1044 u5 5),Z5525,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1977,Z6855,Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7670,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4885 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5705,Z1212,Z1212⟩,⟨Z2242,Z6975,Z2242,Z2242⟩,⟨Z3339,Z7831,Z3339,Z3339⟩⟩,⟨⟨Z641,(R (R Z5028 u43 43) u107 107),Z641,Z641⟩,⟨Z1553,(R (R Z5807 u43 43) u107 107),Z1553,Z1553⟩,⟨(R u104 Z2498 104),Z7152,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3568⟩,⟨⟨(R u1 Z814 1),Z5304,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z6723,Z1771,Z1771⟩,⟨(R Z2689 u20 20),(R (R Z7451 u28 28) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4795 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u69 69),(R (R Z5557 u43 43) u107 107),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2023 71),(R Z6881 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z7717,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4902 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5739,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7010,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3386⟩,⟨⟨Z680,Z5053,Z680,Z680⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z5838,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨(R u121 Z2550 121),Z7227,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3617⟩,⟨⟨Z873,Z5360,Z873,Z873⟩,⟨Z1826,Z6764,Z1826,Z1826⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7491 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4844 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1114,(R (R Z5654 u43 43) u107 107),Z1114,Z1114⟩,⟨(R u104 Z2076 104),(R Z6899 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3107,(R (R Z7766 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z461 u12 12),Z4945,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u94 Z1331 94),Z5771,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7060,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z719 7),Z5255,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5857,Z1706,Z1706⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7294,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3665⟩,⟨⟨Z915,Z5380,Z915,Z915⟩,⟨(R u104 Z1862 104),(R Z6808 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2853,(R Z7588 u28 28),Z2853,Z2853⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1017 84),Z5406,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1923 u69 69),Z6838,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2877,Z7631,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5692,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u46 46),Z6939,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3317,Z7800,Z3317,Z3317⟩⟩,⟨⟨Z609,Z5016,Z609,Z609⟩,⟨(R u94 Z1479 94),(R (R Z5792 u43 43) u107 107),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2452 u107 107),(R Z7133 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3521⟩,⟨⟨(R u32 Z774 32),(R (R Z5281 u43 43) u107 107),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1754,Z6589,Z1754,Z1754⟩,⟨Z2665,Z7398,Z2665,Z2665⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4779 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1050,(R (R Z5533 u43 43) u107 107),Z1050,Z1050⟩,⟨(R u7 Z1995 7),Z6860,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z7688 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4889 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1224,Z5712,Z1224,Z1224⟩,⟨Z2259,Z6986,Z2259,Z2259⟩,⟨Z3353,(R Z7842 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z649 u69 69),Z5038,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R (R Z5811 u43 43) u107 107),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u57 Z2512 57),(R Z7170 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3574⟩,⟨⟨(R u65 Z840 65),Z5310,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6732,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2719,Z7458,Z2719,Z2719⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4816 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1082,Z5571,Z1082,Z1082⟩,⟨(R u104 Z2061 104),Z6886,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7738 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4927,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5744,Z1288,Z1288⟩,⟨Z2295,(R Z7020 u116 116),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R u94 Z686 94),Z5197,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1663 1),Z5842,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,(R Z7254 u28 28),Z2564,Z2564⟩,Z3632⟩,⟨⟨(R Z888 u20 20),(R (R Z5364 u43 43) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1833,(R Z6777 u116 116),Z1833,Z1833⟩,⟨Z2827,Z7513,Z2827,Z2827⟩,Z3833⟩⟩,⟨⟨⟨Z291,(R (R Z4849 u12 12) u76 76),Z291,Z291⟩,⟨Z1129,Z5665,Z1129,Z1129⟩,⟨(R u104 Z2080 104),Z6905,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7773,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z476,Z4949,Z476,Z476⟩,⟨(R u27 Z1360 27),Z5775,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2404,Z7069,Z2404,Z2404⟩,Z3458⟩,⟨⟨(R u7 Z725 7),Z5261,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z5861,Z1724,Z1724⟩,⟨Z2620,Z7300,Z2620,Z2620⟩,Z3671⟩,⟨⟨(R u27 Z935 27),(R (R Z5385 u43 43) u107 107),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1879,Z6812,Z1879,Z1879⟩,⟨Z2857,(R Z7593 u28 28),Z2857,Z2857⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4746 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5410,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z6846 u28 28) u116 116),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7643 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4872 u12 12) u43 43) u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5696,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z6950,Z2164,Z2164⟩,⟨Z3322,(R Z7815 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z625 u5 5),Z5020,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1499 u125 125),(R (R Z5797 u43 43) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7138,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3531⟩,⟨⟨Z799,Z5290,Z799,Z799⟩,⟨Z1758,Z6713,Z1758,Z1758⟩,⟨Z2671,(R Z7421 u116 116),Z2671,Z2671⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4787 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,Z5545,Z1060,Z1060⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6866,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2962 121),Z7701,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4893 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5718 u43 43) u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6997 u28 28),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3372⟩,⟨⟨Z653,Z5044,Z653,Z653⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5816 u43 43) u107 107),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 Z2522 57),Z7185,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩,⟨⟨(R u65 Z849 65),Z5338,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u67 67),Z6742,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7465,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4822 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5578,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z2068 104),Z6890,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z3055 121),(R Z7750 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4933,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1315 94),(R (R Z5754 u43 43) u107 107),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7037,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R u94 Z695 94),Z5204,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1692 65),Z5848,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,(R Z7263 u116 116),Z2584,Z2584⟩,Z3642⟩,⟨⟨Z897,Z5369,Z897,Z897⟩,⟨Z1846,Z6785,Z1846,Z1846⟩,⟨Z2840,(R (R Z7529 u28 28) u116 116),Z2840,Z2840⟩,Z3859⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4854 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1139 7),Z5669,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z6915 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z7779,Z3231,Z3231⟩⟩,⟨⟨(R Z487 u76 76),Z4978,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1435 84),Z5779,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2427 u43 43),Z7075,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3472⟩,⟨⟨(R u71 Z740 71),Z5266,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z5866,Z1734,Z1734⟩,⟨Z2651,(R Z7330 u116 116),Z2651,Z2651⟩,Z3708⟩,⟨⟨(R u84 Z950 84),(R (R Z5389 u43 43) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1899,Z6818,Z1899,Z1899⟩,⟨Z2862,Z7598,Z2862,Z2862⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4750 u12 12) u76 76),Z35,Z35⟩,⟨Z1025,Z5416,Z1025,Z1025⟩,⟨(R u104 Z1954 104),Z6850,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7656,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4877 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1197 32),Z5701,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6962,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3331,Z7822,Z3331,Z3331⟩⟩,⟨⟨Z632,(R (R Z5024 u43 43) u107 107),Z632,Z632⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5803 u43 43) u107 107),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7145,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R Z808 u96 96),Z5300,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1762,Z6717,Z1762,Z1762⟩,⟨Z2678,(R Z7442 u116 116),Z2678,Z2678⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4791 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u69 69),(R (R Z5552 u43 43) u107 107),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),Z6871,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7710 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4898 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5724 u43 43) u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2282,Z7005,Z2282,Z2282⟩,Z3378⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5048,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5833,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 Z2542 121),(R Z7200 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨(R u65 Z856 65),Z5355,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6757,Z1818,Z1818⟩,⟨Z2764,(R Z7472 u116 116),Z2764,Z2764⟩,Z3818⟩⟩,⟨⟨⟨Z247,(R (R Z4839 u12 12) u76 76),Z247,Z247⟩,⟨(R u94 Z1107 94),Z5583,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u104 Z2072 104),Z6894,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3092 u64 64),(R Z7755 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z450,Z4940,Z450,Z450⟩,⟨Z1322,(R (R Z5758 u43 43) u107 107),Z1322,Z1322⟩,⟨Z2336,Z7049,Z2336,Z2336⟩,Z3441⟩,⟨⟨(R u7 Z710 7),Z5233,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5853,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7275,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3649⟩,⟨⟨(R u84 Z904 84),Z5375,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1853,Z6790,Z1853,Z1853⟩,⟨Z2848,(R Z7562 u116 116),Z2848,Z2848⟩,Z3863⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4860 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5673 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6924,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3254,(R Z7785 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z491,Z4998,Z491,Z491⟩,⟨(R (R Z1469 u30 30) u61 61),Z5783,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2435,Z7084,Z2435,Z2435⟩,Z3498⟩,⟨⟨(R u71 Z748 71),Z5271,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,Z5871,Z1741,Z1741⟩,⟨Z2657,Z7366,Z2657,Z2657⟩,Z3715⟩,⟨⟨(R u84 Z999 84),Z5397,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1905,Z6823,Z1905,Z1905⟩,⟨Z2866,(R Z7610 u116 116),Z2866,Z2866⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4739 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),Z5403,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u69 69),Z6835,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2874,Z7622,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4865 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R Z5679 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,(R Z6936 u28 28),Z2140,Z2140⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7796 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z5011,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u94 Z1475 94),Z5788,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2449 u107 107),(R Z7128 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3506⟩,⟨⟨(R u32 Z761 32),Z5276,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1750,(R Z6409 u28 28),Z1750,Z1750⟩,⟨(R Z2662 u116 116),Z7379,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4776 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u5 5),Z5529,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u7 Z1990 7),Z6856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7671 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4886 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),Z5706,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2253,(R Z6980 u116 116),Z2253,Z2253⟩,⟨Z3341,(R Z7832 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z644,Z5030,Z644,Z644⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5808 u43 43) u107 107),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7156 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3569⟩,⟨⟨(R u1 Z817 1),Z5305,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6724,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R Z2690 u20 20),Z7453,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3783⟩⟩,⟨⟨⟨Z87,(R (R Z4796 u12 12) u76 76),Z87,Z87⟩,⟨Z1076,Z5564,Z1076,Z1076⟩,⟨(R u104 Z2057 104),(R Z6883 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3020 57),(R Z7733 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4903 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5740,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7014 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3388⟩,⟨⟨(R u94 Z681 94),Z5054,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5839,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7248 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3618⟩,⟨⟨Z882,Z5361,Z882,Z882⟩,⟨Z1827,Z6771,Z1827,Z1827⟩,⟨(R Z2771 u125 125),Z7503,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4846 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u94 Z1116 94),Z5657,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u104 Z2077 104),Z6900,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7768 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4946,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1338 u122 122),Z5772,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7061,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R u7 Z720 7),Z5256,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5858,Z1712,Z1712⟩,⟨Z2613,(R Z7297 u28 28),Z2613,Z2613⟩,Z3666⟩,⟨⟨Z917,Z5381,Z917,Z917⟩,⟨(R Z1868 u116 116),Z6809,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2854,(R Z7589 u28 28),Z2854,Z2854⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4743 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5407,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1924,(R Z6839 u28 28),Z1924,Z1924⟩,⟨Z2878,Z7634,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5693,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u46 46),Z6940,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3318,(R Z7801 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z620 u5 5),Z5017,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u94 Z1481 94),(R (R Z5793 u43 43) u107 107),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2453 u107 107),(R Z7134 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3524⟩,⟨⟨(R u32 Z778 32),(R (R Z5282 u43 43) u107 107),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1755,(R Z6593 u116 116),Z1755,Z1755⟩,⟨Z2667,(R Z7409 u116 116),Z2667,Z2667⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4781 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,Z5540,Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z6861 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R Z7693 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4890 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1227 84),Z5713,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2263 u43 43),(R Z6990 u116 116),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3355,(R Z7849 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z650 u69 69),Z5039,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u27 Z1566 27),(R (R Z5812 u43 43) u107 107),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2515 57),(R Z7172 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3575⟩,⟨⟨(R u65 Z843 65),Z5311,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6733,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2735,(R Z7459 u116 116),Z2735,Z2735⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R (R (R Z4817 u12 12) u43 43) u76 76) u107 107),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1088,Z5574,Z1088,Z1088⟩,⟨(R u104 Z2062 104),Z6887,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R Z7739 u28 28) u116 116),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4928 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5745,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2306,Z7024,Z2306,Z2306⟩,Z3415⟩,⟨⟨Z689,Z5198,Z689,Z689⟩,⟨(R u1 Z1666 1),Z5843,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R (R Z7255 u28 28) u116 116),Z2576,Z2576⟩,Z3633⟩,⟨⟨(R u84 Z891 84),Z5366,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,Z6781,Z1834,Z1834⟩,⟨Z2830,Z7515,Z2830,Z2830⟩,Z3837⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107),Z292,Z292⟩,⟨(R u7 Z1132 7),Z5666,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2081 104),Z6906,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7774 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z484,Z4950,Z484,Z484⟩,⟨(R (R u27 Z1363 27) u28 28),Z5776,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R Z2423 u43 43),(R Z7072 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3469⟩,⟨⟨(R u71 Z733 71),Z5262,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z5862,Z1726,Z1726⟩,⟨Z2623,Z7303,Z2623,Z2623⟩,Z3675⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5386 u43 43) u107 107),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1893 u5 5),Z6814,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2858,(R Z7594 u28 28),Z2858,Z2858⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4747 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5413,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6847 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7648 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1182,Z5698,Z1182,Z1182⟩,⟨Z2166,Z6952,Z2166,Z2166⟩,⟨Z3323,Z7819,Z3323,Z3323⟩⟩,⟨⟨Z626,(R (R Z5021 u43 43) u107 107),Z626,Z626⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5799 u43 43) u107 107),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7141,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5292,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1759,Z6714,Z1759,Z1759⟩,⟨Z2672,(R Z7432 u116 116),Z2672,Z2672⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4788 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1062,Z5548,Z1062,Z1062⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6867 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2963 121),Z7702,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4895 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1242 57),(R (R Z5720 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7000 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3373⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨(R (R Z1601 u91 91) u96 96),Z5821,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 Z2535 121),Z7191,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩,⟨⟨(R u65 Z851 65),Z5352,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6746 u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2757,(R Z7466 u116 116),Z2757,Z2757⟩,Z3805⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4823 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1103,Z5579,Z1103,Z1103⟩,⟨(R u104 Z2069 104),(R Z6891 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7751 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z436,Z4934,Z436,Z436⟩,⟨Z1317,(R (R Z5755 u43 43) u107 107),Z1317,Z1317⟩,⟨(R (R Z2320 u46 46) u61 61),Z7038,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R Z700 u110 110),Z5206,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),Z5849,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u54 54),Z7269,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3644⟩,⟨⟨Z899,Z5371,Z899,Z899⟩,⟨Z1848,Z6786,Z1848,Z1848⟩,⟨Z2842,Z7535,Z2842,Z2842⟩,Z3860⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4857 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1141 7),Z5670,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),Z6919,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7780 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4993 u43 43) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5780,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2429,Z7078,Z2429,Z2429⟩,Z3489⟩,⟨⟨(R u71 Z742 71),Z5267,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,Z5867,Z1736,Z1736⟩,⟨Z2652,Z7344,Z2652,Z2652⟩,Z3710⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5393,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1900,Z6820,Z1900,Z1900⟩,⟨Z2863,Z7601,Z2863,Z2863⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4768 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,Z5417,Z1028,Z1028⟩,⟨Z1957,Z6852,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7657,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4880 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1202 32),Z5702,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6965,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3333,Z7827,Z3333,Z3333⟩⟩,⟨⟨Z635,(R (R Z5025 u43 43) u107 107),Z635,Z635⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5804 u43 43) u107 107),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u104 Z2485 104),Z7146,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3563⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5301,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1763,Z6719,Z1763,Z1763⟩,⟨Z2680,(R Z7444 u28 28),Z2680,Z2680⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4792 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u69 69),(R (R Z5553 u43 43) u107 107),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2019 71),(R Z6872 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7714,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4899 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z5732,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2285,Z7006,Z2285,Z2285⟩,Z3382⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5049,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1605 u91 91),Z5835,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2544 121),Z7203,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3614⟩,⟨⟨Z859,Z5356,Z859,Z859⟩,⟨Z1820,Z6758,Z1820,Z1820⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7477 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨Z263,(R (R (R (R Z4840 u12 12) u43 43) u76 76) u107 107),Z263,Z263⟩,⟨Z1108,Z5584,Z1108,Z1108⟩,⟨(R u104 Z2073 104),Z6895,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7763 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z457,Z4941,Z457,Z457⟩,⟨(R u94 Z1325 94),(R (R Z5759 u43 43) u107 107),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2339,Z7055,Z2339,Z2339⟩,Z3443⟩,⟨⟨(R u7 Z713 7),Z5234,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5854,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7276 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3651⟩,⟨⟨(R u84 Z905 84),Z5376,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1855 104),(R Z6791 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2849,(R Z7568 u28 28),Z2849,Z2849⟩,Z3864⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4861 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5675 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,Z7791,Z3255,Z3255⟩⟩,⟨⟨(R Z492 u76 76),Z5006,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5784,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2437,(R Z7097 u28 28),Z2437,Z2437⟩,Z3500⟩,⟨⟨(R u71 Z749 71),Z5272,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5872,Z1743,Z1743⟩,⟨Z2658,Z7367,Z2658,Z2658⟩,Z3725⟩,⟨⟨(R u84 Z1001 84),Z5398,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1909,(R Z6827 u116 116),Z1909,Z1909⟩,⟨Z2868,Z7612,Z2868,Z2868⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33305 ok33305)
