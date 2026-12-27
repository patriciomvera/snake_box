import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32629 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864776894657298443) (lf 8191327250706466537534) (lf 90117)) (node (lf 26940786663461) (lf 954848891365916700) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 136347495612470) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 107762206408726) (lf 1007715) (lf 1007715))) (node (node (lf 139275) (lf 5771788299) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 116554004594728) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 105561572606016) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105589) (lf 12752191550) (lf 2105589) (lf 2105589))) (node (node (lf 10256777044239291965446) (lf 8456306699) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107373) (lf 8486457131592242069548) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 136347495612492) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 8191291194421656813580) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 954848888546983964) (lf 6375596059) (lf 6375596059)) (node (lf 125357547602052) (lf 119852807929908) (lf 125357547602052) (lf 125357547602052)) (node (lf 108203214755541699262988326) (lf 1035947769519194202) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227993) (lf 7010510435711887654948) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 3624206347) (lf 8560262142076933308496) (lf 1335435)) (node (lf 12550774955) (lf 94561490010152) (lf 12550774955) (lf 12550774955)) (node (lf 14698586323) (lf 864793387868880954) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 114359544709146) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 9060401206) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 125352782102568) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733373595) (lf 125357211287616) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 118760409858116) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738707987) (lf 1026937269984591879) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299262110) (lf 126455380754476) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214430691536) (lf 136347898544204) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3506477) (lf 8560199058696801173524) (lf 3506477) (lf 3506477))) (node (node (lf 10625756950164884652048) (lf 837755296490618908) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453701) (lf 15435874356) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 15436071014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424613) (lf 855785095410728998) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 1105960) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 426024) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400518164) (lf 8412670162993851039802) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 12349374500) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 954865381221548043) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461703204) (lf 94562832269356) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 981901273039798344) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 127557845188696) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 1026940568519524363) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171377) (lf 12482723892) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139264549) (lf 125358553464916) (lf 57731139264549) (lf 57731139264549)) (node (lf 3522871) (lf 8560181045397803286550) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 85767678771228) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 954868679756480566) (lf 14698537163) (lf 14698537163)) (node (lf 15638249700) (lf 972891876573773904) (lf 15638249700) (lf 15638249700)) (node (lf 3252619) (lf 891813893100847152) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1400971) (lf 1035922481624170540) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 12482723880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 136351925076026) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185305) (lf 118758396592166) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801187861) (lf 105561572507659) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 864785694911365164) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1117015860944044104) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 101164465258508) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186381) (lf 1117019160754192486) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 8456306740) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 1117015860944044118) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457353) (lf 7969930273233320935450) (lf 3457353) (lf 3457353))) (node (node (lf 94569074278532) (lf 85767007830044) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 119852807847990) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 84672327663636) (lf 7315693613) (lf 7315693613)) (node (lf 3539325) (lf 936857586492899398) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 954848888546885639) (lf 7674737355146901635140) (lf 286739)) (node (lf 10920940892388331929636) (lf 8265123215508996046876) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 53331750395977) (lf 1026943867054456886) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 122055857782806) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 125351036878855) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 116556688949288) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 9150539929242110165056) (lf 15101272277) (lf 15101272277)) (node (lf 2007261) (lf 13960151120) (lf 2007261) (lf 2007261))) (node (node (lf 14563860629) (lf 119852807847947) (lf 14563860629) (lf 14563860629)) (node (lf 12684992669) (lf 1026915279752052780) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212121) (lf 119855223881804) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 6272586620770541846548) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 1026906483658653724) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 8456421428) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 125359358771296) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490139) (lf 7305703376888051138596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 5771689991) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 954857684640038952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 8412580091001303466042) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 11006148640) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 123154362794038) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 136347898544168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 136352327729216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 114362497499206) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 116556688949259) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935485086) (lf 105557411676212) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504023779) (lf 14227783764) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 7010456384819777716246) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 954848888547082268) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 102259413696566) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 16443293766) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359079) (lf 7674701309857208188966) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 9060728872) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 105557411676200) (lf 130304007577771) (lf 130304007577771)) (node (lf 117112149942421) (lf 1026922976333447226) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 114360215797796) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1035930177937129530) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 1026915279751790636) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241755165) (lf 14227767368) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 119855223881739) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151800) (lf 105558888153140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304280644) (lf 1035944470984310868) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 855768595756744730) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 10469425180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 1035933474257109046) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960203) (lf 9395503116) (lf 16040960203) (lf 16040960203)) (node (lf 3449251) (lf 8191327243009885143088) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217805837) (lf 3624304651) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 1116998268757737512) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 954868679756546112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360920) (lf 107763548586026) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14295408787) (lf 9060401224) (lf 14295408787) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 11543314476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 15435874376) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 7969759128750899150860) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 16644104312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 125351037075508) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 126452293746774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 999889283538255904) (lf 3457357) (lf 3457357))) (node (node (lf 56628540153895) (lf 85767678951452) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 136347495530550) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 107762072190996) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 999913478834339920) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 1008892084880637963) (lf 8560226106682844512324) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 123155772080156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159329751184) (lf 1035953265466703926) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007267) (lf 91269800181786) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 425995) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 14630469672) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 8412697187890150195264) (lf 1794139) (lf 1794139)) (node (lf 1153055660864929980) (lf 107764890763326) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14496743572) (lf 125351037075467) (lf 14496743572) (lf 14496743572)) (node (lf 69823350956091) (lf 119858310889516) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345490641) (lf 123153758814284) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162411) (lf 8559982885914686996500) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 774704901304713244) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1026943867054456884) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 136354475212896) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375457) (lf 855785095276511268) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 123154362794024) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 11543085096) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076869) (lf 1035930175722291258) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007253) (lf 13153894432) (lf 2007253) (lf 2007253))) (node (node (lf 5436088337) (lf 126453166161974) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 954857684640104492) (lf 3691421747) (lf 3691421747)) (node (lf 990912328639266970) (lf 5771984968) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260675) (lf 114362765934666) (lf 3260675) (lf 3260675))) (node (node (lf 120409073885339) (lf 126452897726550) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 5771804724) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 119860995244116) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 6494001593950499291158) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 1035913683047710748) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 1008908577555300406) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 16443441240) (lf 66527500754985) (lf 66527500754985)) (node (lf 3285391) (lf 7969885243834116915238) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 864785690750451723) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 442408) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 981886981804605498) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264583272) (lf 93469628776486) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 105562176553024) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 837764093791649836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 123151745466440) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 6125012663782550487052) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521677) (lf 15033171979) (lf 51129505521677) (lf 51129505521677)) (node (lf 4765294659) (lf 5100863540) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304034852) (lf 1008926169741606998) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 6493992588950267789338) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 8412553052910864777244) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 5100863542) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040681643) (lf 96766418878476) (lf 16040681643) (lf 16040681643)) (node (lf 3187075) (lf 972881985465417790) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95117487743109) (lf 4832264203) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468903) (lf 136347495497768) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 1116998268757803072) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854496202495295672) (lf 12349472816) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14295408773) (lf 125353386082376) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 94563771973676) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269373598) (lf 1008922871206674508) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440925) (lf 909828289194442764) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651824268) (lf 136348771008632) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 46734412161093) (lf 8456339508) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 8412724223781565628506) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 999903577189629984) (lf 3424597) (lf 3424597))) (node (node (lf 88858040197222780681601030) (lf 10469605404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448523) (lf 1008922871206674486) (lf 14027448523) (lf 14027448523)) (node (lf 1648378493358686254) (lf 122055723565076) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 9060122635) (lf 7674728344649111994430) (lf 9060122635) (lf 9060122635))))) (node (node (node (node (lf 1204359) (lf 10470121500) (lf 8560262136579375169606) (lf 1204359)) (node (lf 102816082665643) (lf 126454307012636) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 126452293746742) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 104463939911706) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 9060286518) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 123153758814248) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584825608357357895706) (lf 8486511185782886891584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902398014) (lf 127556100358206) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 116557292945492) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1008900882987483180) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764496) (lf 125352782102604) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326251) (lf 891794094777696276) (lf 3326251) (lf 3326251))) (node (node (lf 35736342732817) (lf 8412490002516081475612) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035941177349128326) (lf 1035953265466703924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 1035953267077333092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 8560172045895129923620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 125353654517800) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 105557411659816) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974726248130400632900) (lf 1026922976333365306) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 15570108448) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 864793387331960843) (lf 14027202705) (lf 14027202705)) (node (lf 3691405331) (lf 1116987273641361452) (lf 3691405331) (lf 3691405331)) (node (lf 6241869909) (lf 622664) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 122059750096976) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 136348502523990) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421873) (lf 8456159284) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859747) (lf 8486511196778003169364) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 7305766419586253045782) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 837755296490635292) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098593321028) (lf 1116994970222805046) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 57731139051561) (lf 101166076616740) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359091) (lf 8560262118987189125158) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 94563771711499) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 102259682132008) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834291348) (lf 125356808634426) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956299961) (lf 107763280150566) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7748434236364146507923) (lf 1008911876090232843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 837764097147093036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 1008926169741606984) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7010456379322219577356) (lf 3162391) (lf 3162391))) (node (node (lf 10478164982626875768844) (lf 15301640199) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6644392003) (lf 123151745351732) (lf 6644392003) (lf 6644392003)) (node (lf 125909316706469) (lf 1117012562409111638) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 7969849208440028119066) (lf 3473729) (lf 3473729))) (node (node (lf 55528894275589) (lf 7822284264148849655836) (lf 55528894275589) (lf 55528894275589)) (node (lf 100344827939109294114947084) (lf 126450682888246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 129757540335786) (lf 114358605185036) (lf 129757540335786) (lf 129757540335786)) (node (lf 3416479) (lf 891820490707484740) (lf 3416479) (lf 3416479)))) (node (node (node (lf 702640716170477700) (lf 116553870114823) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 125351037075496) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 1008911876090331200) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007725) (lf 111062486171696) (lf 1007725) (lf 1007725))) (node (node (lf 47832446984211) (lf 589835) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844155546) (lf 94566456328236) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843297) (lf 116556688949324) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 7969849200743446724620) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 837755296490520604) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1035944469373550644) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 1008926171754922074) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 999910174259494944) (lf 3359063) (lf 3359063))) (node (node (lf 1035923583015338118) (lf 8265096193911231774748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 116556688949302) (lf 13893198023) (lf 13893198023)) (node (lf 1007735) (lf 90170020102166) (lf 1007735) (lf 1007735)) (node (lf 9060401163) (lf 8560181067388035842110) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 286725) (lf 85766739034123) (lf 8560262132181328658494) (lf 286725)) (node (lf 57727112241189) (lf 1026906483659030556) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 1008926169741606966) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 108861718052886) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 119852807651339) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 1008922871206674472) (lf 16040468655) (lf 16040468655)) (node (lf 12691792317210438565960) (lf 8265096213702441074752) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105581) (lf 13154844740) (lf 2105581) (lf 2105581))) (node (node (lf 10671546515) (lf 116553870311435) (lf 10671546515) (lf 10671546515)) (node (lf 12685107357) (lf 116559775957036) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738600517712) (lf 1008926169741606988) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 8191327223218675843084) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 85767678656540) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 123151745466420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777123) (lf 136354072559706) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359067) (lf 7010528450110397169700) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 9060286504) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 94561624227880) (lf 11745452195) (lf 11745452195)) (node (lf 14295916739) (lf 864793388137316410) (lf 14295916739) (lf 14295916739)) (node (lf 1108019663920054450) (lf 118757591285786) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695919) (lf 5771804683) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 15435874344) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 1026926276613275712) (lf 122610245066955) (lf 122610245066955)) (node (lf 141303889002688) (lf 122058944790596) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85231410240267290920763402) (lf 1026937269984591883) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935583406) (lf 1035922480751755308) (lf 105565935583406) (lf 105565935583406)) (node (lf 1859683) (lf 1008922871206690900) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 8191291198819703324692) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516225564) (lf 864776894657495068) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933166964805) (lf 126452293746740) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 16644030584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457381) (lf 972878685722574886) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 327691) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 136347495333928) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 116560715481146) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 104464611000356) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 102260353220619) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703188) (lf 94563100704812) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 1008922871206674504) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 127558247841886) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1035947770391609434) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 102263037575220) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430971973) (lf 9150611997831264501844) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359035) (lf 747682203089240090) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 981870486713974812) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 105558888153142) (lf 14698504387) (lf 14698504387)) (node (lf 16644907238) (lf 972891876976427088) (lf 16644907238) (lf 16644907238)) (node (lf 3375481) (lf 936849889374634032) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1663115) (lf 11543085067) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 102263037575208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641470487) (lf 12483280954) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956185273) (lf 127554489745446) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122309) (lf 9328754760) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909034) (lf 94563100852268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 15301640264) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 855760899175350284) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230797) (lf 126452897923174) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 116553870311476) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 15301640278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195211) (lf 8191291202118238208026) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642914) (lf 1008892084880998428) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 123151745384502) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 9932374036) (lf 7315497005) (lf 7315497005)) (node (lf 3359103) (lf 972886383511928902) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891969896476) (lf 7969885260326791331908) (lf 77978150488493595035746308)) (node (lf 1333122667058085924) (lf 8412697168098940895260) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15034097870) (lf 1035951066443415606) (lf 15034097870) (lf 15034097870)) (node (lf 679987) (lf 127553416003606) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 125351036878859) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 123151745466408) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 954868682575216704) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 14497022040) (lf 1941725) (lf 1941725))) (node (node (lf 14564139159) (lf 119856096297036) (lf 14564139159) (lf 14564139159)) (node (lf 864795044787617948) (lf 1035922479141011500) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025212113) (lf 1026943867054456908) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 828747003763834900) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 10469310492) (lf 12819095707) (lf 12819095707)) (node (lf 47833655337027) (lf 1008926169741606964) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777095) (lf 1026943868799320160) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539291) (lf 7674638258362913259556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 9060401192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 94563771711528) (lf 1417261) (lf 1417261)) (node (lf 981901281160872082) (lf 8486367067296275890234) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 958517) (lf 11140382752) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 123151745204235) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 94561624293420) (lf 105564995960976) (lf 105564995960976)) (node (lf 999920078253867210) (lf 12885934144) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3219847) (lf 118760544075846) (lf 3219847) (lf 3219847))) (node (node (lf 120407194837147) (lf 119852807929867) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 4832280628) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 1117009263874195540) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 8191048005539336503318) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 85767678754844) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 102259682132022) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 13288562758) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424615) (lf 8560145025396877279270) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 94561490010123) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 4832280616) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237829) (lf 1035930175722405946) (lf 121510599237829) (lf 121510599237829)) (node (lf 16645021926) (lf 118758262374436) (lf 16645021926) (lf 16645021926))) (node (node (lf 12013707411) (lf 1035930178205564986) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 11543167020) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 1117009263874179144) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 7305577262904345001996) (lf 3244303) (lf 3244303))) (node (node (lf 51129237069845) (lf 1026943867054456843) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027620231151792) (lf 1026926274868150324) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678076773038304280612) (lf 136353669906516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 891797393312579610) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 1116978477548355612) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 12885426230) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960171) (lf 90169349013516) (lf 16040960171) (lf 16040960171)) (node (lf 3473785) (lf 882809992917844030) (lf 3473785) (lf 3473785)))) (node (node (node (lf 80999653353768227677749252) (lf 102258474123275) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 105561572507688) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 1008911876090298432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 108863060230186) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670547) (lf 119852807815179) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124557991190806554) (lf 1116987273641525292) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025195679) (lf 16643981384) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326235) (lf 7969786150348663422988) (lf 3326235) (lf 3326235))) (node (node (lf 990895282651873428) (lf 16643981323) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235375299) (lf 126450682921012) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041038983332) (lf 16643981398) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490125) (lf 1044926379994693664) (lf 3490125) (lf 3490125))) (node (node (lf 30239724199971) (lf 981870486714155036) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989319) (lf 8456339510) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 1044949475108126800) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 1026906483658555403) (lf 8560262135479863541828) (lf 1335429)) (node (lf 10994466657705893576714) (lf 8486529180390187106332) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159329751184) (lf 15301640246) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007251) (lf 93468823470106) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 1138740) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 119855223881768) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909840411) (lf 119859653066816) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 108864402407486) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118759605059732) (lf 126453166161996) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738356211759) (lf 8412724198492798189612) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709890961617) (lf 1035953265466703948) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195179) (lf 765693303332274196) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 774704902646890524) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 15033172020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 15033417824) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408225) (lf 972878685588357156) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 123151745089547) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1116987273641295912) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133264076821) (lf 12482838586) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 13288128544) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1105974) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 94563771777068) (lf 3959857203) (lf 3959857203)) (node (lf 999919527894007962) (lf 119852807848008) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3285391) (lf 118760812511306) (lf 3285391) (lf 3285391))) (node (node (lf 120407194820755) (lf 126453166162006) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028256) (lf 125351036895284) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 9150566961834990714964) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 8560036930209727168534) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 10469408796) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 1026922976333217846) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273269289) (lf 16443572328) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309935) (lf 8560181054193896308774) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 94567060275244) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 136347495350312) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 8412724206189379584058) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264583256) (lf 96768163708966) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 105558217064459) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 7822257251347178405932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 125351037157448) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 6272586616372495335436) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875818004) (lf 15033524320) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033746499) (lf 116553870278708) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132963) (lf 1026940568519524438) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375425) (lf 6494001596149522546714) (lf 3375425) (lf 3375425))) (node (node (lf 55528357437477) (lf 102265050841116) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162573) (lf 5771952182) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723248842) (lf 12349177868) (lf 130857723248842) (lf 130857723248842)) (node (lf 3219847) (lf 999903583229689918) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293082253) (lf 5100699655) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 8456306728) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 105561572573248) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 104465416306736) (lf 1040507) (lf 1040507))) (node (node (lf 117108525670533) (lf 126452897726536) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 1008900880974053420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 1026937269984591948) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 936849886958714892) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 774704900767809564) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 116554004594740) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 8486511200076538052698) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 1044939574134423584) (lf 3473749) (lf 3473749))) (node (node (lf 88859811084653856798556166) (lf 1116978477548535836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 1026937269984591926) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 127553281785876) (lf 16040911055) (lf 16040911055)) (node (lf 9060139019) (lf 7969876249829001691198) (lf 9060139019) (lf 9060139019))))) (node (node (node (node (lf 1335431) (lf 85770362912779) (lf 7969930299621600002122) (lf 1335431)) (node (lf 11745468587) (lf 1035913684658733084) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 16643981366) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 107762474844186) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 5100716043) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 1035953265466703912) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584816600607743361050) (lf 123158187999296) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544365527102) (lf 108864805060676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 32437673631771) (lf 116554004594699) (lf 32437673631771) (lf 32437673631771)) (node (lf 96111964126363120197550110) (lf 125355869110316) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214564942040) (lf 15435874380) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 8560027921910960783380) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293661) (lf 94568469331996) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457193447558) (lf 15301640244) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266394310) (lf 136354743648356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539297) (lf 8191291207615796346916) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 126452897726504) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 5100699688) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632852) (lf 12482871354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 91270471270436) (lf 8121147447) (lf 8121147447))) (node (node (lf 114361021636748) (lf 102263641669690) (lf 114361021636748) (lf 114361021636748)) (node (lf 12550824099) (lf 94566456131628) (lf 12550824099) (lf 12550824099)) (node (lf 6241869901) (lf 136347495530568) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 127557308317776) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 9060728918) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 864793387331960884) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 123159530176596) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 7969849206241004863510) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 864776894657511452) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 102263037575222) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 104465953628222) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391859) (lf 8560289140584953397286) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 981879282806915083) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 954865381221548072) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1026922978078392378) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775456473) (lf 108862791794726) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 1026926274868150279) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 864785691555921964) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 14630469704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7305604284502109274124) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 15301640203) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 125351037042740) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 1026943867054456918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522881) (lf 8191210137324945391642) (lf 3522881) (lf 3522881))) (node (node (lf 88255274378863047984037892) (lf 8412580074508629049372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939107644646129676) (lf 589878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857051963562) (lf 118756651761676) (lf 130857051963562) (lf 130857051963562)) (node (lf 3441021) (lf 909834889216999492) (lf 3441021) (lf 3441021)))) (node (node (node (lf 774698310208405636) (lf 116553870114827) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 622632) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 1026926274868248640) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007709) (lf 114361021104176) (lf 1007709) (lf 1007709))) (node (node (lf 47832447049751) (lf 1138760) (lf 47832447049751) (lf 47832447049751)) (node (lf 846779546229620890) (lf 954857684774584364) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690018385) (lf 123151745466444) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 7969885229540465754124) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 864776894657396764) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 14227767348) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 125358956118106) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 999917870841004064) (lf 3408215) (lf 3408215))) (node (node (lf 126455045701766) (lf 8412670146501176623132) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 123151745466422) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 91269531746326) (lf 974947) (lf 974947)) (node (lf 1105931) (lf 8781541996272953114686) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 548869) (lf 85767007469579) (lf 8560289153779092930622) (lf 548869)) (node (lf 57727649128487) (lf 1035913683047989276) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 14630469686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007667) (lf 114359276273686) (lf 1007667) (lf 1007667))) (node (node (lf 385035) (lf 119856096297012) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 1026937269984591912) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987498068) (lf 8412670166292385923136) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2105565) (lf 13289062470) (lf 2105565) (lf 2105565))) (node (node (lf 86871553228934) (lf 116557561364556) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559213) (lf 954857687458938924) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517664) (lf 14630469708) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 5682272796012252938260) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 981870486713860124) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 125351037157428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643271) (lf 14630764634) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 7969759141945038684196) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 116557292929064) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 864785690750451752) (lf 12550791339) (lf 12550791339)) (node (lf 14295916691) (lf 7822284280641524072506) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 127553684439066) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 119852807667723) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 16643981352) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066907) (lf 126456722931776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1035944471588290644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583390) (lf 136350985551916) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913040483) (lf 1026937269984608340) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 8560289130689348747284) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207516225552) (lf 85766739230748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259987013) (lf 16643981364) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 16443277380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 1071957877524906022) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 1138728) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 8456142888) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510330785989) (lf 954865384040333370) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 107763145932836) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 1026922976333217799) (lf 5570224147) (lf 5570224147)) (node (lf 11363716796102272647188) (lf 954857684640120876) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241820749) (lf 1026937269984591944) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 6272559594774731063308) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 14630469643) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305118384) (lf 105558217064500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930430971941) (lf 1026937271729553492) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391803) (lf 765696601867157530) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 1008892084880850972) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 1008911876090232886) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16644907236) (lf 81373255860236) (lf 16644907236) (lf 16644907236)) (node (lf 3408249) (lf 8191291214212866113584) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155085) (lf 11543863340) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1026926274868150312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 47834326425623) (lf 1116994970625966138) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956054201) (lf 130853024677926) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981046450943836164) (lf 116557292929096) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909018) (lf 94563771940908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418591) (lf 1117018059967332424) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 891789696731185164) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 126453166358630) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 119852807847988) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 125352782102614) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342667) (lf 8191327230915257237530) (lf 3342667) (lf 3342667))) (node (node (lf 125355399856260) (lf 10469572636) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 125351037075510) (lf 7449747535) (lf 7449747535)) (node (lf 1941733) (lf 91269397528596) (lf 1941733) (lf 1941733)) (node (lf 3383707) (lf 999907981276201030) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 954848888546885643) (lf 8560181070686570725444) (lf 1106053)) (node (lf 1333122667527872550) (lf 119857237147676) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 123159329751184) (lf 15033172022) (lf 123159329751184) (lf 123159329751184)) (node (lf 111830139851395718072385586) (lf 10335027226) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302673) (lf 125353654517812) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 704552) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 1026926274868330560) (lf 16711950553) (lf 16711950553)) (node (lf 1941693) (lf 14899675230) (lf 1941693) (lf 1941693))) (node (node (lf 14564139157) (lf 123151745384459) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 11543429164) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 15033172044) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424553) (lf 7010456383720266088468) (lf 3424553) (lf 3424553))) (node (node (lf 14966579355) (lf 1116978477548240924) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 14630469684) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 126458870415456) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211615) (lf 7969786163542802956324) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 119852807553035) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 1008900880973791272) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 105565599039546) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 11811553312) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 125351036895243) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 864785690750517292) (lf 105564995944592) (lf 105564995944592)) (node (lf 999920078253867162) (lf 1116998269160849472) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227907) (lf 122059079008326) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 123154362794070) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 5100716084) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 116556688965716) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 6125057705276382412822) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 1008892084880834588) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 954865381221548086) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498665) (lf 16443375696) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457383) (lf 8781505954281794551846) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 94561624227851) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 125351036895272) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 12482953274) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 122056797306916) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 12482723851) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 94566456148012) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 116556688949320) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 5682272791614206427148) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 1035951068658057312) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119024) (lf 1035933474257109044) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678058756990325784612) (lf 14228111444) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 6125057707475405668378) (lf 3522875) (lf 3522875))) (node (node (lf 29139809902627) (lf 85770363125788) (lf 29139809902627) (lf 29139809902627)) (node (lf 42336231399437) (lf 1116998268757737526) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906463915) (lf 91268860657676) (lf 15906463915) (lf 15906463915)) (node (lf 3506553) (lf 909831590682116158) (lf 3506553) (lf 3506553)))) (node (node (node (lf 81000833945388945089052676) (lf 105557411659787) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 5100863528) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 1026926274868215872) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 114360618450986) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312389) (lf 123154362794056) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 94566456295468) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269373646) (lf 1032264) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375389) (lf 855785093665898508) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651873420) (lf 16644137080) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 622644) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1032278) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 936853181466918944) (lf 3375445) (lf 3375445))) (node (node (lf 56628540137507) (lf 1008892084881031196) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731143) (lf 116554004594742) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 114359142055956) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506559) (lf 999917876880851032) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 7969930297422576746566) (lf 1597573)) (node (lf 10994520700901422022666) (lf 125354795368476) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15034097808) (lf 125352782102582) (lf 15034097808) (lf 15034097808)) (node (lf 2007219) (lf 96767358402586) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 8456142859) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 1026943867054456872) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357961290) (lf 981890280339488832) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 114361960628286) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14497022102) (lf 1105996) (lf 14497022102) (lf 14497022102)) (node (lf 35738356211743) (lf 8486511174787770613804) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 15301640268) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260715) (lf 101165002129428) (lf 3260715) (lf 3260715))) (node (node (lf 35736342749213) (lf 774704902915325980) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 1117015860944044084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 1117015861346893920) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440993) (lf 999900283352629284) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 125353386082344) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 94566456066088) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972254741) (lf 102263037689914) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 13959299104) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 442379) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 1008900880973856812) (lf 3557187619) (lf 3557187619)) (node (lf 1810525) (lf 123151745384520) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 127556905664586) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 1106006) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 442420) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 981901275455766612) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 855785094336987158) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 1116978477548339228) (lf 6644097059) (lf 6644097059)) (node (lf 99135754527527676485877828) (lf 1035930175722176566) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 936825696562053132) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342703) (lf 7969930279830390702118) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 94563100622859) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 8456159272) (lf 130304007577765) (lf 130304007577765)) (node (lf 9002984002601856041108) (lf 123157785346106) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988130267224) (lf 12349390886) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013756563) (lf 954868679756480523) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8264979109117012951084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 704584) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 6493947545257412608012) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875817996) (lf 123153758814219) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5570617411) (lf 5771952180) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425541) (lf 1035947767908483158) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 6494019610548032061466) (lf 3408193) (lf 3408193))) (node (node (lf 55528894308389) (lf 837755301054070812) (lf 55528894308389) (lf 55528894308389)) (node (lf 100344827939109294114947140) (lf 123151745351734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857723248810) (lf 107761535320076) (lf 130857723248810) (lf 130857723248810)) (node (lf 3375485) (lf 1044939579503476798) (lf 3375485) (lf 3375485)))) (node (node (node (lf 95118293049477) (lf 5100699659) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 116553870311464) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 954868679756578880) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 107763951239216) (lf 1007707) (lf 1007707))) (node (node (lf 954848892909928580) (lf 589831) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844221098) (lf 1026915279751970860) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123160269275294) (lf 14227767372) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522845) (lf 972878683977744396) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 85765396955164) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1008922871206674484) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 123159932829786) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490133) (lf 1044943972181000224) (lf 3490133) (lf 3490133))) (node (node (lf 88859811120685952352403462) (lf 85770363306012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 14227767350) (lf 14966989007) (lf 14966989007)) (node (lf 16040911023) (lf 84672461881366) (lf 16040911023) (lf 16040911023)) (node (lf 102263641554955) (lf 7969885257028256448574) (lf 102263641554955) (lf 102263641554955))))) (node (node (node (node (lf 1597575) (lf 3489988619) (lf 8191327257303536304202) (lf 1597575)) (node (lf 102815948431523) (lf 136349911810076) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 1032246) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 108861986488346) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 116557292929078) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 15301640232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825607806998102042) (lf 9150593972437638709312) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018081) (lf 111063828348996) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738724379) (lf 981901276059746388) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405487) (lf 9150611975841031946284) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942032) (lf 16643981388) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440941) (lf 8560036929110215540756) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293649) (lf 774704906270769180) (lf 53330676293649) (lf 53330676293649)) (node (lf 126457663250566) (lf 1117018059967332404) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870068535266394278) (lf 15301853284) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375461) (lf 828759099599880230) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 126453166161960) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292748) (lf 5771788328) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974708232082422267924) (lf 102263037722682) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 93469494558756) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 102259413696523) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 837764092583657516) (lf 12550824083) (lf 12550824083)) (node (lf 6241869853) (lf 8456339528) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 130855843250256) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539944263818) (lf 8456421387) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744825) (lf 102259682132020) (lf 141300197744825) (lf 141300197744825)) (node (lf 59930430972003) (lf 9150593983432754987092) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424567) (lf 8191210135125922136086) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 85767007682588) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 105557948629046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 114361558327376) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424627) (lf 7969786166841337839658) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 1008900880973791243) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 102260353220648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65427317923927) (lf 126456320278586) (lf 65427317923927) (lf 65427317923927)) (node (lf 136905775456441) (lf 111061815083046) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801122323) (lf 1035933476472012864) (lf 46732801122323) (lf 46732801122323)) (node (lf 16644571321) (lf 8412580083304722071596) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701911) (lf 119855223881800) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 7453178237092054122508) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 15301959780) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 589876) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 1035951066443415638) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 7969885237237047148570) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 105563585773596) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114897932) (lf 8456306742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613)) (node (lf 3473789) (lf 936856486981271620) (lf 3473789) (lf 3473789)))) (node (node (node (lf 774704907479523466) (lf 116557561364532) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702699) (lf 136347495530536) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 1035933474257207360) (lf 66526963769429) (lf 66526963769429)) (node (lf 893021) (lf 118759067680816) (lf 893021) (lf 893021))) (node (node (lf 10256632915856606773254) (lf 136348502523976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855786745484361882) (lf 8265096202707324796972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018337) (lf 126450683002956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 8560181039900245147660) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 85766739132444) (lf 2080595991) (lf 2080595991)) (node (lf 125358554259650) (lf 1117009263874179124) (lf 125358554259650) (lf 125358554259650)) (node (lf 108203214782563847118798918) (lf 1026940570264436826) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 6272640672762163413028) (lf 3424599) (lf 3424599))) (node (node (lf 126455515504774) (lf 8486457122796149047324) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040714443) (lf 125351037157430) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 96767089967126) (lf 974931) (lf 974931)) (node (lf 136348502523915) (lf 7969930293024530235454) (lf 136348502523915) (lf 136348502523915)))))) (node (node (node (node (node (lf 286731) (lf 85771235721244) (lf 8781695118660283990078) (lf 286731)) (node (lf 57727649128485) (lf 10469687324) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 119855223881782) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 118757322850326) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 123154631229492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 116561118134336) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105533) (lf 13557497930) (lf 2105533) (lf 2105533))) (node (node (lf 12416376981) (lf 5771984907) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 1008900880974135340) (lf 12953559197) (lf 12953559197)) (node (lf 12986944727638820388896) (lf 1117012562409111628) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 6125012668180596998164) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 1008892084880736284) (lf 6375858207) (lf 6375858207)) (node (lf 125358554259588) (lf 704564) (lf 125358554259588) (lf 125358554259588)) (node (lf 128108608643239) (lf 8486529217773582450784) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 828759099465662500) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 116553870016523) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 94563100622888) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 8265006138411358617658) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 130852219371546) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 119856096297014) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 1032232) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245001371) (lf 1035933475868033088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 111063962566726) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 14227767307) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299262110) (lf 11543756844) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778806307) (lf 1035944469373567060) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 693636808134836246) (lf 3211569) (lf 3211569))) (node (node (lf 10625756967207516209168) (lf 85767007666204) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933703852103) (lf 1032244) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 13288513606) (lf 1908841) (lf 1908841)) (node (lf 3539301) (lf 7305766428382346068006) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 136348502523944) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 102258474139688) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785941) (lf 1008908577555529786) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 108862657576996) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1026922976333217803) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461588500) (lf 1008900880973873196) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241820701) (lf 1035944469373550664) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 14630871130) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 954868679756480564) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930162274341) (lf 126458065109076) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 101165404782618) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 1026906483658768412) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 1026926274868150326) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960227) (lf 84671790792716) (lf 16040960227) (lf 16040960227)) (node (lf 3424633) (lf 8560226095687728234544) (lf 3424633) (lf 3424633)))) (node (node (node (lf 42334217707533) (lf 94566456066059) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 12885426216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 105558217130048) (lf 52232641372183) (lf 52232641372183)) (node (lf 136904835801273) (lf 96768432144426) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312403) (lf 116553870278667) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957843482) (lf 981879282807144492) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105784551419033653416149022) (lf 125352782102600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 7969732107153134878732) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 16643981319) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 123151745384500) (lf 15235342531) (lf 15235342531)) (node (lf 9003056068993060733092) (lf 15435874390) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391821) (lf 972867685371379744) (lf 3391821) (lf 3391821))) (node (node (lf 125355869642884) (lf 954848888547278876) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 622646) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 96766955749396) (lf 1941677) (lf 1941677)) (node (lf 3408255) (lf 936859785516154954) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 85767678558219) (lf 7969930296323065118788) (lf 1138821)) (node (lf 1400875) (lf 8412724189696705167388) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 123153758814262) (lf 14027440272) (lf 14027440272)) (node (lf 2023669) (lf 90170288537626) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 126452897726516) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1008926169741606952) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007636) (lf 12885606464) (lf 136354476007636) (lf 136354476007636)) (node (lf 1810621) (lf 15570763880) (lf 1810621) (lf 1810621))) (node (node (lf 12349259924) (lf 123154631229516) (lf 12349259924) (lf 12349259924)) (node (lf 35738356244535) (lf 8265123224305089069100) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490649) (lf 1117015860944044108) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457321) (lf 7305604288900155785236) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 85770363011100) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 119855223881780) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 1035951068054077536) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 8560081973902582349860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 119856096297000) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1026915279751708712) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 9150449853951027707962) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 1507360) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 126452897726518) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 94563100688428) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 116553870311496) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3252619) (lf 127556637229126) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 123151745466379) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 116553870131252) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 8265123246295321624660) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 6272631657866327261206) (lf 3391797) (lf 3391797))) (node (node (lf 6644080675) (lf 1026906483658752028) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874309) (lf 981886979388424246) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 13959651408) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539303) (lf 7674737338654227218470) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1368199) (lf 837764092583575563) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 126450682740776) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 119859250413626) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543863466164312) (lf 127554355527716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403111059) (lf 12483387450) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 7084387488397454164012) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 119852807929928) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 6051225687487578062860) (lf 3293455) (lf 3293455))) (node (node (lf 51129505521685) (lf 15033491552) (lf 51129505521685) (lf 51129505521685)) (node (lf 1153027620096901296) (lf 12885426228) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678076771388835266596) (lf 1117009264277127252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 6272631660065350516762) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275619) (lf 7084387479601361141788) (lf 55528894275619) (lf 55528894275619)) (node (lf 59928820162629) (lf 105561572507702) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040878251) (lf 93467883945996) (lf 16040878251) (lf 16040878251)) (node (lf 3539321) (lf 936853188446388286) (lf 3539321) (lf 3539321)))) (node (node (node (lf 81000834017446539126980612) (lf 9060286516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 589864) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 12885491776) (lf 53332287348821) (lf 53332287348821)) (node (lf 9187586568371679461560) (lf 118758665027626) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14295474325) (lf 123151745351691) (lf 14295474325) (lf 14295474325)) (node (lf 105015911276699) (lf 954857684640301100) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 981901273039798348) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391773) (lf 882806691430170636) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 1032203) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734143692867) (lf 136347495530548) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616135) (lf 136347898544214) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 972881979022753824) (lf 3391829) (lf 3391829))) (node (node (lf 56628540203047) (lf 1026906483658948636) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 981901273039798326) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 118757188632596) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539327) (lf 1044953873154637912) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 10469212171) (lf 8560226107782356140102) (lf 1138823)) (node (lf 10994520702000933650442) (lf 1026906485403975708) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 15435874358) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 12349292570) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 102258474139659) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 15033172008) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357961242) (lf 8412724209487914467392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529086) (lf 118760007204926) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14497022100) (lf 622603) (lf 14497022100) (lf 14497022100)) (node (lf 69823350956087) (lf 123156845821996) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746397716005191888) (lf 1117018059967332428) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 855765297221861396) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293663) (lf 8264916049926136627228) (lf 53330676293663) (lf 53330676293663)) (node (lf 113263053914246) (lf 123153758814260) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805726941383) (lf 126459138850916) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 1044936279626416164) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 125351036780555) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 3624304680) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995510293) (lf 1008908577555447866) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 14496235552) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1138742) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 11543150636) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 125351037075528) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 118761215164496) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 704523) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 136347495350324) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859779) (lf 8412724220483030745172) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 972878684648833046) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 85770363109404) (lf 11208532131) (lf 11208532131)) (node (lf 12101532535098593321030) (lf 12482723894) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500738601) (lf 792723702625468452) (lf 66527500738601) (lf 66527500738601)) (node (lf 3482023) (lf 8191327237512327004198) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 954857684640038923) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 864793387331960872) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 1008908579568877626) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956300009) (lf 104464745218086) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161240211) (lf 105562176667712) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 102266124582956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 136347495612488) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 828747003226963980) (lf 3227925) (lf 3227925))) (node (node (lf 10478164980977407000588) (lf 1035953267949748324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6644359235) (lf 119852807815220) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425509) (lf 14630469718) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 855785094605422618) (lf 3440961) (lf 3440961))) (node (node (lf 55528894341157) (lf 864776895462899740) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344237589254090412032012) (lf 125351037042742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723052202) (lf 108861046964236) (lf 130857723052202) (lf 130857723052202)) (node (lf 3391869) (lf 1071961177267748926) (lf 3391869) (lf 3391869)))) (node (node (node (lf 6346382602072256233604) (lf 9328754740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 123151745384488) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 105558888251456) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 108863462883376) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 1105992) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 11543347244) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610177917086) (lf 1117009263874179148) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178785) (lf 999900281742016524) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 85765531172892) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 1026937269984591924) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 9150593986731289870426) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 972888576092618784) (lf 3539285) (lf 3539285))) (node (node (lf 95668720124038) (lf 8043735265026314502172) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040730831) (lf 1117009263874179126) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 10066591766) (lf 131407076245678) (lf 131407076245678)) (node (lf 105562176487435) (lf 8191246185913173721150) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 1204363) (lf 9328558120) (lf 8191327260602071187536) (lf 1204363)) (node (lf 11611234467) (lf 10470015004) (lf 11611234467) (lf 11611234467)) (node (lf 5839151171) (lf 136347898544182) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 111061009776666) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 116553870131211) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 1117018059967332392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610379350171) (lf 1008911878103760960) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018049) (lf 114362363281476) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738740763) (lf 981901273039798283) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405471) (lf 1026915281496997932) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 1032268) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457325) (lf 8560181044298291658772) (lf 3457325) (lf 3457325))) (node (node (lf 10625612834976808796176) (lf 85765531271196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 125352782102580) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 136354877866086) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391845) (lf 7674638259462424887334) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 327687) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 123151745187880) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726246480931749908) (lf 8265096210403906191418) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 96768029491236) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 102259682131979) (lf 1812111379) (lf 1812111379)) (node (lf 102266595197074) (lf 864785690750533676) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510321749) (lf 116554004594760) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 122060286967896) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 1008926172627337306) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744817) (lf 954865381221548084) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139264581) (lf 8486529211176512684116) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473719) (lf 8560145016600784257046) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 954848888547098652) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 105558217064502) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355080093924) (lf 118759604838488) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506547) (lf 855785096081817648) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1269899) (lf 1035922481355735084) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486564) (lf 1008908577555300392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 1035930177333149754) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775325369) (lf 114360350015526) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29139004465157) (lf 12885426187) (lf 29139004465157) (lf 29139004465157)) (node (lf 1531963) (lf 105564659515436) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 15033172040) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 765688905285763084) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230805) (lf 15435874315) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 136347495497780) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 15033172054) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 8560181047596826542106) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 864776898818342940) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 116553870311478) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 82473304375316) (lf 7315693645) (lf 7315693645)) (node (lf 3506557) (lf 1044942878038360132) (lf 3506557) (lf 3506557)))) (node (node (node (lf 774704907278172292) (lf 9060401204) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702695) (lf 8456339496) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 12885524544) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711434936395595868) (lf 127555160834096) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10256777031044682629126) (lf 9060728904) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559227) (lf 8412670155297269645356) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 704588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293473) (lf 7969930265536739541004) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 85767007567900) (lf 4228112411) (lf 4228112411)) (node (lf 116561454579844) (lf 116556688949300) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563847118798886) (lf 126458467762266) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 828753601907441700) (lf 3490135) (lf 3490135))) (node (node (lf 1035923583015338118) (lf 116558702215196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 704566) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 12349259798) (lf 974899) (lf 974899)) (node (lf 85765531074571) (lf 8191291221909447508030) (lf 85765531074571) (lf 85765531074571)))))))
set_option maxRecDepth 524288 in
private def p32629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1146318845088af18c422b466b8c5a19aa337c62d0cdd19b6316866ca06b017c81a413b80be04ea09cc05f027104fe02f813e873701441cd439d80a20e7282fc36320bd07fe02781fea2bf015c05f81450245447e29b802a8e3f1ccc0b4c7b70e3d059e0b4868f02cd443e0bf874f221e067a3a7c17f00920b3488f471584da0a7a1cfc051073d1ba638a86e8869b1e3c3a74345869a1a1c1a247658ea21d928aec6bf0dc71f44371515b80aa02ac119803100d5456605e80fca2af09948aac0b50555454e0138384a2a3017c0c69146a18b013c862514f836e453614690d4a29700a41c25149811a024427b46cd87fe1692043c6cd010d451e05c83f501494386012801b0209273e870806e937326e418b89cea28b0a0c155514385020caa8a0c32f033d44fe051832aa27b023c207513ba21e069289cc353077d44de3af87638fa61d8a89ac04307011cae043872b01fd44ce05a804f04fe0292898c09101460a9a897c09105551b463688086a25b023404f82a68d8f1b1c043512b83ce07ca3ddc7d90f761832523c311148d44a636e86e68e2f1e3c38b51278372098a870d0e1010d449601d824d224706e40f046c98d92021a868c2e1010e43440915121862e318a867c03f219d447e06180fc84230b84108511d896e107426c8496a23713646c55103809e440a886c09f2219446602c8210a20318948805117852e0cd288ac3110661444e0c28183216e0b94888c7e70e8b1f643a2510f8dba1bea38ac7b10e29443604682aa872f01441f9835b072d439e02e80b504a6439a885c7c70ead07de13f81f6a2131944883c67f0f8a1f643eb51058e661c3e3db870e8d731ae43ba510384fe4312880c6350ca143fe3f387858fb21e12856c63b0ca20b4c10283308e8742b43a147c78f921f1a367c6cf010d43f63bf87990fd91dbe3ec876ea1f718ac15982c2a1630cc485887428d3318fc26e8698a1f30acc16050f783160caa87ac5a9208d43ce15b831905c91f8e3f287e3216d43c631282b305ca1d0c3f287c30ca1433e0db81e08e27084c04390cf0e251c463e887108e0f1f0438350ef8fca1d0a876c0a1065543ae31582c1216a1942393c7130e4e0a72360c7d30d811c96392829ca097183433f904b0f7143a635e8698a19b189435e90b68f3b1834866879ca1cf00ec03b50dd80b201240d890dd04261c1638290e58fa61c4a871c04921b9438636387d10d7d1b2e3658086a1bf1ad414e50dd836207ca393c7d30e4d436e39580868d671acc04346dd8f821b72395c6dd0f821b2a359c6b30d991ad635a872a8db31f4436c50d983aa2ada353c0470d4d435e14590d5809e07da36fc7b10dd11ace35986df01f901e602e80788dcb1f4c37250d387f613da868c6e5219f1f4c36446af8dee068209ec05f02791aae1958281069d1a9e06180870d8e1b2436586a70d561abc37b86e50dba068409284d901fd1c2636f87b10e111b5637c87d30da943363f287b88e171ad438550cb850202d415341e78e16021c35a86ce83c7078c00981e68283017c06781408e4b021c39287d10d8d4326046808f0655431e027828b218b06dc0fb50c38c6a1a5c860d0390c9d42fe028835b073542f600a802903c142ee34b86bd8fc61af43eac7d50cfd40ee02f81408e8318d481d432587fe145a191c325013e0c8a35dc6bb0e8142868508742a17307040e186228d731ae43e650b78c6a4292848d0910e8542d63e2872f8fb21cba35bc7c70d6e1d5c19850b385220cc2321c643072211a2858c6bd0ea542be3208698a15b1af43a98332a1570ccc16a90a98ea61ce63f28738a14f140c3b787d90f25429633986988e631cc419986b70ead428e3f190a18fca1cb284fc2c320c719fc83187308ca71894329509d856207a416947bd8f7a183284dc6f10ee31f243b847838f061f9437650998f121e643a550978eda42563f28782a1271e0c848c7e50f85423e35b873d05a94236234876d0ef31f943bc508b8f921cc2844c3070d21421e1438228a10b140c20ac7c70f921e52205c40b01221052841c641062e0b4a840c62908e2106421c507f8022009c1bf507d837606e417d505386c6414a83dcc5d0b62298283cd0791d6e0ea475546718d3a19c283cd0731d760eac7544703853a1c0c3e88724a0ef0c0417d5075860a1a42839c3b3074e3aba838c051072d41be3d886dea0db16142c78622a0d706440825069812e027401550678c4e1544832c67f0f42418e3e487daa0c306ec0de8622a0bf01441fc8396a0bb100c052505b8c9219ba82cc62d0ce1415e2e285c10c92188a82ac2830bed414e03183f907891446288850b0d2113c6031835d20a50e66028835b073113b627880a109d9414e1f883c4a0a30fcc1cb504f8cfe0cc43eb87d90ea9413624a867f0f06412e3f287d4a09306fc11450478c4a19442a590458f8a1e7e3ec879ea08708ec820c67f0e3e1edc3ee503f896e125a81ec6250c6a19cc2d085a50b4e17ac81dc6510d2e40e63e190378fca1f8a81ac0d7027540ce30e86190b42166c14681f6a05f40bc69d903188e6357a817c47708fa34a2816c6250b76120432a502b8c4a18ec32950298846109401550278cee0adc18782e283ff06fc14281fea04b12dc33a84d9083a12525eacbd517a612045fd4bd588ee11e45ea502383d20822327c6250c9d) (ReplayFast.packedGroup 6 0x4060bb90db0201479e0c582f123cd4916186820f05e90ab612b80b500f50a96156808f0549490e8458756a4830c648159039214948fe207851ca47b2e9491dca410b6e2e6a8cac34f232a148291cd22f246f0c341a452358a4a152a919c41908de10ea917c419245d48c63cb87eca45f11bc34c843b245b1dc43f4522b891a48a6269851aa44f1a7c348522589a21142911c0c9027148861438328a43f1084228521d890e483a90dc2db0cd90e1e1b1839e86fb0df400a8386a43300f490bc35d06fd485633486170ac9484e1588737058148463ba87daa41f13342108452a41b1dbc3cf85490c0e10e2905c4c506ee0f6a24ec4e1093948262108456a40f0c44173520585620c5c16a52038c3a15942b1804306be0dfa900c747211643ea8ffc22120ed47f626b84aca3f714ac2e951f9861a0bda8fbc4cf23e547d63b784dd0f26140a8f9c131095947c626d8498a3df1dd43e68652a3db1e1c8f5c771087547a631a8652a3cf0a1c19351e58f8a194a8f1c52f0a5a00aa8e3c4c3238d478621084aaa3bf0c0434851c38972470a885d10b066547760778452a3b703840ab51d988e647228ebc2210ba94756086816aa3a719fc2fc8652a3a314ac2b251cfa20e193a8e6c22105e9472e15982e8a393441c32951c780ae01540cd8154a38b1f1c32951c38836126a87bc28705e243da1f4c05b07d21b1a8c4c01103c13cae0cf918900d53ca601e8078830f00fc0f24183830605f48e1418383063ca40c28f5a8307060c0bf81871e55470e0c0817f1e791d7e360875e863709b4197831aa38314c42e951bf89a605c28dec189019e04e28ddc4a52069147e28f86850a3146e614082a6a36f060c16680fc80df02b401983d100dd460e2f29182a36b0a9c8d9c0a3081d46c605c82a6a23f14e488f44ef892213ba2cac5950b2e188a8d7c4d50d210d9e1b383650c45434602c827321a146b6866837ea3570fcc1cf51a9883612528d0c0b52341469e05c82aaa34b01340c780a4a3470d0434851a184a645628cfc03900f546762958562a3370a0c15347118172103a10bc1930641002617082730dc61c448cd8009042d466e170817f0245466614082aaa32f0c7c05251958502064c8a3505d832641728c9c5f7232314c42ec439386a20e4a8c7c5e704c946360638104a317068403691898d821be28c3c4c50cfd4176147905ca30b0ffc1ce51838a5617628c0c5310b4145fe1ad917d87fe41c28bdc2b305c545e62b685c0a2ef0f440365175870200a40f25173858245c63978755066141be28081a084b703fc837800a84b3096c12c8690a2df0cf4348516d86b641c28b5c35b06fd45a601483808e071c0c0f9516781ca03fc36c86d28d5f1b1c3575165851e17da83ed07d03c1458e07f91290249458600d81e0873310041cc42618bce097a12ec2610d1a09728acc03b00f544e6832854ea0d709a4835512b816e104a889c03b21e702dc03c50f1816e01ea874c5e704c5437633f875b066543361b0835f0c45430e1478328a15f0b4c83cc7390e5941ae3938212a07f1f6c3cb85028d4f060435349cf80aa273a3f2c04922551f8633990e88fbf18ec87847dd82fa444a108c05904211f6602d91388faf19cc86647418ce61d023e9c5a720f11f460bb91588f9309c486e47c18cee43ca3dec03f03c11ede33990c28f6b19cc85747b3809a41aa24ec6750939126633a8498892b19d424a454d8c4e15322a7c6270a9d048e02b812283e301240f8406f80aa01ba10ac0590429084e02c8212824b015c092406b80aa01aa1c9c04b07250e56025839483eb01240fa41f3809207ca07fc04701fd0406023810081fb011c07e43bd80b60ef2036c05500d90b1631582c4858718ac16142c78c560b1a21ec629087911063148440887f18a421f443b8c5210ea160c62b0581085e02c8216877f016c1df46518c4a194234ac6730d290b8e33b82e2893719d424d44978cea125a3d8c675207d0bae33b82ea85d319dc17442e78cee0b9a172c67705c919563128654887318a421c46978ce61a5a34dc6730d35154631385508a93189c2a4454b8c4e152a3d5c7c90f791e863e487aa8efb1f243be473d8f921cf2386c7c90e191e663e487a08f031f643eb47678fb21d9a38dc7d90e351bbe3ec86ee8d5b1f04356475d8f821e0236bc7c10dad1b1e3e886c68d4b1f44352475b8eba1d6a3a6c75d0e991cde3ae87368e471d7439146f58eba1bd23cbc7990f2d1e263cc87888eff1e643bf47758f321dd23b5c7990ed51bce3cc86f28f5b1edc3d647698f6e1da23b0c7b70ec11e8e3db87a28d631f9435847a98fca1ea23a8c7510f691e3e3c787b28dfb1ec437e46a98fa61aa2380c7d30e0119fe3f0867e8fb71f7c33f47d78fae19fa3dfc7dd0cfd1ee63ed867e8c1b1efc30646b18f721832005c6b100151ab6356800a8d531aa400546a58d4a002a8afc17522bd07de02781f6a1f318ac87c511d8cea447234cc6730d31421e03090868ce318b4338505b8c5a416a828c05120a10f1603183c480ff017403f407b80ba01ea2b2c62f0ac907ee02781fa83f3013c0fc41fd809e07f2114c0610451412603090488cd318b433444538c62114a082c04d020901de02e807680fb017403e45638c5e158a2b5c62f0ad5159e31785668ad318bc2b444598c62116222ac63108a9)) (q (ReplayFast.packedGroup 6 0x22c155483585fe0d2a1c7c4cf0d210c4e78390fa832f013c0cb88f3129a249449888af097e106432385030f261e543b7877d087211a41d28e62832f0144027804d106a23a449687f91232228446b887f0b6612fc32282b11ed63ccc7d98f1d0a0606740cb80bd071e1e54395873d06260b4a41ac83511da2394418c4bf1062140a41ac051009e16cc1c88fb2906310643c987950e5e1dbc3be84390c860db444c886f05620b040e581d503a223c442985e90ad520ae44c88a911424b3c44e479b929a249445788dd111e12fc15885030f261e543cd872f0efa1d6c1608201066224c420c8647059a11aa412c051009e4b42411c051009e20c44158823104a12fc20c85030f261e543b7877d2102190c1ba883b106a4b4629485a0a59f12fc20c86430a061de43c852cd9fd24b2e04e808b08250c6e0bc831a8fcb09ac3f250ab82fa05fc85552c981aa032c0b5517786020bda8aec0ad03020524249917722ba4ae2963c4cf02e14b165018477141d4b0e00a801d004600a48148454a58341a41cf52bf88020e7a95ec5f30a62166a95dc35d07894ae605f814902491296252903aa56f42e486a52b580b2015c73682f11c414ace02381850d9d0dae1b58622a563022c044835d008200aa0fac27103e94abe06981048e33084c38c87510be1221e44385f082bb057491152ad8c72217e31d8bfe90a7217c3218852a557013408847838f8a1e7c2a441558f060552954c2ff0d214a7e2ef929ea0eb1a8483a52a788460e02952cec505854a8e30482c49e8717f42ff8f42a543134c28e529f86e616d42a4529d8d1a1a0c1a5529b8c6a193a917c4bf245d467e0b6919f02d54a663b587a4a52f15942b18043242d4a56295821b0ba94a4e2f1806925231efc3b483dca50312dc26d8494a2a700448a952798bc2074c14b8240a4df0c5c199524f8912483a8c8c03d00fd3e0e03180612321207e315881e9eab19247a7c69f0cd53cbe39782c49e2b036c1624f138d3e122c3364f0b83a61542784c0950042435276fc2bf0c453b6692785048c1b183476ac77508713b4e26291c89da3017402f84d502d93b1e2fb85da919f17ac34b486580c601848c148199e2a3c2c0a38ec6900f1f1439790fa803f007c40388cf10322192482c2c3105f1cdc3e7865290333b4404a802121aa018c03088b723060cec40c830500ba01840108187231d206602e805f02ce20644828ed905c220ba768c3051d9f0174030826304ba17a49454ecd8a963b163d18732914f0ac41614807900e233a446c30724ed221e3c786ce90ef189418c8740900f02541158089054e201a417c05d00be3b3476c4807900e1a3c342809501263b1240fd06321f1201e16d896d10ee207c417822b012a022476882a7110a221c403811d1215221604b809300c6017c27a84ae90fb1f1441cc72f21f120be115800f004220e443e882f03c23b3a41cc0950456022402e806100be3b4c7688f4f04660a9c7aa482f80ba017c118822d1da9207e16d896d10ee2064115800f00423b7c0f08341066e007c16d896d10ee018c0308839105e241476c82e1103d20be115800f004207841a08337012a43549408f51114e20bc7978884907308ac007802103c2018c030811d103f3b3c8c1881f03a2075c41c481f903e074c4464edf8d4208ac04a809301120a9c762c32b069524160308f09120a051c0a48f12920b3c2402e80611d8a051476f4887928e206402e806100be04740348ecf1daa08b4769487d845649c243bc30700ba017c93b816702da036c07784b5099e21dc87d87350e6e1dd443e9279120a4a3c485487d8cee189494848778cee1894443887710fa22142f1926e9e5f01840e88ecf1e5e0b847214f2f9f063cbc1668f7ca523178c33f528f883610ea7a8c06300be13347824f4388763c9e1618f078e6e1dda767c05d00c2017c7678f4f045e3d42782c42109613b46007802103c13b3676882cd1e0a3c9c0a68ecc803f024c00f81048b07160c3114ed180ba017c7a18f07029a3b427a2c7bf0f461522784c05d00c2017c7698f45029a3c22946c263012a0224155528b801e00840f252858cee1e0278bc5b710893b6602e805f1d933b2476c4ee38c764a12764cec91e2e052477152898e8a1cea7a4d08f0fd13b6676c8f48a50f4a0c16a4f0d8e6e3c32942c2d50ca64a0e35d87cea503007c00780f4a4ff0acc84f527d89b6125a77ccf591ede051c77c527b8c760adc161907905a949e6487847d120949de02e805f09a605b293ac63b056e0c3c85552738f561fa2938c09501120a9a937c47d083647ae8f587b8a4db484421c526b8d1e0d3a786c7cf0ca13b66786814d1db13b260a281471d9149a601e807aa4cf07140e38622a26f016413486ce882343c41848078877f13d40468410872b0f9c1a98395226e0efa932c0b9082102ae05580af1b91407627e85011d713de601c92629eef3de480e84ff1eed3de627d85011ef1498e05a824700f549860c582f10271497e31e8696a4bb10041ce525b84fa0a9a92cc27d0486495e0dc8228a4ab16bc2d48ce28fc71f8c3e152538c76193a16cd0ff092d0b4616885ff05b149460be80c30245493e3cb87daa49b018414380a4a497035481d472b808e1caa894c17d024644a407f5249808600aa923c1ad0462446286dc189019e04121c3c3f9070d) (ReplayFast.packedGroup 6 0x1e46eb41b5816600dc02883b71d5202c40268e0302ee104c27c80bd009e396c6d58da7008a068437d86d70dba03943e8841906de0b2c16784690ef61dfc3dd87cd036a19543fe86ac876f104c05980db076e4aac246884180a23abc4b485bb10810ede059804d01b604442d38051080e3a142368667076e1d843e5865512d1104e04e808b0826014448e8ea8a3470144718ce311c6a0e8471950e380a237be6f78e9b1d520ebc7574def9dca3a941d08eba91a30e8472f480b9bb20e846ea41019cea0e8473d40b3901601440598e851d060e849668e88816702cc0288101021a37aa080c80b020223446f7501d809a38047b5c3a11c093b961d48f6a9bdf013470083a1259a381249cc5290ac524d63e58654901702cc006801d06fe11344058101009a24e2496c83b12330d0c8d1480b901601446f5480b9016043405948498d721952423d1f32595202e00e800d10160dfa415c737058d202e059844d0ff301340874519803a0034225837e83e33a141d18e82816702cc00e8019001a07c426984d106fe146407a8dee8e1718e432945198032003407a80511bd60e8c6f441f1a59602cc08084d7126a147c42484d70a3e407440583a708b60e8c48c844f1d3d02ce08084d7009e013400d8847259a24d497083eb1056146473e8eb71c0e3984059826b0742119c75087f91dca4acc725870b035608040f882cd1d2e407494785168a334b8426b83a708b61464871892ca5c3014426b804d1d523aac70184fb08be146449652d38ca242d4161528f8136026435083289b4b0eac1d88e9a927323446ef493580a224e46f548478202211c49a8da525cd438e27e8e349b4b0d0441d49358d0e135c04e808b0a36104a423c847259a4b9a415c0510fa620ac1d38eba908f04044238343107523462338934908f211c1c18da4908f135c348851b10764b2c468901d074e0b6c78e8846a03b013471b8eb71c0e13fc233892c91a34b2c424c4d700a201347198eab203a380c22f892c908f0eac75d482b80a21f4c76047f784e2491a0f3cec50aa1065e13890e282034a3c0cb88d100a2006c96687d302023aac4158ea91d5e0eb474d8ee51c8e4ba4350883b25c239da080c0510fa6006c0808eb71d820e841f08ea125a63b947258521009e39840d5804d1c0e026c04c86a1107638dc73e80b10402079c1948e9683cf09ac0bb8045059a0cbc0f887f703cd040602887d3009e013400d83a70746397c7028ebb1d3e11847728e4925d21a8434e883b1c6a39ec1008849108e02bc022863522021f0c81b8695214a0fb419787f702014bae3f19100a5d34b4c29052e780a24b967428e8b074e3a22971c301027136c675783a31d4936a61908e929b4b01446d88da907463692970c20110811f9610087e4a5bf05dc0d252dd9e1a229a96dc22f046638f296cc2311ccd0e0e00e800d0c6218bc1c152d3803a0034227837ea51f065c468928f0a1a0434746528f91a2065c94792d3021a12241d091731d054b5e2f285c4a5ab026c04582a6a5a723440868e88a51f2344028810d1d09253e25c928e905f20bc87d4197832e253a7d8c5ff05853ebe3e2872f114d20ae028804f1f6220ac7d752cf89120dfa966c09d0116103a49ccdef074e37b2468cdf112720134088850d1bda23448f9c48922e70074006837e9e971ae432749398cbe37c20cbc09d011613e448a8197082637b20cbc4f9032e24e47a54fbb8e661c3c1054f6b874a3a7a7a5c915013a022c7a584131d113d2e086809d011624542098eb69cc714a42b248d791ae398a799c5c50b8614a42b44f1d8136022c2e285e9054d3c2e29285489dcb157c0c345a38e5e0b1a2cfc5a30c2e167a76dc0e5085a123a704c08b001a01e26f1cde31e9605247724de3829a051476d42778c6a1a52080c2cd04ee040249cc48108ea24e26e4c7c51b8f1cbc160496383aa43e24a6c94d1bc637140a38de0929b25346e481491c1925360a681451b8d24ee0eb85e10aa124c63fc872a924b1dbc3c984bf0a09247648a894e911f0c0c4474197832e253c47b891588122452479c5e11e15237620c864291a30144464cdeb074237a2457c4b70fc122a61d48ec2914317a4348489d883210e2418c2b122e520ae028804f10470e9c72d41978cbe065a405c8f708f6253a3cdc2011cf91e4676282c0832f24d40cb8051009a3afc70484611d59197e04e809909e9065e0cb8099013a13d433392cc832f11b4245879105b6197c0868823101620ac3cd8196905701440279180901715b40cb81e91152227441888a08f23122c23688c90f2220ac45747919192026404e84f5091611b404d88f310160ca47e988dd11a219141c8879091a323fc18b88d091bb237418b89629193014402786492301202e04c809d09ea23cc245846d0d3e3d3c319864910163f4c3c8891d0722258c18c88ed1191247604c809d09ea3f4c34f88ff063222ec476c2ff06911e4604c809d09ea013c49d892d1262246425f85030f2240dc34a857b0ade3eea405c099013a13d404d830d065623b448e83911276202c496491d92c6202c4a648ed91fe202c47648f380a23f92405c6330c3242943f687970a0612d425f84b7098624748f9880a91e30c5c3da88e9866223963ad87ee91af080473f488f899e21fe098816a90df1cbc16148539c560814716483b8136))) (q (q (ReplayFast.packedGroup 6 0x4a5623e8440a5271b8c08a528f8546099a913c62d244d49068e590a121f148ce3f18652989b0c4462652238efa11a28fdc375210147ce83885a4811711bc070819b011625a27d7cfaf205547c63bb8737114d46ee885902aa36f077c2b451a38f8e44028b9ca1d01c2352a8b0d08b05854576312862916f944de3c087c5220144a63398781220f1f1494d50e38f8a193a868c0e108823c1c16341538336054a860c47b08fa11bc66b50738876412630582c2a03b19cc31a91c89e57441c32a4f1d8c6a3c4e31d8b389dcb11ec23e8b5e9db711dc8e44ebd89924a4a736c641248139a60bf90d09b5b00e403f47df8cee1f7a0f5c5a903d50efe1fa83be8fbb19cc3ee42ad8bce0ab236bc0bf0dad369e0619128893b107424e4273896e47c2108c27304211f661f387d88e8318943a047fb899a1fea0e0c1c103f504060c6810093d7179c94a49cf85b63c4a4c4c3170f6925ce0c990c292d312fc9194411816e1042498c5e523f5035e0c680d6925b06348dd491d850a412248ac5e512b6224448b805500b6177402c85e710c6075c11f87210ed60f6c1b988f891a304c4423c4ad0c420bea41dc05700b2472a405c28901491ff60eb823e8ff704c428c47f98b7a16742cd828b07fe45b486285668feb18fc34a47f38c3219a23f8c27f03f91f960db81fa8fa314ac2f285648dc7463408b46d9816e01f20fac1b103e91b2601f80f48d8712e426384c513d51afe26884528d5302e428f44a59d7641cc76040d781ae12922e4c68f0d16087c1324519884212b2289c18d2445104e05683e5139d0fb631190cd07af14d4015438d8c6a430434a438386560ca41a9c2ff05f50d462c592be869b035c254903a86370c6c1a6899103aa26621a6c1d103a626ba18dc9731312075c4ba42cb831e0ca2156c22104bd092e2ef854883d718dc29287830ca106d626083d6833f0ac4825400d8d860034026819f25962474702419fa59a06d400691f3203902ce1d08eb8813b12e420d843881171dbc3c98506808b1a5481c8652803306ac3f2400d8032007400686c3259e06d405987f90d860064045891d017a013c022801d001a027402a802f108e3ac472f8e3507ce0d4c0bb814d01520dfc21684890916039476d86d30db21a940f587d0813b211c71a8dd9013a39ec28c8383001a0ab4496409d9d620f9c02d804f1cbe02f4135809908ce3ae48f9865e8117006436180b3017a06d406d809d0116013c00e800d108e0dfc1e2842d0896122448e8e5f1c6a05dc0cf8e7b049609ac0578dd900f601e4184816b094e3ae41f584671261067e0068019003a0e042f286c306fe112c0cf424b805e124405e8e3502ee053407286d30db21b8c70481251d72129c710419f80320e0c49687f88203129c09d40778a2601da04cc177015e1caa00cd2cd003101de28a8690803306d400c807700aa015c4058da71c420e8470d4077803206d4468883b020209ac8d180af02ee02cc05e80451e3a026403b8e9f033e0d4401b896880ef468c41d81b5020202bc0bb83e1122a01dc0d2419f808a3a7c7368351006e1aa40d58e490496104a04cc6db071a1b2200cc1b511a220ec080826b0d861fe48d180af21c6199c0bb80b3017a011435f880b07da00641d08915034a3c7402c8e6925ae4494799401991a209ac8d180af02ee02f404c8019059646dc16686e10dba0d3437d831b033e0b7c0a1814502723882165d0e30cce468c0bb8ee5017a0114165819f1e3a3a546d780570ffa4ad43f987f10fbe1fd21f6c1b50d8601dc1f683e107d60f9c75e8dad1d723ac4795850f0a1217243484077907606d408086c30ff2468c197832d0d7e202c468826b015e05dc05980990116011400c800d0ff60e8448a8e9122ba06840a1814500ee386c115813924c20b7c73481b10e2f446438b9136a2bb05dc05e80451e3a016402b8e6923ce386a3fdd1a3065e234413580af21c6199c0bb80bd008a3a7c74a8351006e1fec78e86c912d239b48ae81a109f23b6a8aec019028605149308e209db702f436386d31db51afe0da88d11076040413591a3015e05dc05980bd008a0154017814d1e3a068427c89151d3e0d4479586c70d7e1b4c1b880e49e57027404c83eb09ea3ae278ec6fb0dee1b74363838d871a03fa41dc6c30ff206d405992cd2346438c0bb86671e3a4b5441d8f3304560cb4129880b005e3a9e0a680a91e55234602788d11cb1210621586228d8702cc06d92aa8d7f00bc02a80bd02ee210405486c30d7e1b7435686c703d603f2704c18508ce03fa6d5c18501f91fe605980db0ff1369e04c808b003200340b092e300ed0fa613783e8882700348b042cb828638220dac051016606d4719841305964b3475442cb89f201440268e0302ee02f407f86dd0df6022c00680b105960682420c14d108125a602c81b10d512106054806c836b02cc06d81b525551b5e017814901c90ede07282cf8dae1b9a0dac46d00a20edc75484130166027404c808b003a00640068489091a0b3c0da85090996134c756813b06fe0f1403c8e1d1d363a9c6eb803722b90b3e059805108260edc7548e3301620134701817709f202f40278e5b1082068437d86dd236e0b3a420c0510166022c00682ca859f4a3c74941b5816601442098e33076e022c006851d09ae21048b985a71d3606d4165c143029a) (ReplayFast.packedGroup 6 0x50263c087e70d29501e3c087e70d354f469e889049e9718e47a59080a80b0dc48405403898a3432a00c4c119e94ffe08c816aa6e70ac484f45678a52159a8ecc63923b147be15882d4801702fc00551d3a6e6474a3b9c7690ee5048e23f837123de0272005c1230dbe002a970c371013942168428652a52b004c014837ea4fb0dc46b051d3a3a6130425b8ceea3a733c425d8d2ea39317f49364cc3995e130466150c1a3a61cdc16086050bfe4722772c41b24f931a6158863b05a52e566348c8296fb0a5c1984b5f9dca2d7c5ca847b16f93b968608ee509022d4a860cb5908fe2dd2634c48118d1338620c926c802f017c00b93f2997f33848608cbf27fd40c625f92949ac312e49704d3da7de0bd2670cd3d2062338269ecd231a7a11e46614ce199c211c46b053ff9a5611d466553fd8c6a4ed29fdc4dd09b6355a9fcc47716a94fde1fd84f497032e045c784d917112e0626e84db17014fd652085bb16b93cae3128f2aa7e70bdc17c806127dd4fc602f806105f123de00688f69edb3db47ff85011ee13db627e84fb1ed93dbe7b78ffd09fe40029f7c2bb057a00aa7b3cf67065e3e325e1c63b0c722f0a84fc62b213d474e3e791d2a7db18e431d8bfaa7d7039436a81a0a7d3072c98b53e78812336a9f2c40915d119be2de866ea7c703bc0b85319882e182c98c53e1855e0b029efc619088619a2474c8e90d2d4f760e882c0a58314bc29492c08feb13843fa53db8b4216749ecc40120e14f5e988831711d14c6698c8456a7ab072c87553d3a0c207829e8c0db02d54f3e0e8935aa67318ec99c537b8cea4dea492c46f1249344668885f90c0a24129e6d1012797411c3e286091b8d1e462ff8790a5974b2c32a53c981de11629e3c48b241d4f1631586f10dea422c33f86050585054e26181529aa7136c6a953c3862e1a629e0c1d703aa28b26bbcd77097612dc6874d779aee130468352a3a1164a8a9dfc0ef08ad4ef60eb9394a777075c0ea8a32a773138426d8d60a2c32d9c25d8b8a9a2318948b04d099a2212dc2608d089af318948e44d119a2212ec6bc53b78812140a9dac6370c7235a28e7c625239d40261d983b1075640229d9c61f05e94116822864ea76313342108451241e4ebe1ae93ad80820e029d5c0db114d458699c87b90bfe45829d4c65303964b2a9d3d05f0b3d4e9623c8d5aa747074454a53a188da4e84453539da73a130426189eea743036c907539f8992261a9cecd0b0992283a9cdc19b24dd26b69cd8b67099226b29cdc4c10986269a9ccc4cd08424e5e021803f08ad47e685b811923f14e563159212a7270c5c82753919a6a12ec67c538f8c561e0235bc6b70ca14e36842929aa7170c5c4185389883a34aa9c3c5e10f013b5676a87a4a70b1a3c269813b05f5356620c8d58944b075c0ea8a24a097058c132453f8a7e412a9c1c5df06ee49b29c0c47b06ea10e29bfc4db1f354df625c84c51a114dee20d926ca3cb0ac43dd91e4a6f30ddc906537789c2356a9bac4b9097e2e2a9b9c4b9098a12fc68152f183364bc277bc0691ded4dc60e88a849e4f3c9c220536f83aa28d29b6c4dd0d294dae26287bea5eb11c420c92f4a1eb149431b90f48d630ac432286b0a1670c3485953699d8a0b1a8f8d1f112d14d9e20c92f5114d49b6314926ca6cb075c999d333205537261588dc90ca54d8e0328158a6c311fc815533f8c6e4cfa9afc03b00fd4d760eb935b85620b02468c4cf060623421b5c36906d520ae415867ea6b30bfc913535788e611f46ad5213a42619fa9aac47d26a7038497b49f9a6a64d544f384c113f14d5626184c919e14d4e26284bf098e27b263ac03b00f1276663a84c913b14d4618b90dca6971e943d387370eea4d2c162534f8522097a9a6c47d25ed145e1f88516a5ef3d0c97b52f1862e4bc29a5c60b087d441e9069106a69342d432753478e720b4a9a2c0e11e864cb29a1c1cb05814d06214813709594cfe2d48650a67b1cd439b87750cfe180c21f533b8bbe07aa824d049087d4ce631591c8924b137449289689db3137476c5337a0ee0bd40c5813aa66b41942a5533385623722998c6490b494cbe87d82c305622eca996d2cb0ca54cae031902908a2114c1ae80eb00554ca62da8b5ca64f18fc27087e0a64b48c4281532381420ca26a9c4dd1aa5471631a91c4a6430c14913531f8c4a189c5ce531d861e46ea47ec00d11f94c6e18b91ba9e673ccc2b54edb8c723b6a193c18b064d4c6606d82c2a62f0ac416253158c5a1a7434853138c160b02988c641062e1a5a987c5fb0c9d4c3623f8cdca61742848bd527f8cee18ac93f530986224404848917aa60f10fc982c7750f494c0e87d90b52201071e0e381b90ac9468e8d187e8a60311cc23f8cd4a5ff428c34b52fd88e62e1a97dc36d0ac54be60a28332a5ef194c839c7c50e5e1dbc83952f59e0e10ea979cdc90ca94bc639888a6a26f19cc89b52ef8f8a19527d8c7810f721f148458fb10ca14b9e2de852925cd4bb60708a18927316f449c5211a42210fa974c6671c5d4b9e324859aa5c71cb41604cbf88ee120465f52cb8b461f12849c41b250218d484947d381c24b2a252c7d309494b8620d91c3212e10e296bc4e11ab94b5618692eaa59f48343e252cb83360cd6453924306694afe2da92eaa56b422c3c352ab802a0792849d0930ca1)) (q (ReplayFast.packedGroup 6 0x26c00685f711fa23fc44c88bb063240f259bc3c309a614ac31788470b1225ce31192c9057d211e26983fd00c617dc04d802b0c964b2431147b787fa14ac31783c5004e0da415f86230b12192a32fc72d0e6e40dc3e786511836368c9888ca889332d045d3887716690076184852b0bce08842ea865f003a04c4267884712e60be20adcb6d08122d7200ec4990a56179c11085d50bb20ff41e2835d003a197c031815b09aa2cdc49c848f0f6d2cde18485f722ca023c69182f88f6f135416e92c282b7126432f862f0a56179c11085d50bb20ff41e2835d0ac60c2434886a312721984331905522ca056c13144998a56179c11085d50bb20ff41e2836906ba15a40e587b70cbe0eec2f5830909a64c5497982af171e094c14182ab237e05b406d8119093212242368d831a0e368c16c8d011a5649f466b44999b0611443548d0709ae368c24c87870f12422c3f682c50d2a190459b4b8f8cbe1edc2f3852b044217642ea83fd078a0d742b483690612134c98a92f3055e072c00e806304c601cc5f684891b06341c6d184d30bd6306c5d28641171e029409482f902d60c3406d8f2f0d2d2e3e2f5828f05f204645c74bed89a617ac228947d1a0e0be408c8d831b462e3e16c8d6a8f6f197c29585e7044217542ec83fd077617ac18483c506ba0da42b485630396169c69684d325e60abc5f6825305060aac8df816d01b6046469a846d0caa1f143e1872f0f0a40dc1629481171e12743db8b4996920c5c5984b8f97122e3c789c41d093534d622886a909ae468c9be8d3509321e1c84587c7058a3c4c3284d359a6a51b28d1d1a304ed34d69868d3497db088429585e70baa197c2ec83fd078a0d742b183091a5a4bcc15785690c9a0b740e5801d00c60eec131807328fe1224110830917da520a979c30920ee0bd409490c297db169c23686550f8a1dbc39784d30bd62fb417c816b061a036c3a082c525e62dc49708b6097db169c23686550f8a1e1408c8129238602942fa93fd25e612745b98dc917d94bce9798b7ea90717ac2d3846d28d952066c28c052622324aa3fd47d02b70be40ad8116a8fb4174207851e9a5b179c29582210bb217541fe83c506ba15a432f864d05ba158c0e5801d077634b4184864d0b4e17ac31786a328de477c17a82f909aa0abc08c92c308da51b4a3e92f3174d51f694d838d09b61f143c291c31a7551b66028c931b0a0c5c3db52c3997e3a2a696c65f0a56179c11085d50bb20ff4031864d061218bc35191df09aa348c17c828f05960aac1318165091e0442691c3090252058c052828304c5197e29585e7044217542ec80630c5e51ec32f862f28f6088429585e70bb217541fe939128da18841848063077617ac69183c5003a0d748cb82f9023204a405282a104c6058c0ad932108ae35dc6c1938909361e243f68da318024ee434a4d019a020b646904d23a586088429585e70bb217541fe939128da18841848063077618bc1e2801d06ba158c8cb82f902520294150826302c6056c22b82210612179c9c8919705f204a405285f527fa169c32787c50f0a0464a3d85eb23a651f424d91c3083a348c1398d2ca8fb4ff432787c50f0a35d4a1a93fb0719465e18e91968cbf4e441848131099e211c17c865f20b94b0e961862f205e51ee2f384d320e951b6031830920ee0bd40948131063a029400e83c4a7230c2403982a304c54b0e236852b0bce08842ea85d907fa0c2431784d50d2251b4184907705ea04c419f8263078a056c95d92c2a6fb4df49c84d2b97ee353c64483171a66353ca1f8d2aa8f32e1c23c8b5ca8ef2d742388b86a8eb106c25c941a83cf079c160547389c22e1a9e6c1d727992e3e5b884bb171d51c609884b0a8df023c0468328a8db18848ee546b897650faa34c5b50b6e29baa33c4b91809519626b8988a8c70a0419454619a6212ec67a545f862e0cc2a2ec5b714cd516e1bb945aa6271cdc989541ba8361f52600c63f0c82300216cc63f09c2107416c8694a4371a74246921a9a0f341c25c84bb19ed341e69984c51a0d516e1ba8cbaa8b30dcc2dc88f2a8af1cd43ba889ca713106c9c4545589aa114a76dc6251db51e463c8854a87af14cc1eb54538972106ca28c4e123f143f687e846aa3f31f143e18785206e47e424b52338c6a48ca49ac9350a95471634c91c50fd12bee23b847d15f5513e2db8aa6a89b0ac432087aa926b1e8c49a471784d21c5a8f2c63b23c9512e2399332a89313145b354479e0e10faa22d41b0e5942061bb837519711dce1b890810ee60f72a21c37706ea32d2a20c30d287f18fc20e84e105b242929b7c1d726dd50ee26a943aa87b13646b6543b939e1864a17536fa6de2aeaa1cc37519f150de2fe87b0a86b361488e8d6ca8672624851d0a326b550c631f8641166150be077848b08a550b618b8b348e47075c49d823f0e461e9aa15c29714dd50a692182c2a84f07a42bf4f0589aa04c47824c6d881231b2a12c7790fa9508e14692b6a843158c02181e0a83f194c81c8696881b028420643d989fe0f623fcc5290ff1507681b88cea03b189480e541ba12a125a8fac47b23ea4202853d0a7013950662048c6ea82f11ec2378cd4a82b4f3c57454139a5211d4664416f807a05baa08d3f70961503e9f7922185f6488417b4f2f9e5e1f9aa06c1b70b41502e26084bf16c5) (q (ReplayFast.packedGroup 6 0x53be629831918111fae3d687eaa9db0f0c25554eb8c4a132489b54e980863baa769c6870d0a03bc76954e7a132125aa5cc473297247a2026c04d27e6033c01550798c8241e27a4c6411e921ed2a72c52b0ba9146626685189f473e8c1668fd0a9c73c1c4b454e183aa1542a6fc639105d537629891d6a9b718fc7a48698a9b304c431082f6a69b12fc9a654d18bd65342a6bc4c10f0153562ea820f2395534e18182f6a9a30eec2e951dd89aa477288ec11d2239533e07088a6a99b031405e843aa9970acc17254c9856e0b4aa63c41908d1531606d810ea98704643e054c189aa4222832d065049552fe2638440a97b4c446959082a9770adc18782d2a9731f14a5bc76f1139473618091cca96b475c11093b2a3af179c8eb5471899e51c2a17c4d5285d4a8635092a0855b0c04156522b8d3a48aa5c7c4cf171d4df62f4937ca90f19cca43521f899a487a98fc62b263d067e315819e8e4f09ac39350ad8c4a42b2359c0470d6542ae0ba90aa8d4f015c35347f98c921fe29c3c627270d52ce2819231214952c615182a1014952be25d87b8a95b038487d5405898a5012a55c04106fd52a624486bea217442c32854a78912146aa14d429261914160cd84c30a091f8e3f1929aa94b136c3da54a384860cec17c528f80e64a3aa50c05f00c612c26accea11ab23b028fac4bf23e9005e1818093012a0ca400b549f8a5a0de42b1456b8ad61594296837ea6f712e49bd549da1b6043aa4dc307237d526620d843e9987330c25f84c519693b6e2608edaa0771084212903aa56b135495a802aa6fb14bc0ee8564880b13b42024cada6fa32b2a4bc02b025a4fcaa4ac3170d6d524e26e903ea92303bc244851b02ce035c22952ff86224bfc87c548182325202a47c4d70a351b5636a80e4a91b0acca3f548b81de493aa44c22d0661521e33a867718a152161bc842308ad520e2ff90a49f2308b48bd46938d263e429ebc05f00c20bea7dec68702e13e161888b7c9dd7018c9eb4ee983260bda773cee71f7a3bac1188f8c9dcf3b9c11682331dd13b9e773822f1f0952061079206957b0c5c1888abca8ff0c441724a5994b2131452d4b8f825e2e3a965c0db259551f613e82830ba91036046840ca14714ac851546d9f7e3bb41198f90a1471594851944b8086158aa0fc61f037650828c4c02523114f5e1ae802aa253189489453d1817a03fa1b4c36907894efe2448458a76b13549df409b8a56026a9c4c30d0e631cc4160515d8c564572093c12702d548163209204a6fb31941878c1ea61b0c4419952f3878624c26acc3a51d5534ce9c48d591a6541e69ad907924094b0e09584aca56b03ac181812d02d54a1e2f18a7e9a6b18d494391e8979b34d45e64ba986222ea293ec5e30481292652a8a63061e29aa523ca57148e292264ecc9d1c81448614b823884130744104511187523a12851c52b0bb2448c2b25093807a43c264ecc9d1ce1026e04d85d494af0c5c18c8a569e5f0a340fc4c2f8c6a507a022c6350089141e2608506979b30bc18c8bcc8a0f102428342e78622429488882e69da713b464484f4993b080472a4c89825605aa638c0e702cd2e5626a9029005603ac229447b972a31c4644847b19392e565ca847f08fa31aa6e4c31105c5309615f90cc9783309418c8bc09a6b0c5c1888bb88d370c4417191110d3534b667684091a3d34ae39e87e89a47134c98a4d01819603343114c018c6a300266bc4d502e123fe47f8e70977743e4188930a91770acc1588bb08f6f21f4880465fa1464c4212cc1e92105026e2f3852b04b215940ee8563008617641ae87b700c60c243178baf099e22ec34886a30cbe026a412cc1d061e318a32fc4cf0a5618bc32488250c464b24015409b8f6e179c29585d904b2158c2b2804303ba2ebc267835d11760ff403185f70136027c015812f0cbd2ebe1ae884787fa0f1212cc5e7108e1edc29585e70bb20ff42af82591272162400e862f0bce0c2435186910a56176426783c5004e07741b48ede84b314ac2f385d907fa17dc0ef81dd0f6e14ac2f385d907fa018c2f5809b013e0a0c12c84cf078600ac09784290cbf13d425642598612179c131852b0bb20eec00e83c5004e0da412c4657a56a43e224cc6671fb909660ee85a70c5e0afc31186330932196c32b865d04b2059408b449983961a8c12c84d509322ebc60d865f26b52ebe32887c50e5e43e49ad8bb1175e2eec8498bac893312645d247b78bce1edc4234bed89764c9a5c7c429095925ce23f8b7e9167194488093b49133039c0b548478612099412f807322891ede00e85e70612134c98a852b0bb20ff403185eb039607740ef87b70ac60d741e288bb108e226431988b312e52cde18788309167134c59b88b311ee00ac09780eb02d52cde60d8da3271632a2459cb37116620c41879120916722cc5fa8bff176e00ac23982b3025e4f4259bcc8f1796512c6434973974e2d3c9eb8b3491770ff40318619085200ac04d88250bed211e18485e70a56176400e84d3262a18bc0ee81df0f6e158c1ae82dd039617ac42385f521aa226431988bb1d1e23fc5378aa514a22a3423c8dc891ff081472a48bb85ba0c8c5d288bb093123f631284731da522ee5a08ba714822cd418c82051f412266269862f12e51ede1fe80630a561edc1e18b370c3210a4015804f00a2) (ReplayFast.packedGroup 6 0xdcc125448591ca49ba241c69d090e19a21f4cc8f189a35b21b0cecb1e32051c78741499dc2051476b410182923d1a006c101001a2a92170ca9f1486075c519421583a2074c5ce41018202085454e429f853e2ccc0e88ac8853f07540e98aaa842b16a455141018b6216dc6cb400d9b3616b46cf40098b72366a001c10109a2000c31886a10d22541c241800905c21134a878215068a003402085d906c214e4074950c842b0cdc08a41018006134431890750d421a4405481012a0e120c19684f9034e1be436086e3089a146c95485132a1e010408a83370dfd01ae363852080071b8c2e582e100120cb427c81010152069c37c86c10dca120c35084d12a0e1134290851b07ea1a34388834f06961bdc16f806b0006456c6fe9251053e0bc4242400387ea010416f86e50892113405484d1000643dc14f92511bf101ae020856122e9000e032825d00060e042ad86b51335000e16f81930c620fa48b280030d6a162486684f705de12c2001c6c121ca01ac00182151c791c1e01183808def1344350844d0a361484224851309621bda35ac0651dce1ad472746f787ea452420746e389a21a84a83844d0a36019418e86310a420fd4183818d0e221a4494e92cd111a112400486e328e245248cb46e387ea44f419546b587564b6c73b45cb8d421344a83844d072e14821a0c0c301fd0b86080950701de27920f9c5b7131506a629585e50b95002626886a12a0e113428d852109e2129c1ae832d09f2040405481a70df21b04372848307ea1124020863101d2045416d8009035207ca0c3d061030d07ce1ae83810bca14ac9548623057e41842e191d0835302a419685310c461c441c085e525521a4415f833724ce42e483086b50dc63cb47c08f7d1e9a0b849284009aa0e1134241811505b603a426880650d42146c29084f1094e0c7402081010c62192c40a86a10a36148427884a709220d7477580090d2217941c04009835215b430b832d09f202a40d386f90d821b9437d87070dba1bdc346830505fe0d0419b86ff0baa16242cc800903e63d4c7988175018604920f9c0a91ce638548878dfc8013002413581f3040a382c74c874f1c4900267288e110012395a37fc0a9123a448c35a8e3b0dc7390c6fc910f1c1d1ad6054915b1ce638546fe910f1ca5088e2fa82230ba9120ea8381070905172ea3e9146890713442268482890b00c48ad92d900d5120e35086e30a350c76183816c84d3499c11441018202541a0a8c4910275040638a8143028e120ca8286a1065a134427c8631085a0104226851b07ea064c3888aeb05be0bfc954831d069e041c14f80c924c204ec177810109220e5c2e581511c060eac705855b0702433432e85c482a3135c186815101520cb496f86fb0df21d74872876304d239e43ec8e7684d3177424284611cd608bc13492472232391c0d48561030d121624287d71ad9172e0548e071d563acc73e8e6f008e05dc1f3822f0e2e06a40d890d51cc10fa62f285db06c20e0214fc107015213e46fa804702ee069437f86f70d6a385414f8e130b9a172c70f83e91c4d2bae26886a10286051c38a844d0a36144ca8584d10d42113428d81430a2618c4a8284830152051c1fa8711065a13e42168691069e041c6fa8177034a1bec3ae83971c3a388c57584610ab6121432685c48e2b1a8426887152a0e113428d844d1c330454371c1910dc537861f8840e8e2b1a8426894a72a0a05340a3814309a2143438a8453125a378238ac6a12a0a050c1fa871106960bfc28984f9065a051c24195050a1a0fd438895030e2a54140a3837920a2387238ac0a915d6157c0838df502ee069437f86b51c2a383c70c82330e29543617f801f0055540e020838106b60b6c70e85c515d7388c1d58e248907543434686a12a0e051c2419511069e041c6fa86a12a1a1a34a88834f2a0e0d2c268844d0a360c3402085dd09ae05440a180650192498416d8aeb0bd245d412e4aebaa061f5c5755511aa0e543e226950509a21a84363c51b07ea1c42241d5052a1a541c226814301520cb427c842d02ee543c06481a50df61bfc37b875d0d6a1344350851b0202011c34683f500aa0cb427c842d072e103c05c834b24c254442418e7d1d6639bc1f382690d8d120e2308482aa2339dc735829f845e09a414f550f82ee051c0548e23034a1bec3ae848308c20e5c70e550d8d42134405481472a0e113428d81430c624aa428990750d22010419684f92a1a05e40d286ff0d6a543ca888e15045e08cc70991231c1d54463189510aa1f543ca88c9191c2d543e19687151c29543670c950b866e385aa84c08d0142103aa83c6a109a2122428d811108a632ee0c892ae95d72bac0348cbaaa0b1a84a7fc4d129fd540e5768069197944ee008913aaa030adc17254ff8912148289dc027070130960148027184903f60bb913b01f953f62f48562a9f70c242f38d22a0df1a742904f6f816241ba7b6cf6d1edd53e629485bd0ac90a160df828521a953de141912f20a953d61f783e50a0553962f294e485af011c02482d6883f1b74356841f27a14f2e14681fc8a2f13a428b84aa8f234f2c2fd8790a7974f2c32852f781c2131c97b46b98d721c2aa79c62b23c9150620c862b0ce647942a09332a9e31a0c49c51c588ee4712939d27321491e361fd83c489cf139c09286e50f19))))) (q (q (q (ReplayFast.packedGroup 6 0x36a6319865316cf11cc54147dd85aa117c3da4527981a364c33981430c4a18cc3a28b671a7644f415b83190fba11cc20c91e91a6a48cc61787bb0f8603ec07c84e10a4e1ce416982790dd305243e082130dd204923eecc0d1b2644f418c82b71a761d140a186191b52354426787c1023212b43ee84d71e911f763ee80c322c536a633986251b5144f66c98b671a761dbc339862522b644f46a88da9897236a467d513d8ede456c6c9861b08e610648f4913d161e2b5427084b9228f0c0c8fc513d88e61dbc8a38d930c360c2489e8c36a2b7186c30c915b228e2bcc1848f69186d456e5838c4706123da25b3d15b181a1cbc9ae8b66a2d31f0418c811923fa48ca8adc76f22b616dc54591471505456e3b78df71706451c5ba514b862e2df28a3c473223144f6a6e82210bd60bd41868c2ea23310641bb84c508713da68fb9471123a4fda3b2c5b50aa11bae0c984f48dbf179c11085d88d8b0c0c31891ae877b19d43149474815b02bc7b4406d860e0d2a002c3e3015a0f2424981250dd61b7c3b286c5077a00140364fbd8d0a3ef2887c5f707fa176284cc0b5048e496a848c2dd0cce0442732c1b71cc93e0e142910304c93af613e8ebc9ed309bc3654f178a5615a2784c0b907ee103a763c49109ed0e4e1d083929d7b090c1534e6b831e0412734c2430549399e1b390509ccb43349244719812200a4838427584ea1c62116c201045a1f2272ed2012995160e2c485829ca70c240398170995b2df492193dc976b3a841d08eb689f7140427d8f68903317842ef8af88203040440c46e38dc6317c1878c1895c33054651830f18b52b665678bc7063230a2567c31706222eca55fc6e3062e0c445da4abd957a2afc567831915c12af655e8acd061e2b625e6cbcd1959309e8158c14978b2f1418c8c269ba30c046e84e5180f2097271ec4cf25851ace05e86b29c23010407a4df39d1e39541018e409bcf12343344dd1a0ee062c17a4dcd9bba37441028dcc91ff23fc747449f831a127c09e485390a638e26f2c1cb05592ec620d91ed092922161888317176113ce27988850149322e6f38df3040a379240ac8151c7a384471e8e3e97530c5c5d44a6597f231141878c8a947328e45128a649c7b205410382031ca538461028e3a9c17178c11f4de38c563af26e5c5df15c536a62ef878092cb48b404e4961875e40524aed29706f9255e009914a803f0c1402f94a3003d23f631c88fc80cf2194033494380c6018402f82f905fa1a3c31084b0927f03847054933a0564244813406780ce2572487c6352175242e499890f096e242a499c4bb098224fa033cf1700cd121624289889227509423448cb80ba0184341868704c9019e04b802320e2019a458c2ff27ad21862f38f82907b426424d43e78c36187c2cd436180d20f72119d1930bad08be15994288423378c1b040bf846602fc6e5822d1ba102fe11782311c7d019e432883d042236a4033857312ca02fc2b988b10c82255c313806300c2017c2eb85db0bba1a2c346861d0c3e528417d89131266250c46584e1097607e618c87e0817f025404b85f680cf025404b85f7012a00840fc80631cba0f9c02e8dcd00be38440308e510096024c2d38e650ade25842eb85db0d06179c30f866910c2244c1c180bf00d2019c7348e56926715cc49940bf80be384405f80c31bca04246fd4da98c2e025c04a806300c23b1a41ec96d0b4e192478491808fef0bfc17c42339b9e38f41198e66842320f44b685a70c92084433586831f050d4e155825c842319242b6809500c2008402f85a721aa168430f821106a6007a108c0950042435472d800f221e0184735820304221c140cb421180c239ac0d8805f1c3a01746eb8095012608c43fb821105be36a241ec83d12ba16b4422483d907a0254007802103f2396c101910f83ca391a883cfbb058944160148027057d43f6180824705020bec0c580a4a1cb19f45e4c5b7179142c6015813727e54236295802704420af48eb918320ee0ff409b83c49f0317a41bd91b69efb088418082ad1ea7099405a80789e9b0bcc3114f4789861e02798c28f0ba93cb61fe91649b8f371c304854c9e33177c3c841b3835606cc1604f0f8c763c349ad4ee9947e2e440e98ab49dc34f049d18b129daf177c1ee92990aa13b2e30482c09d6718bc31685c49cf302dc6f04df78bc237da3cec79d0a911a262928f448d031a2434081930a3539be31d910a9c9f16dc6b14e278bce387e29885d49c2b07543db4e138c8a509a104d1050411383e18790270662083c9a74e0b898e427a703c631061246ba6fbc1d70f21126624c900e9a0748348714ca7843a41da626c01322d130ae14592b6979307543c84b9d8bd21592575c3190c7616c4472928322012aae1b884c50bbe16d4883491d831a3ba2472c1e92991235e26984cf1a05205646b8e4e8fb3011c0258e0282eb05f40ba8df68ec71a2c346816c803700a4010801b00260c0c69e475d8c6a17849e6474f8c62133434847298c7e43f48524717817a05dc9f547158996134c09d4711807643c237fc04108a11b9644e84192119052618c82b705c50406372810102910a76394829c8df3032406684ac8def135422b46e5829a0522371cca718560c645e446c78c8a07a4a5d46c187e60e7235ad027061e42c234ac4db206e4254a1b86948b97) (ReplayFast.packedGroup 6 0x132c9c24cd989aa4caa00bc00f002d32262678c88999f14b49604bb589723b92405c4c726a91b5e1ad836508ad10066678cdd09ba33621a0c5d30bb2100440542cfa5720b3c36b417d82fa0d0219fc03d06ba0e0219cc339067e1a421abc357176a0e9c1d18e9e86af0d5c74d83ad1d514f0630b861f1c594ef614581fc9a0713041bb847d1a054c3e31287b9239e1e642fd929e9ed312048b187930f2a1e7c3e3930f253d12563ed937b0f123da424a52cfa59e19529dbc4dd29651fce24587f3285d4e8e39e82d2a46313749ab4505a46214129bcc7d521de54028a7c64511c907e626e81f88f07192497392d1229e398a300d1cf0c9e18043c1537586320adca6d5357833612129a7c48708a54cde957918d08a5465635084d3060e465429352fb81de045a970c48923b94b7e2698520a5b7036c9ff52d9898a4de289bc625226d4b3623f92e0914318bc45052c389a2529a555c47f15554a7607094bea533361408e8a1ea08305ec0bc87e2848301a42649041048149860e881d317353316313862919893d1e2f18f46a4b717642e99251851217da389c0590e2549268c486c886cf44141b35247844e0722906d369246948062ad85c0a3d718a48f550a9a1520b4a8fec63b221318948844f178bca3c5a8fcc1d50a9547de33b82b70f7547b63d08e128a9718ac3df867f0f461cdc2a551e58bc2075c3cf872f0a973b2c2a551d38a4617ec46785d490fb21f48f451d188ee1c2a8dbc46f223146be8408cc906e633d28b3c4c50fc1458e26093b6a2c313dc098832a834305dc0d041e78566079a8adc58d2795451e09c813f031a12aa868c36720e1418e5ad8b5106ee2d4a822c4c721a140fe35092a898e70c3c18c8c729f6f0fc41e24f69878e0f2c81f4f2f82da00e40b54ee38f7218042a44eab86020884846801d266d39b62f393208193032409d4e65807243ca71ec03900f138b61b3839a871b16942d085eb0b4e0e32714cd8b181e2e5c9de8b189b534f9c6824baf975e17626b9c4eb1c7935563b285b5208933c60ea88d7058d311e7148e2d040238aa61fc5e704420c041324c378c56413a5b3c37704952b563009046951f0c240b548d79d8a1532417cd050bbe35ea38fc4db1abd1b4e6aa84dd1ae51a966ba93fb1b0916fe34783488b1f3cbc2ea45278d420c1c1a44357976a3aaa175c5310a5616fa027c04f1cc909de26380e106261102092c2390e3e0b0207cc5eb29c903961758c0d0562357c30c861b024a0c0c13b842d1b2619cc0a186250c660cf48f487c50f861cbc3c287390ef20b5c293841d09c24794235923308d203e4186835705820b0c17b81af006a039408c86d3093a016c35245278c32186c0928d2f1ae90ede20e945085d709dc30c833d1abe364c30c861b024a34bc5c584e1083a0c0c8f4916123f1049613b8c0d1b2618cc30c8125188e0bac19e91e90f8a1cbc87c8b8285d710b40a18b8323ba0c6415b846d24663b8c4178185006a02f48b3412598aa09dc2168c0d1b26050c30c82b706320bac8ee846d23d23b8c91987c501f603e4270872f0e8a2e2ca6f94cb21f2049401a83b685d709dc30c82eb067b11b48ee42eb84ee186426a8d93181a47a43e2874522d109de6068d930c66186c30c8d5f04ee133c69782eb187e0adc18c8527067a1ed497587e70fd21cbc39e82d315062dd410190f8867b0c6415b86330c32135c22f84ad05aa046439d87450679149e18c91e924661f1426b8745095a046419ed4cb16e90bae30c861b1b2630346af82771a5e11cc8f487c3206e0bac19e87b485d7364c30c861b181a09dc69784d705d60cf618c8c5485d709dc2678619095a04646c98d5f0c3630342938d2f0b1e0cf430b82eb186e13142f292fb29710bae2398c2f0bd647a43e28745056e0bac10794e48b1f133c69b8c5329de4d5c8f492330f8a135c3a284ad0232532c5c842779abe149c6c9861b04ee34dc6b8935709c247a491994ef0606163a13bc33d1abe30346c986490c2e09dc2f485650ac6072c1b688d716ea32fc99948d788e652e4999937484ef09dc6af8c0d1b26186c54791e90f8a1cbc5b3841911ae2c3c27084b91cda451c56a48d79b26303413b8a8f23d21f143978b671abe4f3c20c91e90f8a1e145c5937509c2125446b804496cf2bf49e78b74951f09dc6af8c0d1b2619cc312847319e22bf48e985e316ea297e83193ce84ef357c5b38d5f1b2647a43e287c30f0a40dc5418a8f083212e4270849504ee235e1dd860f8bd624c219ecd5f181a364c46b860f067a2a3c30c861b1a5e133c19e88d71b26169c88087c50e8a30348b48a5e867b186430d8d93181a357c46b860f067a34bc26785a722021f143a2916918a934be1818f688c1f1244276860e91af192465f460f8b4e44043e187790b221924319848f0c1d0cf619e8d930b4e44043e2872f181a2c3c9e78b8a867b364c2d391010f861de430d86190b22357c60686490c660c2419e8f6909da32fc2478d750c1f1074270923308d60b347db458f9a6e514c6b8433d9b26169c88087c30e7240dc3e2876f1abe149c60686330c32315415b83190fba34d4975846709ae138419e8d71099e12b45c881190fbd0cf6184858f0c92183c2f4848f1fea3f8c191833d0d22133c46b8d2f280a3362293c6330a4e1f1432885b71b522a2a89ec0af0e49)) (q (ReplayFast.packedGroup 6 0x12e42628cb28a7f17846e5453d8a7e14f42a1860c9a0749b42fe8d78849713141bb8d030bf617f476a824aa1c74b6487152e383aa149415886b125c55436246906eaa17083c2ea550388e63352a77c06502cd53b6182834ea9cf02dc20754df8bbe338a831c30120c54ece11093b30dbd53662e682f880ff01fc8c8803b1e2d51c618194d928e1516e3398cec99cb0c0c1c74ccb9996516c67254db91ee27a4a76802aa993188c88fc8f7223d03e610780f8a82b505453754bf8bce1a42826c675209952be178813c80df119c03751eb883247aaa53c6a10691528e0e59332a5ab135c96a54a18bbe3fd2a4bc6a1060e0d3aa48c0e123e1069e7178e8d09fe3a220d1c5e70ba9020e0d38083034548262669208a913120c24386190d7d401e429814d1b993fee24883c49f5b17a47034573a00e3eb42b98ffaa9070c3ca449026882305ac20881669feb19d4a574f3d9fea3cf2987c2b1261d51fe18485e91a45340e2ef8d028d7311cc35c92c1898e4b0229fc53f24d941962ef852520c93e8e18783329e6f3e8c79b54238c9219b2960c47311393cee7fa8f3aa50718844f49211844e0bea0b7c04102dd418e11091ff05f2187c0c990c323ad4086210903487cf187c30d86210b42508c1f35013a0be24c2774d2c10586181430592109dc3135422c4edd8a5e06dc2b248e5861e239494190aa960f2bec583847315f92e5e7708ee89717418c5bb837116d12e065c08b97171500260048961a8d2338c2dd8a9c801333ac0048aa4874b0e944b044a3a02640641d0902087f7015402d8edc86d3128c1fd8368a8eb0474a1f5465964e0a5c655545d86020bd2a29c29716495136326944c9fef0c646164ff59fee119c22f8ff49fef3fdc2309000a8a3188c4f4c42913d127ce2698a8e93d3109c01549e793ce27cc4f486c323b15136650945d195149968d380a324c951162959437a652496aa14c6c91c2215a2a13c6df07fa475aa12c03b03c937961488de4a73f13049cf5309a95a3502632c6730cee31924e9cd891ac613746ce421187220842109c30506124f044ee8a1f13a64c244d941b1836209c41094e0d8a1e37d6048808d09e905d60ba8e0d02ee37d29bbc5e70a72087c2ea4e298a1a102a4eac301044243a23afc62b098e038441543939c5227c42618d0c81b310a406c406f87261d7c03749bb811e028c91f49b9937226ec4ea50a98a4a07548544b97972e13845c14d8ba6ee362aa07c2ff05e940e6815903926214dbe9b78a4527ef074c0ea8abaa7d7503c19141418282059a7e1c2a51f8505069638140a7cf4b041614f398d161a0c29045138442539224fc0d70a26127c229445b88b6117c79c53cd8bc2177c57b53c1861228720e4c21f039142a62d6854c9e0f42a4199494f9e0e253a363cda925121b1a172c7450f0a0b9430587b0a143229c8508da88e870c3c3a18da8900f201c816530f8c764b4a7d8c6251f61437e1ad845090df17fc4374c35975230d2856c5b50bbe4c3a383c00f0e0d42ae31b85b10ca13c062da884926a91b868c1884729c903fe31d830f056e49ec161872d0e6e1cbc39c90ef0f9e1d546349501215a0ccc198826b2156030c05780ff21be1b82713c72d0a3640dca3243f38f161e243a687ed1e010c96347868707e60c921a8c363070e0d447135385804e005407a53818396398a9a9cc3b0bbe3162994c5f523814c7e08e944521f53556263811d0836277ea739500937326e44ddcd551376277a7b1d07f1c2126ee18c89ba86270c4c4a74f23862219cc3ea87e121de17fca3f4f01a90651fa714c4c1099228426d4c30f2a0135de9948ba49aab0c4418789cc9a131f040a285068a0b14144c44cd39886274c0708b40845f03841174bd38c762faa572c14526192b8678382c495b30c449194709942a2e6c6a093531b3508be0cd822e832f2b64570417daa020b8c0be8709032d244e0688e6a838b035409f40518c3e417c9ec8051038a176a42fc41d09c211a2179c3190d3105fe18c87b480a3417c83883ff233a025c9ec848b091211b430f8621071201449b6817f0ba6179c49885dd0d16115c1b6931f10be35dc6c886751ad6107416782f290bf244c42f8d0915ca334c5aa936517a534266b18d55161a075c5c34913a63e19d431c841d1b52244c78087c30ef211a42708d091c513c0632785b51b11244e20e86390cea244a6d4c41d0c7219d466f8913896e0bce26c8912859f30043238c1e82ff41c482f83ff091205fc8ce8d7482ff41c404b805126da4e0482f907107fe024405193d920a2467430f861b0c4218c421685d30bce176c3458da904d2115c79182ed05e649a47ff8f631e0205fc1675381a0be41c41ff919d09121a929b6c0e901e200aa96cc5df25b14d5625f9380a69f18fc9b64bb189722ec270ac5b71c29145e2658516a51f0c1c9474e9b8ce63a6a8edc4c723b548a6268934ea3c318449e051338d424b0a1f0c6a124510e4e1f08392a257017489942238a6a088a1f8c3f12255005e0118016a33b13348f041898bca46720a0c18902814d4605b8f28a68b13449df533d8ce64d428ecc62923b11836314860c8e4f081c393532b8606525a860c62b21814b06314933ca573131c9a251f38c9247ca045c4c701153b96269949099af03bc66b4e9b8c565132391c5e10e451ff62f087fc99bb) (ReplayFast.packedGroup 6 0x279e33d86c313ee279aa8fd1d9170d54765f284c9138d546e4c585b114312f065e08a50aa33304c2db8a50a8932a5c23b8a8ca81b35042398d62a8172e4c23e8b7aa73f18e431d8bfc978316c460b4a65988629941888bc0818f045c0638114a5af0ac45db4fcd8316430a6b8cd531ae100167e78fcd1fa63d5c0028eeca57b43e49ad8bb2957f1b8c2d88a468dc72afc37143e78c2a0f9a67cd40d19f11b4e36984db25ad33e695e89fa97e32be42608b1896eb502ca248b7497c72fac2628bf894ef32041878c3c93eb27d45f184c517e127d626084bf17bd27164e284c309922f8a4ecc9d9140213144fa49d9898e132467c49d793b2131c26289d692ff4e7c53b84c312fd503626384c513dd3b56a068ed4938b26f426089c4a2df45bc5ef84c9137d45be26384c5137926064c084c722dd4f9e15880e106ee4f9a9d8d3b104bd545e26380e11e4d22be32688aeaa2b11dc66a5513897a35eaa88d51113e212ec5065511899212f46825299a532318aa87c4d5060e03bca4e816aa22344447444be1899212f45f04a0b941612ec4f755038c6a1a5aa80d33314a13ce63468f39212646fa681d4c11a0553a62628be6a9bf1cb439c908297df2fbc25d8bdea983180c21c4d2588f211fc692513da0561f3c3ad903907de4c6ca2f817b22794f56317855927a952de18488a0a96b334c16354b1950e16c46a3403b807600fc0b854758a524b441ad93da96a32d045d38b51169d1af626086bd269d2d6e0738b5aa83f31fc2f18adea113134c3509088a80717a483a5401a806500469d5403897e500a9f7d0291a714f8e2628d04a50f23f45b6498194ea13244c0516f898a25fa7bdc5b116413d962d88da09e074a1c51a4337866e45ba6aec243230534e69b694a8951703844c94a839e063d940a38f7a8b1f07fc2c74a8195162a0423b8a82951711f42398d5d0b622a2a541cd390b622a0a540cd270b622a024f0c19b0a0d264e4c985e313c14f562218622a76331d41314401880248ca9b2c37b23c54c7e30f941f0ac91ca620c84dd0e5248bc06d80f7021d4c0e2ef94d6a58f132c34852bd899233ca6c5c30727c535c66c58d70a4f70c1c96349f7897627da8fbc03d02e146563188622a22b18c421086228a6b52dc3f345338a6a14ca86fc4f5031a12c2737c42321bd14ce30e853326da114a6bbc25f284a098a37fc6ff08a5334631a84b709b64212662c193014909062f18240998312f498f4cb7897a51d25eed0f9248644525ebc4e9078212aa5adc12f01b12d5e075802a96a30c446174b2b8ce642ea570c41901c22b8421d4ae7860252d2457c009115d292e26d87fb15cd22be5ed8bdd0f8a1cbc6718b5d05620b040ea8a6e8fc70ac49ea47df81b61bda172c319294a136c08e82e50fcd1f26a4787e08d4f0f0c2e944018802136c2708cd082fb05f467542e3863240dc87787b509ae0b8ca80454189b622ba171c1190a3109c626d848482fb0024138817d18662f6c676831917ba4bac3e284d70e8a540408c85190a8109c6004817d0c4a09c461982e3149633b418c8bdd25d61f1c26b8b5d0fbe046428c8cdb196e3fd465c42e3860e13546738bd716b60c643ef92db260509c60be84d502862ea46718bdd0f8a1f0c3a2873918662f6c31d82b72a020b8c16a82d3023209c43e4887725d60fbc6378e6f0d6e02bc35347c98c762d849698df701b62a3c576454193ca047466d453d8d4201b20becceb199214f46198ced19c62f6c15b83190f9235dc92a89e50b6e150407088a708e649ec396873921de05f23e4cc330a7a33b45ed82b70c6a27945ae80e125a5150e350834e8a7b33246198ced19c62cac29e85431aee4954a8185418b6e0c6415b86350ca634d43e287c30e8a1ce42a0817d82fa31a22a1c4cf19da3314a8183190c6a4a6c87187e30f8a1f0c26b87450e721f040a48119095a105c8fb852516a238549b287c918d114f66198ced16560adc6718635198a516c2a18cdb083612e4a81853c8a8730cc6768b2b056e18d42a18b57196e44da5abc4b908664b4c5ab4b2b99c630cc525cced16563854525454397b618ec2a1864e98e722348ca83e098434a143e24bdd8ca2440431d8bdc8a871f1c3e28cc528b632dc3c0854319823fd4657453f8a7e338a5dec5f30bea02925d4cba9177a2ea46398c20986b17cc95e83f923812ea661a830f17522f728dcc6271e893f9e31894c082ab055424d4fdb93ca132465c4ef1a052114a4f1c9e30992130c65a49e393c613044f04eef811e46ca65bd4df196632da1e8c12927dd0f368dc834887930f341e883c9078e3bba1e8cfdb07a23bc21e6cef31fce0f347ee4f05a7623c128abd15704bd3b960c5816a8823135477292e101de122477085210a3600f406b8410a50743948fc407d816a01f247bc8f72505514647b945093d323dc4f4536d91ee4db29f5c8f727d50d0647b8340a32b23dc8ca43d791ee0f5a9f9c8f729d143f647b90fca16323dc85851e391ee478a279c8f709e506a647b81a89a7b23dc69e53ef91ee52c2995c8f726554ad647b92b49dd723dc775519791ee465a5cac8f717294b6647b93eea49b23dc9f94cd991ee33621f6c8f707d9454647b924ca0bb23dc82e503391ee4542052c8f7014900ae47b802aa05323dc8144ed591ee40ca6e5d11f23ad32ce2ef8cb88a87))) (q (q (ReplayFast.packedGroup 6 0x74c88d55618bbe33d2832c37720c9557e2ef8be6aabb066c3a1555b8bbe29eaaacc4d12909555e2f281fb1c063b72aaaca310bc629ea773c79b050a3b9a52dc64f239e1f1433b86030ede10e452d554b820a0442aa1d029295153d62d38188a74750445924cf7aa9639ea064c221019104ce420856881b304cc06c42178c2e18649d18216999733dc66551398c4e44e275aceb51a3950d610f8d169ccb399429045378baa175c29b83c4a823178c68e51159efa00e461f50cd9b12177c6864841a19a2102193c8192229085e193821709591a9e7258061223e1a9c0155409a602550a9d1c28f050e17524eccf5113b14e0e2fd911a8aff14942bf53298806496a62bcbf3098a2f92022d4f509be01125e2c5df0cfd221662b88851789445668c85e3163d2b6e2ef85e115b51a26313868893b3447c88a40c985f6276406453238fde497a983c311062e2eda5b3c377260e2d9a93ec4c5270545be6b980a486530bd419489d985ea062c17d46b9937229941f486b91799275e4ec916f13ad0e661c383990ba5301e1878c06a31b53ac79a50bb8bc22c5a0c1c53903050aa6a3e82a8864b0c941ce50119d223a5c1d18e928c0317e4300500d8a624ca492b85d89e6b3cd418c831718453cd65d58311177d040e08191bd24f908464dc8ba907d2084437145c7a37a46340c884ac8307447c2e380611c95030e082810e800b060c79a8f5701860012805c131099e109c1e184b09f4f028c9914d43a86a364a2b7c5710ade3e9a64fcd431b35315e62b8c9f061e303a804c5fb2175173e04780910bed171e88f85cf0b8e0254a084ea18c821a5c9d187e8915319cca0446d38da63a82251ceb911523ab21d2c3a52012555480883a720190e961d284a299e733cc2ef85e115dd0e961d2900f0752402aaaac3ad0746405a7a9c0a12525350e2ef8d1c9a2f3d4c12f4cf799ee345c6a14cf395fe178c6794d1786e20dd468b4cf786e60dd467b534189964d0299ac67718c545be18b916ea237189c99a4d7da23635f2a08c5371c9641a42fb500789da401a93ed4110959401e3528fec9d6b0ddc6a54ea9a79a2c6c2f18d148da71b4c6c084d91ad13a863698d8e91c7018c02e83c911c536c613f92b69b4b01a493e4a6d89263ad21d9c4a522d60ec67508a6d07620ecc74f4d599ab236946d843a187423a42645d00719153a9695d925a87c70fac1f18ea8919323246f64ea194da3a941d68eba94e72a5c2048a7a94e31144345856894db3a8475b83af1d8125f65368a7112fa53ac539555389924e1a1d0ce9307423a527b5d05f24ba24c2701c28522b65392700ce011ed6380aa11c69f28455546268907483e307c474553d9a0be4f642ed510fa21e1752144d05f0b1624c2059cea301663ab2114c2890451553e7259055221e14dc8344e4b8baa175c031911e83ef07dc86b834a8f3739843cd8e4a9047208c72f40c7818e0d22863d103218e0d1a894d1291511396672f8e590742396aaa6cdd51bb20e846eb554b9cea0e8473b4ed587ea146a6e6c61d0c323b52429c853000637328dac0b9236955267448e8f075e3a0aaa3cd6b1b0613846d15111a2223a3a974ce8525d23a229fdc40b06ad1fae3f586968d4b4fec35247a98f521db2a33c5bd1ea951862048d1c8d4b357c6c984e10d494fee9fd943d0d494ba61d08e82a1db028c876513f832644fc3754e379c724ba471b53e3899e228297bd3e328c130e661c84c913a13b860778ee0a05b285408e8d7a93db12f425d89ec990731e41bb8c8295cb523457290fa97c3177c89b44158902141c20a902c938711fc97b49bd97c226f425d89c2939b2fe426389cc97df519c5f74ee38ca21f143e3879f1dc54a36030805d2519551626b851ea657181c21f4fa388fe438a772c19b1f452dce26091088d8719f43614b55a6563b94015490b9ea2242a5a9cb5308fe11e45b94b5396aa11cc5a94cb19962120423c8cfa996332c423b8cb4aa8734a423c8cc8960b2c149e78a88aa831a8c7034315936612f45c640fb862a03ec16a553f899247f2869c4a7031a434aa9ed53d254f1a1c18184109dc3134c184817100ea4b8424492a71dc154f626980ef091254ee0b590db022154e61078148aa6f07549ad5535852e2c32a99d3cf160554c607980eb23c53b960968ee527d528965128a3903a62ab2a97c119151d1c062f184c506e2340a0edc70103b5543626091fca95f0e6c1b28450a5f7122497d48e58c9a05f2125c47d049518de31b88e4859f18e4167485f8c7e217a7b4c5b51ed12b562fc8ad4a5bf1a8496f53f1831652ba9d9c4d32a1949ce18093b287f7015c1fd47dd8c7e1f7220fc0c5083d2ebe5d785d49dc7189c77150fd8ce649ca6f3c69d1bcd42c602e90fc89cf060427347838b7a1e0a56ac67915a9250e4a190b09efb179c7be46b18c561ac2026d3f10099207e33b881ea1471794851409b8bce026a0d4c865035134f69f88d3caa5b01041c2552b8c46433422494aaaa5329842db8c58aa4f1a0c343825ea7c712e49f14f659eca2a9aa92c0ef2a0d548e0989220a287064c8a1551394f616c468d4f7b9ef628c2727ce4f1519031e08a80c71cd5282ea898a0aaa43359c2d88a8c99df1a8429049e7913a281a361c6c313ce132425e8cee93ef304c2d48c16934f27dc4d484c5134d27de26384c916c5) (ReplayFast.packedGroup 6 0x29ec205862f131629bc53985071e2e05347948eff08963bca122d57b0c761944520807d026617a4002830504be083c3e2872f114e091453d4269828a0ba2122c7cd0f2e1f143a2898b14de141c156814514d62982099c07f152d01f603f807d2af604cc2408bdb0902278ca2d86250c7647f432889930f8a2ba47a38cb0826701fc122807d2af604fc606846d0c7619443e2872f279e0f4c420407d871a2b2cabd807f04d225f431d864f0f8a1cbc1c682450b8e04cc03e840b0d720e4c57b899b2672229c2048415029a36d2134d57b0c76193c3e2872f0b8e229c06d85dd0f9a1e5c3e2872f048a171c099807f000a18bc3268591226214ac78b87d128fa483c1bd85c32576460c2e98589298209a42228919200d0e36abd85c7048a1b0c03f956707191b0e31d9349279d171e03f824e8897112c48c438d8caa42d42e34133848a01fcabd838d02661b0c370884120922f52450cf0d279d2106420848128b6278c8fe8ac09083265c5638af3099218ec96e91fd01b619d49078b0e8dc3102c32a87c50e5e171c1c98b1715d22bdc79584091b8504ce03f8133048a1f44701838d0f351b0e09f824e871b01fc20582452af611b432a87c50f9a1cbc3cb838d0b22171c35c839315d22bdc204846d1b5e3caa35cc07f162d171e0e893cf138a43022c8c46d00fe0f4cab393cf15d2104e57b9163161a137459343d3aace4f3c58b438d88da093e312957b0caa1f1412789ad0ece25f478b836d172626cc55b8b6d08120d82127c679172626cc55b8f4716d90916abd807f2aaa25fc89b8aa680ff134400286a100fe0c14450407f800a01fc108d1b52a0901fe26880052af618bc2f2807f207e1224a8380db255a0844109d2d325ba0acc5db421194822adca3c8ee6839319443e2872f137a44220e2d56f1dea36fa0c0c4031261052e0a4929914d504fe515848127f104ce65885e32319040e1108bae800b001478b814b1516193416e957706463a02080c21f26ee460c2f983c4800b19340a58f1715160c8c1b6957b255a001416e864f0f8a1dbc74089d714ca22741f4402d87d22ea41c886e2800b193416e80051e2e052c545802d02023a2c2668421089a040c087410195163a2c226810f237a1ecc28c402d82963c5c1bc852b1f022194016802527dd00b6326814b0fa2170c14492ad1c060b7400284cd08423c5c1bc852b1f022a2c19185e510ca00ac10f93770392345c2c482af0d0e1224907851b01b6171c26b89051e6e0e3459c40059e2e052c54594870c9a0c8c115836d0fa214acabd862f255a001494a907f057e04fc09988410b22162416e89310d721b0c1ae84f10f1a48647758fd31dda3e847e78f571fae473c016818100920f4c13c8412800b3c5c1bc86e11e2e0de4295814b1f0219345458323043e00145c184ed05ba3f447f683e9110a136426e8c95180e3142002d2ad1e2e052c545957b0c9a3c0c107864f0f8a1d14225844d06f214ac7c08865043e00ac81483230bca1f4431786a308162284127824504220b74701800512620f14050813d020232744bc898e800b13b419185d10b060714068810113720012108c3230c9a0e6475280a1027a084476482129e07052c10f852b1f023c5c1bc8b8390ca4fba54cc68f04cd2a2e7be803d187d28ae5c1847916b125f6a2d89e31e55052e3e88e03054a193416e8f1706da55ec0a5897d193a555454585f91e0525f678b87d10296380c152864d05ba0db4abd8c9d0caa1f143b795552251052e3e88e03054a193416e8c9d1e2e0dec1bc9191054a193416e852b10ca55ecaaa897d02962a6423c8a2b253a4fba515c3232aee51b4515414b8c9a55ecaaa897d05ba052c205897f14e636f479554c19e2e0de43e8852b10ca18bc96c929d2052160a0a5d57b0c9a19543e287450e5e0b7478b852b10ca0de41bd848927de052c94ec2bb2b012a4e53f8ff5152541260e88f0e951719344c086510f8a1cbc3b78a8b226e25f423f8a889e07260489b8f02951719f494e94c108fe2a2c8244a998c9a25fc4be913709022a62894c9811a0644a2a60ca3b0bc6288294eca290bc629d213bc441013a334c5068277171908de31282372ade33d47fa8d30846f027411b49bd937a229c18a518d962e12045744ef58bc634344f8880b16d936fe55b929d133508de6828cdb0e022c42118d4c10f01052e1918f17232255ec6df8f931dea3f4455e89b9231a08c411b806916e23cac5f58c3d114e052c8e54a6ba3960ba415b8b348393380c0e4497b8b16414c49846a780e601d45de86a692f3291c764897912ee409c4bd4a638f9e1d6c3e2874514aa298c7078a6aab031f4470192469083192c420557f8d424b1aabec47f01394f362ef85e1158530e688087c30c6a19cc5058ea92211282e5058c3919f20b8ca8e4a2fa79a28ba9c3c6350ce6440488487c5145e4e1c2ef8a26aaf7169c3e8518d957a26e479a85e323193c0e52a8f0323f955e626584ac945f28bc2f18a78aaef0fa423c8ba8aadb55b456b5453a8a62a92099c5e50a5604caa28d1e328a10d4e030805d011202541a947058e0a06c236cc6d90a4155d672d82011ced514ea298ca8aae7374409d5571a0a63edc6f788aeaadf33d42f18b02aadb178c61d555baab62a72ab5d55f182555a610783bb2305559e56585e317cd559610082d2aac7)) (q (ReplayFast.packedGroup 6 0x18ec328824f8f8a1d1412741c5860e133c78b88650262402c0b792d911ee34ba07cc0f90bd218bc002830909a6011431d957b0c9a007483a8651064617a413b410195223fd453d40f9800a18bc2f2908905d20404022957b038a2904158863b0ca21f0c39c90370f8a1d143e386252aaa2a4c52b80f90fba29720e2d57b000a18bc2f2908905d2134c02281c5067b18ec32887c70c4a555454992f7226d0ba6abd80450c76001431785e50ca21f143a288651e2e049c1274101820217a43178005061255ec31d864f008a007484483230c9a09de16e8a6314ae3a02127caa701f2298211bc2b705d10406002953d0201071678b837b06f2219418181c516aa11345ca41c58a564a7209fc14b171a3fd45b6410182023c5c1b6957b0c76193c3e2876f0f8e08da080c0052a7a1794002862f2af618ec32787c50e5e219478b812702020db43a280452aaa296c52c80f9160a131453f40f990ee03e40a441018c5e00142f288651e2e049cabd863b0c9e1f143a284d3020210845a09169174d040678b836d2af618ec32787c50ede0402093d08909a60c0c098900b02de493447b8d7327d504060a58b6d16f613146814045800a0114a9e813f0c7655ec0e286510f8a1cbc3a28785279e04048c6824e82031f443268f170b8614ac4bd840b06f60de443285e509aa18bc184801d1f5a04045d786a320522e54015820f04364a3c22692c9024e029454786230b06101408c80e50776350c8e58273189d093e58b8af716224f946688b26838b00140228421067a193400280452a7a1f4443285e5027e18ecabd864f0d861f343cb81c51f5a170c351928f01de0c2426a927b151e322409786a7177a4dda0e2cae908262c5a022c045000a19340e2902f2af6093c00280450bd214ac78b8baf003a18ec32787c50ede1d14107836d04ee05246c2809d1a9909de627809d188507162f4862f09a60712127c045049e40bc00280450fa2380cabd863b06124f8c328824f0f8a1cbc26785e9027e18bc32686a304ee4eac5474277899e123c86d879b06860ce479b424f800a133c2f4862f0c9a071683a8276808b19343e88e03008a0b741274045871a193400282691e2e0db409f863b2af601141c988a1160d0116183863b099e19443e2872f0e8a1dbc9e78395038a2bec022439586da2bbc5798ad115f240c406d93ff0f81011631d86510f8a1cbc9e787cd0f2e1d140e284c1164e2b5c02287b710ee05240e68aeb04e907161e98afd098a07121c6c64d000a09a478b836d027e55ec817838d072718ec32786c30f8a1dbc581809d16210e3618184cf201604c4a55816a84d31794317908904d1071689b8b18836b54f4002413f8c760014abd864d0bca06d41c6953d0ca25504002953d029604fc0e2438d8c9a06d431d957b071a2dec32887c50ede2d7c1c68b750c9a0b7478b836d000a10e444e86030726007419183e91d010e4e1c68b752af6052c795438d8c9a001413bc2dd0a561f447018f170bca18bc1348309003a170c83f9295057e327404d947d21320aac8df952b256216248e0426985ba1f44701824f854a32720dac5e5000a18bc844813f2af618ec00285e50c5e422432881b5038b2e4c3e687970f961d843e287670fa219342e1856d1e2e0db4abd8b6d174e2d74260840922c60ed466883d509ba0e520dad57b0c76179432887c3206e18bc8448b93029600745d38b41029b0bcc5c3414b956e178c5b6413383d2352203fc0e11e8641cc327407d81c2511ca674005800a01f403f8bdb1392270c5fa407f966a001631d8f1700fa0db4abd86510f8a1f3439787450ede1e5c00289f900fe2a2c099902f0426334c0a5889d299e281a0a5ccf5199227fc6a68d091a7504ce03e800513f255ec31d86510f961d843e2876f0ece19343e885c30ada3c5c1b68b5f17262d7452089b316da2dec20a84092582110404e814d076a0e540da407f80fa00144fc957b0c7619443e2876f0e5e3c5c1b6807f205e04cc0e28d032a6501fe3268b5f049d0016abd863b0ca21f143a28f1700fa179429580050c5e01fc1348305151655fc5d7820f0426052c669426980fe55ec31d86510f8a1cbc03e8133279e2c0ca67899a82672a1ca67898a80ff18ec2f2807d000a18bc03f83052afe2d4c78b8a8b00fa269cabd863b0ca21f143b7836d04ee2dea03fc07d2af619443e28b530ede2d745b68ab70e022dea03ec07f02662f54abd863b0ca21f14099807d0bd20014182864d1e660dec68b807f071a09162409514826704cc5f381332af619543e2807d0bd200143268f3300fe0914134862507264a145458c3a84d355ec32a87c50cfa1f0c81b87450bd20c143268f3306f6345c030820f06f2347c0a48c3b25b2087467f8699076e0c344a18d04848b04cc03f8d0c826755ec32a87c50e8a01f42f48005060a1934799837b1a2e0914099807f0772303410789c917b6088420a8bb7056609a4403438d8e8a0e321dcd57b0caa1f143a2807d0bd20014182864d1e660dec68b820f06da01fc1c683b9044230cc0a48cec877319543e5876108120ee21c6c20f044231540a48d92848b2cd403e957b0c7619443e28745000a0c142f4852b1e2e3e045458d171682083c0a48ba6826704cc537848114a201f452081330bd201fc0028245054655ec31d86510f9a1e5c3e2872f114e) (q (ReplayFast.packedGroup 6 0x3632308d28516790f462ef8b6c850f37dc518414d83a6112a093c4c918410116022800512c101160938045029a084c5e48aa68427177c68f4127808a00146ce4045808a0534002821312760a1c09388cb14f50a1e0a6804504260a1c62a8e15152d084e0028d1504260a1c88087cd0f2e00144824213850e00146c44045842601142f382ad187e4a3c02e807507a2465ca13861f223e04b48ff4591911a134c5eb916e850f0114109947b0c22179c94784d30d420a1c37085d90baa17ac1fe91a309ae48fa109c14d000a084c2c8890f0d7224ee2ef88cb2ab5243e88087cd0f2e4e7489b8d15219a24164e985c719c522861108f7d15164454008801524121b0c30f957323fd164610991010f8a1cbc0a68045000a164430a86b88d871b7ca1383c48d7344dc35c897e8c2b556ca9b955e8b2318d43398005273a16448848005219a2a2c88a92091aa64bac36191a28b234e7431a86732212433450a880b1a81160e264898a842718d40a680050c2a160ca8380db0425160e45085910b06232e70a8c3a914344043e2872f19f244dc9a99309142918563508045060a185431891332a0a554426b92eb061a0d2c150824920660be230ac8a1029a01140028583000a19341568f7d15160a84009801521aa171430a4583aab6160a450c8a100890e361c692dc9143001432682ad1efa2a2c1508013002a43542e28a9d0c2b0ab42f38305000a36cc6f9957f067655c493945918bbe160e5e48981226d141e31d8bf8829b05345d34339aabe05249a9414d800a193491e8b6d008a179c30a85070b06164431884d51c0e232c4508339029a0f4611092730fee2b9c1fe83d091430ab40a6d1010f8640dc5c98b41029a2cd230ac0450a0e160ca3d86110c2a179c947888d050e0a8434086e10baa17ac3a08807966a0c645a046e18542134c1828247293605b487b8527021a33bc81983e08d03179c11091d71ba22ef48874287a8f6179c2698305292e14f4156825f050e43dc19591d50d01160e2c18b6d135a2f82361c30d0bd62b9a353cb6d0b232e4c1258b7a8b07160c2a4c6310a91160e4d38be116d915262f395508a0f00145cd444b95aa4e0c884432796d60ddc5bc4045800a258402241c9a89e3672022c1c9000a18942838327145e1b8433991010f8a01143398a2d144e54345114327800a0724283844b064e4fdc2a48df7174d152656a8bf10a962aea225c0050392141c2a4875d16da18d428391010f8a1cbc225879f0eba19cca2c8b7316b1152600281c90a0e44043e2872f089619cc2a49283155d152600281c90a0e44043e2872f089618d43398b73172e1e4455a45078a0e1b0c3704507921e44043e2872f0a0e1a9c57a4507a2021f1439786350ce6141c2f18b73172e2e449ad8c088a0f2c4c26088068393164400285070dc2549451786352202160c0e487c50f860db43cf93872a0e282c06d85510a920c6c30484c925a628ea283c8a1151228d45508a7f14aa29141bb85071d8a24ea450ca2f0ce644043e288a1120a1d745204905944e288451484c5271d228653c8a85098a4e1a2c8c59112f24fdc48280052a4a25f44a18ad511424794aa989b691431f14450497daa4a4fdc56a8327133a2b34a9f8af892f31644002890f973e30548248b1e920b16440028d9d164e2414479890f06ee250e6fb8b70921f37dc5bf49058f461f2c450c6511bee3c72420c37706e633322c8c8412a4a164488087c50e5e1e7c00288a1089623cc1b681c989a218d43398489243e116406d81c89143160c61c4591aa4a44043e2872f000a228422585908b07122489992d50b05228657a8ea92a4a53ac4cc4841800a44043e2879f108222843ae88f311ef2dec1bb8b6c914344043e2872f0d4e178c89b86a7098a315c9e78b76908344043e2872f1082112c45048e386ee1542450cbc9226e2ac42628aae90832bfc57a84c5100f3aa489b4761a1ca269a022c75d008a28fa370ca35154237dc52246c3952a29e426093868d7344dc5e489ac8d4f2da49e78be48b8f12048b14591979244dc4c884c9155d160e26886a105fe01ac1a54507946a2a849ae8a44889717849e685df2a6e2aba20ad3bd1029104e882836a880b017c03184ae871f0c1c1c743d588fe3d2a1e9d1490d510ee697488e28463131423f837104610ede07691f6876b13a41e0919c872b3b542904393a6da48221c6c0db249d08c631282310f8a193c2fc91c884631dbc118436986d2174a1a1d5751c8d0cf630e95310ded0ba626a80f302e109de26a8d8a84d33404a14424f8c4a243a0e2c3c120e106d62f18b26808b535c51d4005aaf601140028be7181a30745ed8bd5098210249c684dd17fd049e2609136800b06d4022800513ea3c5c1b68bf5183a52e45ff40058c5e55ec00280450bca42240e28045024e2fbc002957b0c9a00741349555226e2952093c62f2af6001402285e52112219478b8127038b2f2c5fa8b3517ce4ab45db8213098a194433b80db22121f14ab3874513e60464a468c1c81f319343514045800a03e4abd863b0ca20074022824e82032a5c2608a7a81f304042f280f9008a0014abd864d0d46071417486c504ed0ba6abd833c838b55ec32680f90202001435185e5008a18bc672827682030714abd863b0ca21f1c02286252aaa04020e2d57b000a03e402281c504ef) (ReplayFast.packedGroup 6 0x1a0c346834e92ef1354079816f0ded25d66c884c11a3924d631384c520c9226633994928a6b14d49a74887881247d2420c841287116fe34285be90173644a308cea8fc7499c68b44fb89f63e6a2c8c67303ae189c2c847d78a762892355c21f0c250ba603a82e880bb017c030805d0ec60992353c72f0e8a1c9a018c031015302a48c540fd859a03f230ad3290ba5184e2678b8f080906f6a3481bc8bf714ec45745918f724a8c88d4327825a22620edc6ab069106f602281cb037a0c9c2c881db208e18d45e945918bbe4ab482343278bf6182487541bd837a11b402281cb01fe0f4478e86510f8a1e7c2a8836d064e13549e44327808a072c1e88f1d0ca21f143cf8551208e148c87a81bd08da14ec38480ff064e1a9c2f38761060e134c96f947b0076184c0f281b904464e442ec85911f6d06f602281cb0caa1f1439781bd0c2a1e423b0c0292555185629d861484a74e448cb41bd808a072c32681bd0caa1f143cf853b0e1203fc1e889350aa2179c291836d04a603bc13b9209049a102c45785c51bde414c2ec433989ba2e1a129c6a7037b06f429d804501fe072c38486550f8a168c06d949b04a603fc022853b0e1219543e28745037a0c1c0e583390f2106f6022853b01fe0c1c269803b03ca06e40de8029111a072c38483d11e3a194487a87c50f3e179ca3d854926ee15442ec93910c260c9c1fe8bbd1ae60f12393d0fb25b6532a19cc53b0bba557c1e88f0f03960ab419c825e8e2f37dc569470983c6011236dc5e12ac51ac608e8bb48c233fe42bd8faa8b6f149435845a984420ca2225c9791aea130c50640ff8a7603fa19cc20f06710b8e11094dd0bea0ca2101c3752af907ce148824083b73c3caaf41278c761f8c06f40ff824e16dc07f8a7a824f049c06f81cb1e1e037c0e5955f0f21049e5b680ff81fe076c09384c90bbe037c0e586252a320724339921283b748ec093419d85664b5a093c0ff0992177c06f81cb089503fe07f81270b6e263a093c9b301be072c78c40ff83e603fa08dc3bb250103fe06f81cb0bbe44043e2879f0aa20dcc3c889a481bf00140938d15024e001407f819d023606c4002812701be3b6c6c4411b83b60674002812702364e7c07f939d01be080c33985a905c611dc6c442e38e161f343cb8ce713c23622101c6250f72476476d8d79211634dc9d08c0882370114002812701fe4e7406f89db191a2d2c64b8edb08ee474440586750cee34443e28c85192230a406d87671142482456e836d18da0d8207fc0050236072407f41b18cea35ea0ccc2bb12f903fe2d48005024e037c26481b123fa19d46bd80df0b5213240ed80ff01b6493c0cc41db800a049c5cd411b8b52132400281270236037c3128673203a1f545cd8d6303620ac418b8604836300140938c1283571c5c16a419d824e00146b14199824e00140d540df8236178c00281db040606640028127273e0b8c0ce86110ca606c436d870901be4744866470997fa474460446db970a47445c846118f8a1f3c39787450eb6304c4cc88a718b20c3c97c8da88c0b40dc39c87dc81bf037c6ad41b198a611dc624419da73e26bc50792c5138e280c4e891d1263a24cc999830f0f861f3c0ce87390eb652ec198872703610b8e0028127273e19443e187cf0e721d6c1718c13219a3b949a942e3a73e26bc50792c5138e2744787931d12660c3ca5d819d035a1adc100906a8407076c002811b033200140938d9d000a049c33e8acf182626649a98d63040640b4a1f8d7a8407493c17180db0e5a4cba0edc005024e19f40d5c64d281a1c2208dc045000a049c65040ff824e0014987951d0c09037e07f80df03360ac431d830f2aba49d4783873102364f440d5820303b61b6a2d4c127000a28522c1c377087d0c56244921e833322847544195a39a42cc156414d861a0a4435b4127832a0534872812716d9053618a8127032a16dc02285830c7619443e287cf0e5e1d6ca9b85a9029a30fc15680b5052245140cc8330829b16dc5578993029916a60028625133218422c1cb2d2abe2f221c6c49120a50c560938195008a2efc31d85b7168a3c34a9b4127824e13242ef8195071a2f242db8761062a267c4db9101062e1f0c3e782e30eb626845be88a11321049e2ef81950b6e17e41bb844b226e2f242ef85b7024e4fdc4508b7e871b0654022838d21ca13244d1438d8bbe06545e4838d0c7606542ef85b7008a112c2fc910903a60ddc33b8aad168e228459d438d8bbe06540228bc91651093e1078dc8832b29ec02280050bbe093c2d48583289a262c5288aa7108620fc0ca424f849e1f5c4c0897f099212ec4bb89850c760e323ebc5df226e17e41b98a5528b647f2127c24f099225d2127c5df0bf20dcc89b8b6083330c3457341958c4a19cc99e8317209e06540cc824f0fae09bc1f788868bf3189477185fb0bf23d124d8c4c90bbe4f9a093c62516863c744db81270ca118062408600933b19cc3dc46018bbe42b41b9860093330f445cd43d586ea0f524cbcb6b099226c24c9c5e10bbe2aba302cfb10bf2181496943398672084a4bec539248d243e2f2890e92f312dc4f6479d8c4e1e720fcc63f03f1107e023841e92c3134c0b54155897a05524a1c4c715c124ee31592e2880b1014a6d490f81465112482c47d1e01232e31f93b68dc302d485846b983d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30cc66d82e519d915e60f98ceb0286037c0e584e51fb632e40f98ceb17b64d6c84588af0b4e06241bd862511f6516c3dc85e315d24df44fc4543a61643ea29fcf0f17b513965ed8cc901c207cc67594091f5d07ce67684e519be07cc11d8ce328b6335434c87e7134232e2272c48d17b6335429f8ced0c82139434e81f30476338c3138cb91fb6177c3e4453f83e608ec671862719da132c65c8cdb0bbe2fb2293c2db091a31ca272ccd509ca30cc5ed82b70476338c65c85df0d3a07cc3138ced28b6104466491af098a10643ea860524d9139611d8ce31972177c0f9862719da335427284871e0a2fb466d44e599da335431f823b19c632e42ef81f319922b4c26b922a83e7149c4f28cb90476338c6768bdb062e31bc5ae84e515d2075c18c8c3305fe1a7c186862728b60b6c0f983468a4f33b45ed831918660c5c63782ff061a14fc913852719b651c409894d88a4f149c20e8cd48a4f33b45ed831718de149ca1d8cc88a4f08ec6718ced17b60c5c6378cb9061a516c2a18cdf05b6149a2a1d41724f914fe11d8ce309ca14fca2d84b5099e13542698cdb199246bc66f841b282e49b2272cced17b60c5c6378a6f0476338c5ae95370e6e189ca2d8e6d096a32cc33f423b96ba33542728ced17b608ec61983190af20c8c6dd8c6f056e1674246854319be33a426e85bd145650cc34193808b3b08ec619857918de0c8c6768bdb06320adc2728fd10c0a1cb43a988a7261a036c08980f721b64dd47a48f5719be135c0a2922b13c915e66768bdb047630cc18c82b709ca1a7c5ae8a2b19aa18ac674854314de2d1c39d872f114e036c08b454399da1904236848b091a332466f841909ba1a645a190fd0fd215e4911423b97b61394676823b0522150c63783170b3a1924337846d0916123466a8cc90e52337a2cecced0522150c637831716ba18ac3208ce90b3a2b9447a830128562ba2572cced0d3a2d5466f48f599aa135c676862d09ba138466f8cdb091a48ac26592c71fb617743e4459d99da0c5c158859c8a872d7415884e519da1a7c17f83470a8628ac66a830d19be33a426e859d91ea2d0a11dcbdb16ba2dcc17f859d15d22b945ac81cb26b61ccc29585e50baa05a4107823b0bc632e25accbdb16ba167457484e516e61a7c5158ce914de07440f48f870fe23dfa572c4e50d3e28ac2f585cf15ca1f44701919b193a29ba572ccd50d3e2f6c2728ced03964d6c3969037269e337c24680c68b3b13945ed8b730d3e28ac67482ff1516431c5378ae503d216747ce90550a56509a515c649145516765ed84e50b3a2d647d24a8b803a2a2c78b4b7396ba33b43208c6f062e23a419885eb0eaa1cbc289941496b307a46744b438c820b4c69587b495cb17ac28948f983a24e2a272c4e519a923d60f48a6e89cb2d0c6748ced17b619045ae82b111f223d416d8a6f18de07a412c83171e0e1cec35d873d195a1cbc3a287ef0eae2ba492f898927860cc42f585ef0bda139414d85130d5e2b946194b4397b6516c32485bd16b219a42368b431cc6159c2ee836d19aa122c2468cc9198633825a1cb430bd242f45afc5290b7a19249ed90c501460a3483892e6968719242de852912721e0c1ad8b4327b52d665ae8ced0d061a7c34e94f918de337c0e5943316ab137466a4b5383d208269e7829704112d1e18c914e968b4914821459d8bd214a432492e70b7a2bfc49c859d16874314051916c9677404c9734b19a8de4662514ca291941295658882971521013e21186190c3a16f49ed84250c4218c43348a550d06013ca7c4b138eb61cdc3a68ae4961f077c0ee802a960f02f46d542fda5b20bf2582ce771d5e081472d40d58c46418406a93f294730c6446547d78fae28e45a581d115b92bfe2de8b9c95fb328450a819b1b112bee57f937116ed2bd67438e8d0926385a524ca491ae23592570c3b12356356227bc91d09ed2b5e8ff861f0dbd2b56304824f23a52b4e314916695a3460c4879256905718ac0e8882a959b18a49b54ac78c5620aa560c0ef254e46fa55dc0ef277d2ad62d685250b012ab62c5925c95270bbc9254a859a322f9418b8c7a949335c46be4a3f947e2924100957508c237ea524ce4708c237e251fca3f08c237f222dc45b1e79291e5238a4894ff3a64103c2071ce529e61d88e671ab129ae5468a63aa6a323a103c2071c8529768d380b92365296e051912e94b30ea47494a57850a1fc412e436b86d60f1252ac45508b218643428668948b40a422a4a3faaea3e2251dc04b1d0928d68b68fe2945f0fdc2fb4a2d8d0a49aa366c4030d9928ae2de866a94532a7414b8b1a944f0a5c1204a258be65392510c45106f24db2297c5e90a5e07742b44a0b8c3a3e0481447e3a0c21f8a4fcc4d109124fbc814837908a127d62f285d293e7179484449ed86da072c78b49e38a56443a4f0c4750bc6102444c49db884218c49cc93d293af42f41cd49d1a3c242fc2b149c587f20d0219ed3650679163e0db858e937b18a43158b7a936f51f4aa749a59b5a045a4d1c2a5001217147c749a18c4e4c0a358c7ef0d310fce18884db0d6204741f94991856618fc2618673023a107416c911d0bd61e1c3c587ab0e9a148ca6a498f844235da2c8c5e10b21261626e863f246e1f824c0c297156d25fe4bf90d9146125fe0e981d7148125f62f08a3092f3) (ReplayFast.packedGroup 6 0x294407b898b07a6299c29f8a87299e03843968479206e2a944c488458d3a1234a47453f954e132c52883d314ce493c24480db114e11e43968aa5206e1a74a47898888f329441588faf114e1cb481b873908f2262207bca8d09a603dc6598aa503e621145438a5126c214fc3e24cb38d3a3252422c0f725f514fe3b7940514f503de55380f7148111e6320831705aa117c54640f787a6299c528831705620b74915848d09ae26247a487e701ee1cbc45380db02210f4e1e98a410a7e549454343d38d4221144c5847905b6486c2468a8d14a2186c30b8aa712fa2a1c64a868f099628b4a538a9107a60c3414084e11aaa0a9c3408a60992b123470c851a92fb38648994479954a037c0f98a8d08f229040e595008a7f2a3420c853f131603842638a51299e1cd43ba843b11fb11c40f9453f8a7e149c552453f951a14fc64a88fd14f514fe659897d0a7e32ce26984d10996262c5438a91083629ec33e8a5100fa32c61b881f292fb25f454e453f8a7e55524bec5dd037a25f49908aa4992f4dcc5284c958ce62a9a11ac291039608d41568a308acf16f42b34c6d85b631b2648c305018d32369cc838095ab0c4456a4c858c764e2c18b81cb190932260e58004990b55ec35b4c73857635da41ec11d107a481a2d4c3010b5131be5c1947498db1a7c1a44c5781460f12629c92d1e99314628b8a8a987351945534c339ce2199c73f4c218e5e54da037cda3062232a201bc02f1b8a37a46f88ddf1bda01bc6f5402f805e00dc6ea4c07a5d207ca5b9c305297d2d469bb8612963f16f45b94b1da8fa455256cc4212405003e010800f1d9e0782550c37119a91596a25856494b30dc48224a378c7a23a2349c6931f29288e26485e30f7123466ee83ab1bad22a608e88d091270c7c41a429f853e28dc51181d714991e5e9b78aa1163e07445cf477f86362e5c0cd87d68d67465ca07407f898e01fa1f2c5312a1509ee5de94dc816318fc26e841908de19cc3148ed923d622643ed88a90fc205e4058877f07ca09ec359846a8e17539c0b64193832645822e3ce9914b23a521e7c4a920690ce659a81e914810c561e78ba716820c5418c8b34862b2cd45d38339079e2d0418a8b7b260247a461787c50bd61d1458e43cf879e2e3419c852b0b8e1b7ca1391d70bd62e9c95d94f528e6468a29fc62f28050f3e18a83390c5e179429f85c7060a55fca058b93174e2dec5b684c5203a2e1c31a84c5297213741e790848b8f2e1c0a58ba70ce60c549438b7a8a7f2e9c339831516f62db4262853f0296547a29fcba7067200144498517168214fc5a7831516f6135c97e8ad88a7f2e1c5d38b4f11260ce4002851716820c440ee81df13d218d418a8b7b08e647143298b5117261f142f595790e8a5204a7245178a561b7c0ee81df211a0f0c0154339862a2dec5cd8b8708e61c2c3e2876f22322db218ac1f3027e2e4c5b693f5090219543e687970b8e0ce45d3413fa8f22e9c09f8b8d0a7e00149cc84d10c62301c28b903f0ac20c5228bc13f171a14fc0029399180e1a8459a842109a22d0418c84892916493c6779133093e145c4d98e65081e432477c4c07966a224c5a79039062e179429585eb2466175497984d7041e06e4015893326822d0229fc13f171a2e6ca4580fe827f2db433a84bb174e18d409f89991af104fe5d391e90f8e00142488625112614fc09f4bfd930229025f8c1bd17352f860f48e5497b739ac0894bd780ea098a52fc62b14bd2ace14b8a3d862e23a2143ca3d03a62aca0a7c14f0f7108560048215050e2c6c54e8b9b03a23c3c6094287801208544bf8287156e268e7878aca850f0854004828712fe078c5eb8b4f1302268a5ebc215001237da544c4d301bd0a1e1438a40842b0a94a2981e3042a0b747c343cd8d1a1a0c1e6897882672a240998bf897ab437c2764bd389a20df25dac40903e52ebe057914097530ac4a6f88a6973b01048b543a7874e07ca5c8c0d102092e0e76e914c835f04c411081ae96fb4a5429746ab83ba077ca2842618bce0c24133826100ea1aaa5bac1cb2af52dce324866891bb11c446e4b5da2e62e92468d4ad0e5a425487791c32ad2472a1acd47d276106be83188d080170ac433a862b033e19fc3ea909f209a0d6439b90950582125c0d7803500152d663148ee896ab40248dc4b47a0aa4ec258ed53929c92ba639b9536858b0b149a587350a9e2b963ba932a95a7178c31587b893e718bc4f9496592ca529254fc673272529be2788de1081631341be913b2562487251fc55f06f9279651f879a88b7116c79d48fb89ba4c949a748f587ea3312411ce391c660ea471a472990463982337c49109d9185688481b5836a347a170c6150955085610a82e08b3b03cc81442158b3a08549dd8ab886af0d5c0f9459d953e085458e457983264542272c6490cdd07ce0f98ceb0af2502427289e52a7a16722bcc5790b4e07cc67588af0fa2072c5ed933316b916762bc8cdf03e62d742d38ceb115e1f440e58bdb2a2a4cca2bccced03e633ac4578b5d03e633ac88087c50e5e15e40e5935b17b515e60f9800519d513962728b5c8a7f07740ef89f889cb07cc675814301be072c29f84e503e633ac0a180df03963f6c65c862511f6516c2d38bdb115e17949ad949f211615e466f87b92666178c2368ae926fa2c3c9b6908d241e)) (q (ReplayFast.packedGroup 6 0x102c97240c7a84633346c69423018e36840648d6709ba11d47f6918503e1032634f942302260e0c06380c91b4219b430b861917b233542c8830d063223b461845918d3248bc3f38cc70e5e4fa453840c98d3e19b430c8ccd018e168c1c1811328464164064822b03c6164460c8d990f2e0ac42f08db9213d1646339822b0b4e16446088a9b14be269468945a3896a1144a0040c9846a508c60b8ccd0706044c34f866d0c66185c30d942319b607542d193170fce1cb487780c91b1e2c543498c55063245ec10788cf03451a4ea1391d722ca4732064c38319b61a7c0ea8113262e1cd43ba85a30fce031c666866d0c361864a118a0512d21a4c5918d49060a50bc22a921f14361b4c54b8d810192330462f46938706336c0ea81130b461f9c98b87350eea28144b480c7199a508c34c934f05e60c3458581e316022a8c3494b0b8d3e19b4a11861b239a3172502c0c7199a0e0c34f866d0c36508c6b48b0b1cda312c3da86d3243e133c6938cfd13622812625c30d063247346254cdba846365a551d21f09d9031e66694231b1a1a7c82c94230b82157c06383831ace2c8455181f308ea07447c940c7860a1a7c0634ccd9c320b924d2c5e3164122666e088988707508c5d042e58d3e146c34780c68227508c6668ba101b6044c666942325da508c6668d470d3e19b430c80db28aa3334a118a19199a508c6d080db0d3e19b430c8455199a508c914920f0da613b4229868b28aa0e0c30b8d1b1b1a35fc1728c5d1d4a509c59089a51ded33460f48234868f4ef43f88346999b0e0c5edd423132308d40f48e550d034ef43f8834487072cd4340838301c227221c1c38317e91a0606d811287071a7c336861901b6114c345920f24521154a2a8b35183a185c30d9423181a13b43158bff139222dc5f386a5180a3a944c880a301222edc79486811dee2b2a089c3070d3e19b430d8c6d069e044c5ed828121b6063c0088c7124c60e0a5edc69f17b60d22664d11103e516ae2d581f2961307445844cc583e612049d281f2992f43ec62a4c91902a08d25bac297162d2b961589433062e23c41008b42954f1cdc7654aa5a1f231521acc52b0346278c2e78358953b0c24345904a952f360420e8d6895230ac485788a6951b0c24a5f4a878c7629ee84587c726b62dd43284a678a4a54dc0ea85ad1d9929862638a4181c228c60ea82c719e22b9439a49cfa93e2e524c5c4b709b6501a4a7c1d5046921fe2ef84c123f120fe3cf81d51b8d1f6e1f4901119a914fe64e823488f311fc967447789a652da11aca8d049e28c45208101131608d454b84c30c562a9c0f989e114f50cd6552824514a1093e1278a8c848b290411a8a970016036c1228fae849f2a9c11a8a970202054c1828a410016036c19a8aa50d3e0b6c1a4830d245e093c54343358c7e037c23b93a8849f1a7c16d848b1921054e0a99555049e054c11a8a970202262c533819b1482130c00580db060211e406482af14a20b0c19a873505221bcc9b189d488f32ebcaad424f820229045338235152e262c0cd800b01b6298487d872f0eaa0ccc1878a5082a708d454b8a410202262c261800b01b6054c93f8a6082a72904080898b0016036c11a8a9714ce066c26193c502b201940a98119049e28c4180822123fe30fc17c82af03964e22127c101131601a453d4101954e093caad8a9d0ce608d40808a7b0016036c520862b213e1f6c30587750b0611e2127caa70ce608d4080800b01b629041279555192d093e127801d14c1093e11a81010016036c5208677056614fc53390fb213e1cb4aad955521de2a9c127809a8a7f290411a800b01b62a5c18380ef150e4d345528c6d061a2a349178aa688f303bc543400b801611e429f883f28762a9241fc00b14a229044a794a30089002e5468235152e11e4662853f14ce21fc54884b70cea290452882b102860b7c3158843107e191c20e84d9139e002c3c0873b01f521fe18184d510fd273e23c853f198a19f45338a5106061354553831727fe50fa29fc2350a7e2a945208a9714a2037c0e58245266514fe4c58cc9148208d454b84c3198a11e43158a8d0916273c90786190c36185c55386a51522114c20e8a7b0a7e1a2c35e94d120993326528898b046a2a5c23c8a670916483c5488a8d09b24d5c5534cc588f233145528cc9278e2a42664c235152e11e46628aa5151a13642488cc914f6122c0f9840b081213b480f4cc983e608d454b847515193316530894f046a040433b8a4114a24ce49998c892ab5253e11a94488a7f556c755955488f32a1c54681f3046a2a5c553888714f50f4e4a788a6846b2a9c52083d314ce294423c8a91151a138407b898b097a14fc53083170c5650cc993823511e1314631d91ee975f21946284ab38c822aca458c179175d1ace45886b297af0c245eb4b83a2b62e0a52bc7e514ad221e1b8888685d30c24174432786060c9a2c1c4c50b050d862648360998718c4aa84cb9897246a2065c0cb0d912bfe2948afe974b12e4a4c4abb89aa2aea02ec30900b92a4e18a8ba48317062c549490b92165002380c47f0e011af633986bc80fb131c03e43618bc60d82081c5e702052d9e2628b6693bf0c5c95f41838a62060a07dc64701f514fe07b898b08f22a4425e8a5107a6299c08e830f151a10744ef84e1154d11e65208aa70996) (ReplayFast.packedGroup 6 0x224448b83170c8218ac2f187e107b24cf211ec05700b208f44b788df119a0b9c31f8936847b25444b784dd126d06ae0d5805700b6254446f896f128a09cc26d87890fda262445a41ab92a225bc46f805700b206bc0d5418383061b7a0d5c8cd240e0c4449b874d0d6105860398075035e04a40968221055a09ec29c8183136d0006a7d817d0002224207bcda910d1000624680f71a46245400082531a4605842f2895b00aa016429d87fd0e3a3c1484581ab26ba226a0d5c05500b21ff438e8799097623aca2c882c82c3179442a8f050976216a000c48d01ee348c48a869d09f2050c040800100ae104491584d7064a058441d82b30e8e1d24845873d0efa05a411e889f11aa246c323830f0e8606ac453423d8bba016402a823d0ffa11c44af81f311ba24da238cb1f1451058646084c5117d03de34e805500b20c0c208922b09ae0c9407b88c1117a230c23881610c922c7c33488c70b4e0dd4391432580ae01644288859109e213432382e710cd058618188bd1186015c02a895f064a0e4477d81611eb903de02b80592482074407b417d82fa25ac23dc48d018d094e49384c5122d092e2f3822104a505f64a8817d12d6092c063848b123e23ac4958949110e2422125c0c70916500448a82db08da1a7c02b805b08f6092c48d85231ac1092e16d869f018e122c125878b0e9a20ec2a682ff2802015c2fd8929246e50fa2fdc4d9083a0b6c34f80c70916092c3c5874d1076153417f87870efa1dc4a00846d00ae016c6b0836d0bf6257c3218901288231b22fdc93903e64d54a02891088f7092c3c3877d0ee22204438887b083a13649aa88dd08f6222a2a6c24b0f0e1df43b888c1118622f420d84d926aa2374463847b9456257a125c05700b6470c812891a82fb015c02a896b0c5a1a7c063817d1726122c49788ef280234ec48a838f102224348ed909b280905f6125869f0c5a11ec0be9359071e153440d8805101e221c401454d899e1334406447b85fe1a7c26189150e9e11ec315854d1252240c16d891b11ce26144f085df10ae2ebc491454d8986031c236805700aa03848ed86f10ee211044b485239542241a23dc89510f621d4440888710e1092e34f862d12a22334448883b05661d1c845824b124e1334736886327ba210a125c4bf00ae0154448891510760e3c3a588170de6476a0bec9150982245a07cc53b0c9a06f407f824b01f211ec1848ed105d24ed489d8c4d08f205f42da852309821802291c53b0c9a06f423d824b01fe0c2476882e9276a313489d847902fa16d407c85df06da07ac2f393ed18aa19443e287cf0f3e1d143ad87650396148c64c8e0f1815148e07c853b0c9a06f423d824b0c6203fc1848ed105d24ed4626913b08f205f42da93ed0ca21f143cf929f0a46039476f447b952e2c5c07c8a97049614ec23d8f69115d11ee26b80ff0a7611ec4728a4b15d911ee26085b50c0103e654b80f915ed11e623c833f27e630fa23cc2210bce49cc56b8fcd0bad03e6125863101fe135454681bd01f10ba62128421084614e4174802a849750041258d3b08f232d41ea8cfa88f3092c69d9443280214ec2ef88af080316d423c424b8bf6092c2fd847d08f603fc0de8a970a76153465e88e515c62f4418b81af080115362fd847d08f6500407f81bd152e16d448283750caa181c20d92cf0f8a1f3c2ee879f0e8a1d6c2a681cb17ce341457b81af0612383c61d4a75967a2abc0d78b648bf717ec6578bdf090240ac3e28bdf16c6308453a45fb8bf616d4a00860088f750040de847b190e06f41258c6707aa31da125c53b049616d4457447b837a193423d940118f2320c69d8c6b0bbe16d496746138c9a0852130d3770612133c130803b0c250f562da83d495370c0c210900b026234bc4bb92d8952f06f4326822b0a760852538cc97172501860308063012a025c1194a5190ca17a45879435005528b66c681e91819281689382668a7300a42f385391409286e03086f6940b087c37b49a180564b646534991815e39fa4bfd39703c925f622684a4908f0b0454946f78baa211c2ec413b8022010c9cc86f70275250e4bf8b1a91db2a945c945019cbe140471542cf98020b3c6b740c785b6031a467c1b72849044e08981f28e53102c1ab46db8aaa4652369cae103e51a4e14287f104bd16fe0e881d51635168e0ea85ad24190ce619c8ba08707177c60942f383fe07049de945c85cb15742e042c5898a07542ef837705890a1e11d8287170908ee0ea8b088227129485f83b081930d1c5f040c78192031c2d18b9a818f0b94064811316da03245d38b930ce6031c292869f0cda41642d386170c36508c26082350d261b6c55b4113818e149411d80c902261a7c82c85a712fa0e0a172c23b01921a7c59a8b410b462e6c17982e5192a16fc8a18a2c85e72e9c3398b9305e61f9c4d08b6c8b47032406394231ed6555c0f98339199a102c394438396f610645b38b6c84772e1c064c0c7284626445288bff04762fd4064830705fe0c144e4819d1596074447e89428193333411d8bf50d3e2ffc60e80c9022619b430c85a32472303211dc0c90d3e19b430c81f3244a487c27686a5081608ec75183ad1d7108ee912921f200d03261c186d3182608ec6669423217e0322369cbdb018d16468eb8bb687070db40638113046a42a40ea93688193))) (q (q (ReplayFast.packedGroup 6 0x15499f935d0e05015602c800102fa22d48138747150e014c3e2863b0ca21ad439d94bb040a20da029c0550396040c0298c3f055a05bc075800101be01d4129865308da05f419681af0a720a44180822104e617ac14183290c3e1b7c66c889f147a24a2029c74502fa015c02980f710d5014e02a81cb02de040c07587450e5e0004029883b1182225c31d902b114e194423680db2af60b9c07f82e928a9015602d81030e5e00040be832d06020154434889b0c0e0b0445682af1e320b8c4fb40558e5e01542a681030bce03ac000863b26b619442d380f301fe222c2958baf293e1b0a079c1030f0a03ca02dc7450e5e05f402b8157026d01560b781030ece1bbc0be832d00a6015c02a805b024a06bc28b819507b2222c8ed8812832b015c02a887523b62012092c7670e8a06ac17383d90669016e02d80570f0a470c216872f024a4d6c452416f80b6015c3c291c302061d9c3a2817d065a000406f860107b2148a081c10302de218c44881d712b505be081871b00aa01640b7823f0bc2256a081c71b000200140e5810282df1cbc2fd413790d64d6c44b410382fa015402c8863224208d2079c17d065a015c02d81af10ea220444184bb1e2503ae44887451076233411b87850e5e1c6c02b805b00aa0164081813701d6072c16382c101b6182c90480f30a6e08fc24d890881e7015c02d885509e2216a075c1370206000411b87c70f0a1cbc38d862500aa016400280df09aa4c6407586310ffa2154a50885a81d70c0c02992090262402c07980eb25b248440154137820605f400082370f8e1c6c196862500a6015402c8137000a037c26a830312b61ff442a85df1fea216c098900b0ff605bc96c891d2a4504de397871b03964d6c44d85371099040e397823702fa00041968053020606bc06f81cb27320b0415791ff239a04dc7e68dca820705f400082370f9e1d6c39786390396065406f8621055e187c16181030fbd18e639786070f8e1e14160935b0c1618c448b80010c4a177c7fa88a48c63015c02d891109e22502303ca8b03960b041578239975e3aaa11bc2370472240a24dc67d093508e611b823900b6015c3c291c30e8a1bbc0be832d00aa242443a883b23b622fc0d788048a4724240d78335917e20ec43a42398c0e148c42a81cb0e3605f4000864d00aa016411c82970669181e4ad871b02fa015402c88550ffa49e440e4523800a000211bc0010a4608dc303800512b5181e397871b039614dc2fdc84b26b6213211bc05b00ae1e142fd91c30e8a18040e582368c0305f41968001000a037c4a081af05cd08de3a2872f0dde18049ad883b046e22b400e88968c031e143a2817d00a601644458869024a409c28b886a8bf71cbc0008923000a072c2a6c87b26b6227a29bc05500b2382a291c7c3206e1d9c3a2871b02fa000402a80590bbe0f6407f889f1252409c98888c10bd609cc42b823f03a6209a139c17d065a179c1108ae7035e09ca278c4bb093505f6000817d093b08d4956865108e316ec0f94253800218ec31c88a282fb237c0be825287b3016c02a85df24150b9e445883b118d094e00081bd12b505f63e2872f02f908de02b80550ffe476c44f417d912222d40be8000824b015c02d812483571d1402b8059035621a411b886a83571d1441d872f0002225c0becc8926b505561108358824b21ec8e18882800305f446f800102aa218a000c00102fa054a000c00103a22242000c29707b225ac000805700aa016411c871d0e42422c37991c705ce476c09282c71156227c06d8253249e06aa173c29700aa016411c81690eb221a48a58894847b074411a41258562015402c829703a204920abc83b01ed0556173800100ae016c02a823d1292206c0aa892923861e2c37a847082ab25ac0aa823d12aa1a74000881b05ce252425e805700b6015449e841d09361e2c37a815701b606aa11ec15512a208f44b583d900ae016c02a805909e212f424e85370a46481c41e874b082e1bcc0ab80db2452249a291c96b0d3a18b429194bf09a2246a29bc4f100ae016c02a91c30f161bd48ed8890893b015c02d849d0f121fb4270841d097a016441e8989287e0b6418685eb15ce225a291c301118509ce7d3853682ab0f640be82e700ae016c02a8273129223840cd8155083a24f2139c05700b608f48e386ed212a09cc278c94505cf0b9c4b74471a3b62252173c17d11be0b9c339805700b20f6426191c70dda1bd48779207122e0fec4668baf12b50fee3138bc487b3000440b42e78bce25ac316800102fa015c02a82e71002236434e84cb23be22e4436883b0e961bcc8ed88d5243a036c46984c902ad0b9e2f3867312d600041738301175e0c94486894b0bbe2044264862700ae016c02a87bf0cfe1da437a83db02ae0db41bb80db241234ea192c4cb26290b9e466805700b2481c3a586f3112225ac000805700aa205c4a891db124e487445a80db2141094e34e8950847b05f446f41ab89a253fc244934529524d44278851b125a0fea000c96b02fa000446f81ab047a255442e88ab17260c5c1588cad106508f60d588df047a0b9c42d88a51106094c1588cad10590b9e45a896f062e015c02d827321fe5292129c8a5062e252211ec23d0356237c0298a9b28022544431825312de224448b86730c56178c3df425380b601543b4896f116a) (ReplayFast.packedGroup 6 0x23e411a40c188e214dc060869d1b0503062388d83105e18b429b848d018215342ee91df09a22c7c6028d311b0a2e34506824f1afe03840a2c1e9175103060e48c9308e2360c0a28b8d1b0a030412785dd1af63014627819d1afe0754187864117ba2eec29882748183361412786791af630140ea80c0828b14dc2468b1f1b0a2e346028a0d189e06741278d7f0c820c3c36381e917520514783435589120d522a6c1c91925067e0cf84648a6f361460281c919262e3411a86a515c90f962f583e48a2f17a466141c98392360c238cb8d01be072c60282959e1e091623882348393031c2468b8d039208dc6ab8c052922283211bc2e71a610726173940103e62e4c5048c031a7608dc6a841278c4e177c1fd904f2372419c35d86092ac902b605680ff194102b605681c9024e0c52056c60501fe02b429b85f1062e153493780af0c7619340068a2929ba09144ac9529040a0a5415b85168c0b0c5c29b85eb2a061f9c397864d01be072c9ad923c8be3517c2a6c7570f8e40ac3a983170c9a393c30282b1247914de05683170c7619443a092eb0f861f3c39c875b066209bc1f7831724de05ec168c0af057317c43a8878f0a6e153402482d0815b1ad407f83170ada18ec326800d048a28a44ac86510e824bac57581e90bce1f2c3e185ed18b2442c3d690370e7208840bd80ad04b20b448e986dd05711ad62b6863b0c9a0034a4a42b9857238242c0462f8442179c18082f9187e058406f4099832e19345498c59033a18bc58d85e7013118be326862e8a2f3a847838b4307de17c40bd878f0a2d02666098ca124aa026234bc0af035b05ec24d40998c6a365c29881ad04ea45ec2a189330e8e1d343a2873d0fde1d546348c510d2e42dc3ee833304d602f41f7809884eb083c2ea85eb25fe08b475041ad8c6a23a45ee86b511e20fbc0d682748e370a1470f43ad875a07ca323cd410b7f038450a4435952616fc11a4431886a10c493f462f84560852316ceb30c5e18b40048db28afb086ca3e90e889c7134c32340fb862e0ac420c82c30e5a1cd439786050eea1d5421d8333098e0c5c39d87550fce420c07d833113124c4413c80af09c6153a232c7810cfe1f9c00c435589a20e8a064c56d01910556180801d02a9096e1808154818307a49c5865f0dde2b9483c825b17520a5414d85ed018214e2062c1d50c7a1bbc0f482b1062e0d5483c938b04b63c1c2f785ed018a02621aac317056218f4292862724be197c3f387e90fde07640e785450e5e1eec39e87a10eb615f445380c1240a0ccc1aa846502ee00020cfc6270cfe1cdc3c087e70e7618f4292819f2622229c18b92051312437454f80c10bde17b423180988e2f056c5c94341a0be0d0429891e08e0b0c44393470396264c8a321c5e50a56193400285c30c851bf615d92108deb134c54646f18832358a377c93b0cf2299a376c55f0a7d069633a941a810f021c0d246d18aae09a2367c48f06ad1b2e78680f28d871f1439780f38c9a03ca358cc8d24110e0e4cc933307062f92079c0f3062915ce15788468adf116c6b3856f0ae51abe24592968ad7005485e949f0ad51ab626e8ae48a73061429c469394a6290c534865f1551194e2f4852b04424a5c8c141f58e0a07d200cd31113120fbc18b82b10eb61cdc35d833106664d6c84180af02f60062308d3cf2486445a2b7c56f0c21191e181931484ab075c12a426da00a13f47b9417982f209b445880878dfa021a1c9cf510725190e2b291228c73123c9fd4077a5d201dc0f846318f8a1cbc305d0f92969181e31082af1e2a115a2fdc5fb188118060f180de8bf71c5c59f42698c5e09a212dcae520f2118c49d40018002096a058c0010161160e000913c8a9f000435740ad800202b220fc001083d006600080188133000404c454d80024aca29cc0010e5514de00086d0810f0004043452380021b2a28bc0010d9d13c600086ac893700043924497a9ca17121ecc5cf145e0fdc6f09436858b0ddc0ea85df058a1824305854f260a160a1e9c7e50d250e8e5058a2108a50cd67fb8caa82830bc40a04313877632e2173c48b018d0a8626d84e117f509ce515868329f109562f0854a84a717840eb8ecd26b508dea6780e125e906ae24380c6832b2954649417d9e1e30120b7c0e11521055e1c38930826f30cc73e4125874607ca081c69f060a0d3c15082a31eaa1fc47a78617046a37cc75e8255221d03de47f823481e7067442340eb9b0e2a540f48c08810b538c1634081860e0c7c094889302d605b47bc87f680b703ac63092a1060e134c35095251a962a4c0408d6b03e6016c6c18d071a66036c8df816b010a0464954862f2a8e366c24b909723f503aea928a93060e134c6a5805b01b605ac08c8d6b03e603aca6587470ee2501468e40eb98360c646d1408580ca101c2ee8d1d098a1dca02dcd4b07c211b49508307010a318487d831318361cb46c190ef00b6530c6d140859a960f8423692a1060e02046c183d318350206098805b89a605b473c84ae80b327b45ac40578c52461a02ac673144d014e5b789b500d22ae2003c97316c10006003882100020914003c96f000205f402987c5116a42ac4af8531000e1f9c3aa9311229617ac8eb8862800f2334448805902fa22d481387472116000435a80530f8a18ec328873b297608140408007010a)) (q (ReplayFast.packedGroup 6 0x134c2da837d0c9e438c3e28bbf19021e7c3a2876f18ee0f5420c867d087a3c2c06d8c7d111e0c8c6118f350f820f947e58ff302321a348ea409d83e600042da804500160264643847f04061dd43e6929b24a62f3a04cc00101fe03bc00080f901fe134c24492e115822aec95392771dc23ce430e833f007a424c0b585d92a86147c11380d68003011465080450c26011400080ad182500066098001027e01140f9809d0b5e02640d78d9d062e048a09fcee11989048e09192330f861f3c5249037003204fa04cc09d008a02646ce409d80024ab418484d5008a19443e287c30f9e40dc3ad81b1013a0cc414881b3038a2e7c3538c5a838b1ed43a084d709c217ac130800a83672e143538c48813b19443e19037035e002c0d98b9f013a2e120d9cf0f1bca1ada0d8c001008a0c340cb8317239a2e7c31082bb057a4c3c23c87de813b13843da4001808a07cc00080ad138e2ccc4e18bf28003050c0e28c8711b62f1c5a58ca308fe0ac40918faf0f8a1f0c06e80e30e5e1d143b78739013a065c6148c69246630bc69a827903660614000409d88fe048c3e190370f8a1dbc0d8822315b9000611b809d09c20dbc00042378dd2088e3808c7a838b050c0e2888916662e7c5bb831708fe4d848dd9233185e1f0c3e7817b07de40dc3ad945f015e09bc2a793c3170907160e2861283db3ebc9998035056218ec16b875b0ce64c6c81c8317246634d400c945f21060fbc137817b0aee07b40578523083e53ca10bc3ef0a9d071611585e7061207140cb8d2502461f143e187cf0e5e1d1481b87390eb64af419881cb0522097c107917b1766231462d863b003231a4919909d03de160a0e2cd250456048c3e287c30f9e40dc39c875b03622fcc4908d450c760ac4902801928be4c4498d8989062e420c0c2909d03de17b40dec0af093506c63b781af0362002c11085e708364b3468c8be5150a474ca794123a3d2309a022c70917e206f40f98123008a037c0e581c509020a5460441c581be072c0de81c5266630520e2c67301be072c0de939d0c4a47a43e283830f0101160918045037a19340e2876101de1ac42768a490012171476141c582460df432681f30816171424783b0824718b4a3d862d0d420c145f881bd03e6179c2a494bf2afe2a2400581cb038a18d410b89fb024627ba10bc62d0d420c14a5f8a89039615245f881bd0c9a07cc10b8bf300123c3a10bc47f2571071650b8d451a3211fc52c41918b7608d20c0ce8f1d160eac74240c18016033c06040d99e5a0b8206ac62d0fa2219430c8621085212a435590a28183179406081c729ca14ac0c4839903e60f6488840c18bca2b6406086850a5615940c48eeb05c1030631685e515b214ac34280d909561f440c484ad01aa030432541158fa21794295858e81b303641e0818081b314ac2f28ad9031241fc012802710ca0e6408a861b0446036208ac62d0d0a062483f852b0bca2b6468084531c5214ac2f2818907323322067c00b022a219429585e50aca4df44f486850312085c01380cf22fa071425540cf822a219429585e50aca4df44f48189042e009c080907f0b3e0f9c2f98223019e036669c81f309ea06444be80d8819f1794432852b0aca04549be89e90312085c34284ad0df2033c08742238d0e1a1420582370a2a1be435f42178d0a00ac202835b03e61a1c11b9110822b18b434387d10a5617942b2886515b20c94a4f81012312045401590a322464c7c11193a706521654350840b199104563e885e5201a0c9408093a70bea03040c4905f28ea085c86d8115089a043a10bc1f30d0e146411b8217094a143c70686a3054e0d1210bc685042e1a8489f432583e61a1c342852b0bca15940c4886515b24a5c8b58931095612c40c68bbd1c1a129411bc62d0a220efa080c5e517061c6a060c6870bca0c94342852b0bca030482d86af0c92179456c8c3517aa12aa060c1f30312179429583990816129424585e50a56480c94b82e08017002c0808237180a08d468281f306e210b408082db01820df41fd8d0503e6102c7ee84091ae90306080869f01820c1c51583471caa07a46bf43fb8202149c060400b9926002c5c6419f8d3248b48db41958ce618ac0cf400b980a3614060810100160654276831709160cb41fd8303064635d4208c40b1ed90fee060810101de122c26a953a832b50bc310848b09aa1a74953841124560e5427b400b980a36140ca83fb1a62355c35291f115ca036c00543fb9aea0656080832d018248aca7d84d7032a23c2187c2b1062e1cc213accad046905f60e882970c562d14827414d83960ab40a6862e820305f40808d831926054c6028275032a36146428b8c84eb360c31d8101192614ac2f280c1003a00145c68c4f03960ac45438637061e2cdc3a3917b04ea36120bec1011b06054c6bd882f17922e32080cd83037a35ec1fd8b110182360c5c681f3020207442dd817c88e314ac2f286f724ae315c56843fb9b06030400281df03ba072c2f48d85128e2e3400e89f3189e35d43db887d0b4e0fea1f2d1010f8a1d1443b83e502910fee236847d139e34c2127c5df0ce644e455383fa83930b747e1419d88de232a060c4711b0630146c28673171a0ac40608a0d127e34c429b848d0d3a19042a6862b062e1344a8887c8818303040e48195192636145c68c051622) (q (ReplayFast.packedGroup 6 0x2a62150cbd320dd01de3168076853318b420942958c5a0daa149c62d0fc509e6316836684ef18b462942618c5a2dca11cc62d151908de3168e66846318b4a5f422d8c5a0e3a111c62d28f5080e31694c883db18b4a9541eb8c5a38b20e2c62d20d906ee3168db0836718b419b41b18c5a42220d7c62d21a10646316903e830f18b40c341818c5a30920bcc62d1855053631691ac827f18b468041238c5a477a08ac62d07d903fe316907481cb18b485c40e38c5a4ada06ec62d24cd0366316906081ab18b482b40cf8c5a1a4203fc62d0c45014611286b2803f03e40e5801f2596045a00fc00301f2072c00f933317e9007e0008e8f01fe000407c8e8f0abe072c32a87c5003e037407180db0e5e01fc0f992e9019e13e428680511d1a043c1b790db013a3f6470b83eb0716139a067c64d0006123a028ca3b01b643e40878e2f0582436c15a8e1709e21b9c8af4045911e002a00fc86f26590066014802313f1003e95686ca8007000407c814d001e000c00c81cb03e6064400f86c31165007e0f98191000203e40a6800f000600640e58101003e18cc365401f8abe0de42ac93da803318b4432855f06f215642b082ff25b208e489190a320fa1bdca72940f09420354248874f066e033c06c40038006102c00080f9001e157c1bc864d03e6007c02880e500320112072c0010c9a102c07c855f0ab215840f9839900890146326855f06f24f54028804585ba444200fc0010006102c07c800f0abe0de42ac856103e612941cc8019186a45b200cd0710b2e0fe44984003800203e4007855f06f215642b0814d0c9a07cc2448003003e0ed40c882dd20e200647f740038912134400080f9001e157c1bc804503e6145c350935f072a06448388ec111a2000c71c400f8c5a053407c800103e6003c268848908a2487c30c861d0c42108c53c855d003f219437b81b913f1003e20580e508160004a7a80f9039619340f9800f0a5a4ab432887c50e5e0454a7e85c30246133400f862d0c9a170c00094f5255a19443e2872f084603e40e5857320d9048e316852d29fa108c0118029081607cc22b83a3021a4ba483686071525045600790bd01f1003e316864d081600040a6804501f207cc09f811503ba003c00f839b20e214a404b94fd14162914028906c803f13b4091400f860a03a49b69069001e41c400f83b8827f18b40f98421243e48241c99061021a06ec32592e920da552208ac00129ea4ab432887c50e5e102c07c81cb03e6002c22584ed0cea185408a813f1d85053602280f9039600040f9837b03be4e6401f94f5268a002c225840b0cea4ab427686150ca21f143978115031204fe07f80b2822b002c5c0935b05410396000864d03e60b7409f8188808b03e4000864d03e6135429585e52a7a03bc205948501ca062490480ff0dee449413b804481cb000407c953d06f603940bc855f081607cc08a8191029904562af8101022905e626a80ef290a219401585e50a56468495a92590dee04bc638414d90ca13540779485172a00aca9e85e50a5646240a68feb11fe29ca0a6c30909aa042c66b92c916b6093437b40e58c5a000407c855f06f6135407794852a7a102c2f2852b0c9a07cc01281b90376077485194e50dee4f644ec83fd241e064488882dd12320cdc0858fe70fb2171c0a1864d0c9603944118eaf1da6264425184ff07d605e47e3413f81fe4ba2091c6a5016503fe1448f6a81f3001400040ada202141c328409d88fe2124abe4099a79e08d2022c2dd25d100660f9846d0301001e42081f28003026404e81f3000216d4022801901b605340568007027d02b607c84f901fe050c2da91010f861f3c81b875b024602b4a2f930f13be0c5c988826f156221e419983ef053206560bd854e824703e427c80ff028616d423f8aab024640e44ef83ef0361053604c8045000207cc04e801901b616d4326814d22021f143cf872f032a229c54941958b6a07145978bdf058618242e5414d8002026404e804503e6001c0e28bf8800f07cc2da863b0ca21f1439788a716e22dfc00390e2803318b407c80ff09a616d400c822b0dea2a3c7de811900ea07ac31d86510f8a1f0c3e787450ede40dc39c8da9029a11fc0d9820314ea002c0f681af1879053631d80ff01f20c2493b85b52ac206545bf8c45029a1e420cad5610b6a18ec32887c3206e277c988819509ae17ac5a8419596f64bdc0ca41eb81fe03e418492770bce134c2da955f038a2cbc5fc87912202072c3e281610e5e1d143828bac838b03fc07c955f0612134c2da847f06ea100432a84c517de2f8c3e28b2d035e1cbc3a28705175500662da8019027f02b4091c47f0b6a4f34118812325dd02b65978bf90eba2b1200cc0ff0b6a18ec32887c50f861f3c3cf87450e721d6c09f801906e64cec2e585510c1206cc056800b111e29942fd833105a608b481341b38b6a3e8a00cc5b50c7619443e7875b0f8640dc3e2876f0e8a1e7c0d98375040607ac2a8800b111e00645579483167900668f2801915f106ce5b191e515dd06c618b863b0ca21f3c3ad87c30e7240dc0f68aaf10e649bc1989041015e0a4c2a7413f8b6a18ec32887c30e7240dc3e7881919e6264c23f81ec82472cb48f28ac2815b16d41b984bb0bf1027600080f901fe0274a4581f300020114643837508fe03e404e8bc301fe) (ReplayFast.packedGroup 6 0x5400c41018202555a23cc5e700c102c625f80b088e71a2c38542e386020b8a238c4bf0a69113633b937883930cec0e4444b81c2249221ec2510992085a210d00308c23cfa209c19b0c210dce1b981f286d318741b443a5874a07ca13cc279073d03ce15982b101e510262c98c9c880b2e4c72e8c54880331d4450411b8bd6046a1fdc30118e504be097800a800300046cd43f980021a4a029c00100a5016e000805a859f0004167406f800201ba1f6c00112e90fae0008b5c87cb00046cf43e3800245ca1efc00128210f66000880a878b000475a43b380024e8a1d0c001193d0d460008c6486770004a29432d80024f02195c00117990c7e00093b8863700044b643158002259a14cc00112e10a560008d6a851f0004654428980022fa2131c00116dd09460008d1c848b000468742298002263210bc001143908160008bf683eb000455441f1800236420cac0011b45062e0008d2082eb00046b7417380023652085c001183d03f60008d4e81f3000463040f380022ee206fc00114f902f60008a328167000452140ad8002294a053c001139502760008d4a8107000460d402f80022c9200fcb8f0015003e210800a800b02bc137821680070c3c27e943280030c540018083001e00bc00f8001000a072c3db8c42801f00bc00794b08107000400281cb003e318c87c87370f9e1272017c42d0002029c00281cb003e003c01789f3062a02cc041402f846a00bc2d88083801e000400288b30f8a1cbc056402f805e179c000852b001e029c002858f0c9a0b7472a809b0486007c19182350dc63efc10285c31fa900be017800f0c9a001400f8083217a192c4ed84708107029c04189f32802091400793fd003e08d405e80df013a06d206fc01f226e4cd488440bd801e346c6d089a5226d02b60e5801f01e5020e326800f000a072c152801f0646555c11a82dd1caa0c5405680bd1f7e08147878082817b007c0078abf1e1e1edc5db40ad854a0c8c61c8fbf0dc607a460e40ab850a07ec9de801a803f00040538303001e19342f2852b003a007c32185c313c653942b2828f1a79029e00180a70bce003c000825b01be072c18a80ad2a3602aa056c00f27fa029c2f3800104b6037c0e583150c1602b439b92b90f9e11cca90865081673d9483d8a8110f902b605385e7001e000412d80df03960c54a5888b30f8a20e462140ab8c6222ca053c3150c02003c9fe80a701563d92053c00f27fa08d405381d11e1e3074055c673046a029c0e8800f0c4a02ac7878a7b2a36288ca8940ab801e2f044e48be72ace53aa053c00f01be072c7bd89a2813b559c575956c80a3028c028408796420a5c6524083959601de14b8bca801f003c000403795f6038418d402f8c9a1c2410a401fa17a0012007c1f30006003c2f285310c9a007c2b2840b091e0eca00fc0f9001e157c14481f30006193431c400f83e6000c2f280f9020214c427c801f065a27cc04e855f006e51f4873802f23124924896800f2362495c0c882ff09961c544bd894d00ee0d5c4648e311cb2020c19d810b0a121bec1d08e0101661b741668b06805f27cc873855f0d420cb40f981010bca2194298856d0456098418282a30486132ca7291830dee25ec2c48f09177a4e1414c807706ae23247188e5902e60c7c085802f1d4e0e847008dcf059a07d201bc5e501f214c408081f30006007c04e855f0d4227cc19684f910ca02aca768261060a132c1a5897b015a17cc2fa858904d200dc8c1826327620a5488980a703160d5c7188e5919ee042c284804904d602cc0ba83e3010d00de11581f3224a0884864832b081e15e48d28173006d02b611581f310ca24c4a72851313d6449487690c906560f142078579234a05cc9c28037919238c401b8ea72a9902ae07c85310202000c00f809d13e6462485e9249001e44942f280f90372157c35089f3065a07cc27c80ad126206540c89257210e023c04f80a31376103c8be88c91c62396467b83a1020a02ac70080bd01f9065635089f309f21a3c265834b12f60f147db878d27e20f7c7188e5919ee25340598049015609ac0ca40ad8d4214c42c585890452224c41a81910e2a0c344a6903d143d003e2f280f9217a07cc11a85bb003e072c8c18a25078a132c0c8800e813b000c2f281890aca02742b5837e813b000c4f985e5015a06241b686a1046a07cc2dd8261060a4a5c7b184cb069624c48c1800b061a17ac892809d0e82322c50040ad8bca4a5c6ae90a2803f08d40f985bb0c9a0b7474781f3003e11b432682dd01f2157c12880ad29ca162c0f840ad800607cc11a85bb08fe02b43e2872f08da193416e81cb037244941a887bd022d0d464ea80f284a3157c0f985e5054a090c12883512305007e11a81f30b76193416e801f15250946152825100ed0f564f389fe85d31084211861d0bce286c174425f8bce097c58e8264877348240054353a5160d4a116c22d00150ed61dd83b18956002a1d5c51900150e6681b8ad487273cd453b438f8bbe238a1c5cf7720350b660008cca823710749a782d90fce04643c2811b15ad0e0e33984b709b615043ea85fd212a1ec20c1c12d0442060c36f85d717ae14c4a7b43758c561f521b8c41b097e12521b7c4492a590dae34e94fe86cf07cc1b88d1e866f155403f4325956e038458142e19c36124c74e42b58d16))))) (q (q (q (ReplayFast.packedGroup 6 0x10c406d94ef25210206269849b0cea12d426a915d0faa425403d8251013a32e41e38cbf26f501ee2698173093501464b181f48077020c0288234802f08d400e83b3002e00ec04e84b90cea007c041805194be2a4a01dca93007608f400f403b803e0f7c01d81b100a2135403d8119002e05cc54986750c5619fc98981a48077005c01d80678976094201dc6c50d46005c33a803b01b62b1c549403b802e002403084d50606556401d816b025a14ac0d9403b89aa00441bd833d007615a2004c01f1526020c11a93cf0e6a1dd4845873701020024028801f00021784313829500ce120433f91b70ce60a6404480fc810300240f8405180a25002031c063094d0146122890b0111002600e82150306025c26983030d06020403680950a62002430d82bb03ee014495086cd1d8d0146269801d0606143402882ef1e5e0332028c4d3069626ec8d84009803a060c0ca843503c6134c03685310d06025c040809500b602d40288203254246c44bc80090b8a043478d42039d8e434c20191310bb60bc429e4095812a146a0c1c1b1030506ce01582271c96176407bc3fd1ff502d604b80b500010336269831d21e24a8205ac30305ee0c3400f85e10c4e09445f68294812f134c1818131002e081437e809727ae0bec2e684a708522584076802a812f0c0c09886fd09a6081431082bd094e018c1414095872a3b1a044c3030262003c4bb84d5060604c410286fd16ae05aa00bc131002d01ee00e830300f602448cf407b860600740b68f2f01120fc403d80171ff60d741b1835708da02d41dd816b01b602540d981731762543c04e4095860605b41f8835d06c60d5c8ea83448113005c337830300c205ac797816d0dfa005c04480b7016a02540d980970b3a0334215835f06ca1b3a04bc22504660bb41818f2f00c20c9c101911f24b6174c2c4859901ed0256181816d1e5e022400b8173060605ac0b680b5068a02dc07791d507b232fc80f4089803a01ea00bc49b0496018c0448093012a025c00b8261036213ca141cf2f0055092e181849b040a1bf4797832700550896181822505f60be430f8f30840b109c1e184a68307007410a401f805e00761258223003e04a4096801d23ce179c00b946321860a0a0b0c195052a51ac128401d8496088c0c1801f09a60074181822105ea006c310897f02c1060e8e6824b003e04c408c822305b21e1c3f485e703062b9c1dd85eb238603f4643931104090b66845824b15260abc00f8223268605862f3801702c230fa00fc24b05b24b8412584d3151e036c00e8001003e0e8454983c504a2027425d8b5885b318848ff401f8496134c181816d0496134c111801700ea0b6400f800b084e268216cc24b0446418a125c2d9093604c4181822115ae08e417c80630782092c35142d9832a19cc00e80010c4e0c0c16c822123fe0be430f830d23ae07c41d085eb13150b660f88a93096e065408c8673003a0e841758ae70bd60b62175c01d0742065408c80010c4e0c341c142d98d2a0dd2141cbd71b950986098849b0951046e0f894dd0236065212bc419087d08a6009802501e903fe24780fe832702840488097138904f61f285c302ea01b42f483050446016c350854904c206240aa8359091e064c92885d10142100c09e8f631e423c942498f108327062429585490bd22574498406d80020e8411a83e500b6168c5494067933a062a02dc22900b611ec1f5405b81b6019c11186a109a60c1ca4d851d016e0f84121807b0e22004c02d8667236a07dc648405b80b6019e06d949b00ce1a8405a806d0122023c2698307032605aa033c0db09a60c1c0b582292936019c12b90f704464564446905d044627cc24b8009086a49a416c425784ae14349d9406781b6095c28693b304520c1c06d84d302d6526c11186a1060e0d2c0c691311d8e127411182a7050642642ed80670446468493489f305d610d416cc2d91f31095ea4d92df09a60c1c0b5818d044643c4008954a84870d3c06780b504ae0f32114c0db2a0d06ae7618a6d1c49019e0ba80090a520f92027c067009e0de42d381ab0c92169c83894750146038a027c4490886013a0d5c64925a24b9c29483e717061a0c9ef807e81bf169c05981ab0c92120c20540b38012102c05985a70fa2243c8c189312146072c86282430bd6152406f40b38356102c20385a706da378473c85e50fa202e40e58101274e17ac06f81b10a92214c05940df85ba23fc1fc40b383ea19cc05940bd892a0ec2059c0df017a02cc6f18228875311d447d41ab8356102a18fc00f092a114a0d5c31f0d3a06ac96183a9095912be25785ab09562932257ca4f09223042256c175182d0ea626b8175046a2e846d08ae519490c7e1f28175895608d20b9c31f02e613640ba4245896e12ec12241f3875207ca255c5b303e512462dc81f2875f0ebc0f94391872207ca23ac47503e510ae248842a827b124409e400b895a002a254c4af0015129e258800a894b12cc00543c18782002a095c12b001504d609a800a87870f0c00544a389d2002a250c4eb00151276253800a826304c40054427884e002a214c4290015126e267800a892b1334005448f8996002a0aac5e502a911ce34684728903189ca50447f8bce15f223ec645213904ee01f813a84f7218413d447188de11c21b7c35f06dd014604780508033) (ReplayFast.packedGroup 6 0x18c866898723f2283a031c4db1d7e11d427d898303aa280a030c001005f19a43248112802f0104394400980021a74837950901290006004802f002e000417492e08003005c000802f0a563e04004831b09a217a400c848906aa00940ee9377043e29442ec868701ee0c7c28d8e65094209740d494fe80130f64205800905ba0024017806102a500be0318067152600bc10b823d0169018e031806787b2102c00481c880c7005c033800f25c1017e02f806280cf0ecc0338a93052a01d4270819480eb107433a862b06ea40dc82680750fea065203ac3bb0c1e000202cc6270cfe1f548dc874d0731014e2ef8058801b417c036400180a6005c0008009001a1354351823880a7005c0008ee1001901461b984c1049d00ee31f90a509ae13841d5400180120034030843d074200ec549821701f2000431383510cfe1ee48458b1300a100ee004828e801b0854004c017001a016c268803b001e01d40c885dd0bce00242f2843d000210d4244950508a2101c059836d00a600ba03ac07b06a2003402d802f152601d411a843d03a20ecc563407b802e1524006403b802e00342a4802f0076094203ac0172a4a003201dca93001a016c2f184bb0cea20ac056400d87da00341ec81f101f2065414a808308ea28e2006c03b001a11e4549862b29ba17ac29886df002e0024450843d032a0a540f8825102361af41e183a1211a2c3a01dc3b3001210f401d4071801e007a02cc3730d11007e24a8134801b003400f813d0bd20f942e1817513a20162036c00f0179007e00685c30fa20f940ba85c3217a0e6c0368235003e016c00b8f1f219e0844582406d87ca05d42e1805988160f6480b801f87220a52006c1950ce601b40068a93000207c411a887f04a1005e03d80590456027412884c50c52005c0ca867300e2007c11180f903e201d414a40719526005c038407b813a0944262801700770654339803b005d0166549805900f610f400b83e324fe018407c40599526085403d8217013a005c02c80970ebd016603d83e3013a10f400b805880f7002404e832b152603cc03d828f04ea00ba03dc32b01f22a4c00b862b00f6020c12884c524fe036ca97844c80eb07e4058406f83d23a8200bc017076500760708256802f005c04e8295152600740ca863f002e018407c828f06220e842958251152601bc2a190fb041e1cb4a0e81a280df01d41f5401d80c203e4147819503e208bc0b94017803a177407f81f104a2065404e867d010632c4a0b83d915260ac4a8b8217002e03e418c88cb05290076549806f003a03e412883a1032a027404489f303e2136c04d8083063232fc4b2409b86da0f2c78b8cb90396195a00ec09d0836094400e821701062a4c658807c80df018407c8195013a062c0f88a9300de0e84044809b041e03342a1418b89f20a3c1f98173865a1a8c10b807b046104d68a384a682170e4423440fd99622e92065ce371c6a0e9c71940819aee06dca9340799d1e07cc7444071887a020c1f5937280c30b3c030946f003a08842f38301276201c40308fa7061a0074040813b04420004313843d0dc22a4c30f81a3074217ac10b8b2b01fa042c4d8818a80e30184a37919913a9018600e808102760884180945d05f2018461f80cb05ba5272030c22115ce49cc1fe830105f2179c030807102e604d403c80151ff505ce1108ae724e60ff418085e704f62d1a038c22128ba0af418082f900e249ca09dc2210bce018418080fb0c3e0af42ec817305f204ec2008071811a01c40a883c325b104ee30f82bb0c420c0461f89d508fe0aac046813b03c905ce11080fb0c3e068ca13946f22ca09ec200910d13a903ee11085e7060216a48e68dd1011e518c9d84081810203ec04e40818bd20c0403082212306423404082dd161e0f0c00c866f02e6102c1ec8fe881f706542168a93003a085c1f18315051e020c97880fb0529060e098800a815b4dcc05640a78562190478340538aa21e943d3876b0e6e060c76b836100a64c5c053418385124c5c1314161a75a11420a9c32306563f3a097c7d7172e1e5c14f877f04e104b675884931d7104ae6eb83a71bb1029670e83a71c4101d602d80db09a60c6c0a9800901f201bc0b0817102d604b4095812f0bba0ecc1d08e5300ea026c295821b043e09342b480a51dd600ac251842707610586147809706124a9c549802f076602742628057103e30dc3a68f90825b016c0a98195051e036c269809702e205ac0328119026203e40b09345013a04b402b4161826203e408c819509a6025c1b683b702c24b8404e8629098a2b34791876909ae0ed41ed41618c321884007814c82a7036c269800902a602749538ac125c22aec244816b05d2035c849851e82a7002425d8629019a0584017805b01f20a3c04b8781032a1d547c2815282c3016c00480f9051e036c2698097151e04640ca867f025b1d34a468a92819b036c004805b01f2134c1d98a8f023201bc0b040b58c5600bc12884c90766025c563824100b60cea04bc6730329002600485e5002d022610b88a901390206295825e80f7020412885df000214ac03d868b002e135424d8a930766065404e828f01f2026c18882b3041e45ec34d874b0bd61e2418985d28103135404e84d309aa126c1288a93010212d48ae807b0d16005c0f883bd023219d41b880f924fe)) (q (ReplayFast.packedGroup 6 0x14cc86a85a507ee08d4017851b1d8e1b7c03840d58002122c00b92250012003a066c36b000103264d68b9308161c5c5c384751131031e69480bd1a9a00c46438d3b24622fd205ecd4d16f634a45fa8235006200046438ae509c2123c42240a9862232da04ec0310002321c3088b030bd20ac419987310eae072c39e94f908fa351a042c1d1159500c600082db0061016e0c48ea8806f0e44a634031846a00dc5ff8001006e11ec0188c0c806f00040428037013a11eca00805b017a031c2368be11ace00c49b38d3a810b016c3404031806e0274018872d0e6a40dc3ba8969010a35345fa82ff09ba05fc6214031800200dc02d869f01520bfc1a380850002016c01880bd018e11b44b484190eda1de40648c1d182e017426e810a8193533c06440a9817a43ec4538bb6806f00040548037060a016c018869f068e2724064cbe1143102a605e80e1006e0c14042c00100b602746a3869f01922fd201bc001013a016c05e869f015200dc07080cd05fe0d1c5fa8be11a8d00de01b808500b600c44e4955717c10336000809d08f6500401880bd19a655bc40f40a9817a02740e883250062266a042c05b0062286201bc00108f6016c01880bd013a02a40668103006e021425584af1ace284c69f94911b0d033602d85c0806f000405e847b013a07445cb823b15f600dc8f88ac8806f02f404e80368153016c05e849103aa1704042c0010206078c7cb405b800200c405e809d28ce3d542d3823500b611eca008d3b142236248408a4080b7000402d8f550b4e519c054809d09f2500411a80bd010a358c061d0811461021611a80bd23e202140ea8c128153000404e84f9280208d47aa85a728ce02f46a68d410ce6033202dc0011eaa169ca33809d00b6500401880bd046a030c33980a91a8203360ea95610a9502a600086730152027411a805b280202f4063846d01c228540ea82552102266c23883d50bd61ddc39b94dd0c15030e01880bd013a35340708a1e8153027405e8a0701c234a204bc49b0305017631e863f1acd00ce8408f26806300cc2058030806711ec0004031800200c404e803306fa157c08180f280670004183869f069e00c48d083490286031c603805d0066042486d816680bb00047aa810313ad00ce0008c0720be2ab4019918522fa1fe43b04033879238bc7418dd31bfe069c0198177015100c60008031060e1a7c1a7834900ba091c121816302ca043c0c7891320ee076a02ec00100620c1c34f834f054601741a4809d01aa025c07b82492642030c0af80cd06fa485c498905d15e9033600083070d3e0d3c01882490186088c20582a300ba0d241408c0702060334556905f238103de0188307231d025e0b88167021e050454e40318002027404b837d060e1a7c1a791b522620d24865814308f61bac603905f079200c204bc09701e70004183869f069e0d2414082a728ce027483f927101aa478c90b85cf13e9025e000946700020c1c34f834f226246d404b40319d1a390471781a71ba605ec01840cd980e03341c38af481ab0004008869f060e0d240768e6b021d03368c288f5180d030e000869f045902f606180bd19622db2061cb8700020b6c061946708f6102c5c9815b1fba42fc7f083911741030e000847b17260b6c04e837d0186056c2058fdc8187027447b8b8a817b02745bd40b5892223ca059c175174102761738000813706ac04d809d015b04b4710409d875e0b8204dceb9075e3a8a04bc39d180d022607293da810704c4a69404f8002013c49c407b800219242de8a2b28ea53c203cc1fd03f6027c87040758002431486a827312ad019e26e8d6680c73a4474981251d2d010e20680c2807f3a1447f926500f100f600084e30815005e342801709a200e62058060805f00040f180c7054a279453582871c7d005e01c84d509a2102c017801708461114223803c805f0004342866d0c32186c30b802f01a900f61ab907101424abc088402f80021a2c3478039018e4a3426a803d005e005c2278116807b1a2c30e8425084611145878568807300042d3849509a2031c01c866f007e326c00080c7191e125426884d908ea0004063840b007a407a01fc001092a134433784d5018e010c20582a5007e2ed4031901f1f8a11d4535406389b650f2021c4d1172613443428001046a362458b8c0d163e1ae4104403f846a27c45b68be708262bda01ecbb518fd00e6000849509aa134406380390bc242ec40c8adb0bbe4f34578899509b611d42824039800214ec0f180c70b4e125433a84d1096a00e49b7840b054a30e42a587171f1500e6000849509a219bc29d81e309aa031c2d38675096a102c097854b17261c5c9bf4017802e00bc01c9175005e113c01c803f1e52023401e8110807f0004017868b0d1e113c01c80c704ce0444886803da276041201cc0010d161a3c00b802f018e4a3422783790072186c96c8293057e034408840398d0a00bc268840b00c2000432e86da805f4894205800108a21a1401780010072192432e83571ea60e7201cc357007207140f5403988a20d5c556905f0d16187c2e9401780021bfc268868f0d160054063803d08aa00fc01c8017056a0994838827d225d00f637f84d10816000437f8043007a0ad4227837b092a135426884b50d0a004406380610b4e443452d815109de253450f89b30cea) (q (ReplayFast.packedGroup 6 0xd5c00b80ef08a2417c310800f035e19bc05090210159000e7448ded02160d5c027800305d6018410881070266039c076814d199e064c13c414d82860d5c16f8303019e057c0a68e051b4e38820a6d1851d6e3ae422f8e0482674e141cd40038216000c0f88133201e3fc412b9417051104ce0f88e95000f095c84081968007013c030810b06ae17042c2858b02663a7c0a681f50006001c6a041f5a10232c468c8d0b17ca2da497889ee829b07e48408cb103e904ce0278303019e126c1c685d282170df402782eb1bda01041b68e8928020184108855504d242fc08580cf02be126c94a814d242e19bc0fd82af05f6000c0998e5e85f72e943bb873705f6505c1c58f610926429a17dc2c31725042e181810b05f623f4a0b8d5e85f707c480a802d1ff9042e0018d4c809f37b474486830306085c11a804f0216044c1388b9d0481042e11a86831d12060c10b804f1d7612446c48d4100ef505c75b404f82263aec248804f13a62e6c0858c1315ca07aa018c03100ed00fe018803e825f00c409740cb8062455a000c0cb000103ee01880fa85430a84000425f8062097a17cc03106a5021e018808685ef00c41c9402d806200b2178c7f3000104de09b800084e709cc00042ef80620cd2176c03114d50bae58f800085d300c461c42e79bce0002171ccb300010b862b3800085bb00c43ed42db8062424216cc03128c50b3e57f8000859729bc00042c9806228a215fc03115f90af65af8000857700c48aa42b580622972159c03114b50aae018941e855300c453142a78062291a152c03122190a8e2728000853300c4932429594560002149c03105c50a3e018928c851300c4442428780620ca2141c0311e690a06a44800084fb51fc000427b806226e2138c7830001099624c8000832f00c40cb426380622af2130c0310fad095e0188a6484ab120c000425180620fa2127d06f00010936018946e849700c4910424980625062123d1f300010916998800084874b9c00042419272000211ed315000108ee01882ca846748ac000422fa42a0002116c031234d089633880008447416c000421f80620c2a10ec48d0001086e3348000842f198c00042158d3a0002108c65d0001082632d8000840b196400042038c9200020fcc031190d07de0188c7e83eb00c463d41f3806227720f8c031064507ae0188ca083cb00c415541dd80620c820edc031169907260188b4a836f00c465241b38b7a00020d8c031165106ae0188bc6835300c45e541a780620a920d2c6670001068e3358000833b19b4000419580622b7a0c8c0311935063e0188caa8317198400041838cca00020bfc487000105ce0188c2c82cf00c458c416580620a940f18f8a82c7058438f8d6c82c3138426c8d9282b74ecc0004003800634ec00093b30283031c4ff41018ce60dd439c862b062e11f423240038062000c27c9401190e2fd418b88cb1a51000e0018100813b031c4fd40038062321c5fa8003013a253c6a0409d8062321c18b823515ca13f404e413b818e26fa080c031000204040ad813b028218a427c94010ce650c40b08b29191e137447d84190a0617ac3c987950ede1df421c94c708d60e2416487ab0aea2d34973908116950586a16815b820213e4a008b7b033a2e1a0a9c031191d05062378031169104f60188e6882032e4c59a80010202123434e8b1f027a4ecc09a86290c82269c4cc95450fc104065d08031169e08d400093b3026a04f459a8b6d0ce607a408081410b5a2e6a0a0c9351735040601885e50a5604047d4832328de055415489811f3d04f659a8317003104ee0188c87062e2cba09ac0c7135104b600b800f02c20c7a060c0010cb6155409f408b846a00c4000940108da364c696840b1a9a35b46558ba701160d9c20c8a1f113a1ddc3b787370f26140c26c849b025a36f47ee926d06fa06d4a5b8661018104b60008665183a4f3ca9b8b27296e367208dc66f003d045e6c984751ad901c6038801e81ff12ac6d040718002121c03840f3802e0c041184071802e002200fc03100e203cc07f813b003d040e0148102821712446ce401f892a003c03880f301fe02cc18f845101d24ebc00f4103a5b20874a2e40ff8002122c24a800f00be0e8c07cc0010062125400786ff26fa07742de9377043e53dc2e78e5081e700c40008495001e30e4152848b063e11440068001091639c408380f2801b45fc00640f39cfa39dc6fe84611ad902ce245800080e30004007942e80db00c40f1879718720a946db402f802e42fca574023872235b200ac015174d00660188b4e802b000400a8b93135a00bc02e8717170e137423a83a9296617ac186880715ce052c0384015800200bc24384d101e6005407b85cf0806103c8374015800200bc05984d1090e00a401180150032108c7788451275e0db403640f78002121c07b85c129124eb436940f7800200c426888650bca539498a83691a724ddc113830a80a7132402940f380021344243869d0a3501b60188999005e01745c38b3501e62d345b5899717320c5c31387e117da135c03640f393322e6c339852516da13248dc40c98062323c9cd8b30805f00bc06480010b7a19242ee893918de2cea064c001005e19242de848300e3122c064402f80022664324848b002e032434e80cd2a123bbc99b80d522761c1c6268a6f072e) (ReplayFast.packedGroup 6 0xa1452b82030546067434186871f060202046c08d1d15008e745802301ee0ad474440f78172080c0ce8215022d008e01180f58406067406ec21501d1008e6d080dd01ea028c0fd802901ee0e7c0118fc081ef03d40fd828d26ee0ba207ac1fd01b903a607480ed881603ae05c8e8881d33a2c11a80e904460a8c05b804f08121d8489a40e988163a22047c08f146a02da072c191049207da06ec23517c2307206cc4d709c2123c03b40d79b26505c6a640bb83220c5c60640b9816e023c85f8e84816f3a2c1d68e82811f0e9c745408d9d0a04947414061a0be46141d84031976a02ea010c21500c1006e74a8e97074e3a4a001c0910052004c001839f0062005c00d85e5025a0e0400487288037006c11380130042009488f8003011e443a020ce75008204da03bc2150a3500f601280210026447c11385d4806300c400185c1003602440148003073e023401280210026478c94a8357016e022401e85690d16102c03b8763012a04c203bd2950026008401291e3007a15a43458003003600c40488029073e0d5c044840b0a361a3403b8013005208d41268d3d249a06fc13b8211193900f6001801b00624a540488029073e0d5c044855d007a035c12680290026008400d92d9037200940468cdd0a3600c417e892d0172036206bc003252a0244014839f0e51033e314862b026902e610892928113085420540778036008400981a7049a040a027c3a71d0900c60018091011e17dc01486d3252a005c089840b042a146c089840b042a0bc407b401b8006006c048808f0bee044c05c90c900520e7c0468025020a07f4027803109ea15bc153802d1609013e00d800300523134369401b80360234048802900060e7c01280310112041427a811101d6013c06d807709fe0002044c01b081600c60018091011e17dc01482150062005c28d953d01ed00c6048802900060e7c044808d011e0774048802900060e7c05c8b7d252a018c153825704c602ec6588e75052e0bbc01840bb85ee0a0c5f540a5900e2e9a044d29506ad006e2e08003849a000c34680290042004c00d92d9044e0bd200dc089036600a400983810406000c341819d0d16024438c83570816146c00d80d708e600940098cbb05b6035407a401b811206cc014801307021c641ab80b70172093403180030d16080c07280dd01b2114400382a704ba39d462380bb065e0982001c091005241c400180890366023400d895706de005c99b81108037000c044820301220234047802500260d5c05c80b700362814343868f06120c040ce92af0272077416d806301ea003c128827b012a3b1c0b08a8308ea0a2200dc357016e02e400180890366023c126806300360a9c0cb826303a602940f180bb86861e6c0928e44814b0a1486280be8037093431081b30042009400983d7011e00a40f180a5048a0a1414382fd00361a1c347892d0a36102a052c58d033101060928e768003169c0004015802a376c0a38e22802b04ac0a380a4801700544d94003811206cc010802500260f5c1018091011a023c01480e500fe037406c92d920e2041412380cf2326067416d80db017608b40d382bb06ae0a84001825f0b9213d4020815d02c6002a05dc24d01ce0cfc16580ba81cf0b7403189e5054d033e34382170196069c29f40898042009400983d7040600a404486210406086c343808d0d06033c073824b049a0854010802500260f5c048808f005241c427a93db255e373413882850196044407a836f001e0b7409781611c99039e010802500260f5c1018091011a023c01483cf20e24f6c2cd82852325033e310820304361a1c3418021004a004c1eb8091011a023c01480cf20e24f6c2cd828523260a1c1a640cf8c42086c3438685012205ac0b680b703da41c41ab40ad9a5a364a027ceb900833ab41d38ebe80570a9c74040039d1237b40868003042a056c28f94ff270a3d8c8be8356800708d46f68e89021a013c03085a7042201dc5c9800306da010401585dd01ce156c1b7913b015a0be408a82af05861ccc3d194e11b1100ae6f6800300ee3a24086804f00c208d401581b30266005c056812303e20a2474a40ad972e05945ba819080573a246f6810d015a000c0208077009e018410881070216170400b80ef01d211242aa8379019e07b4015866f01d6254c96c40eb83e20a2422d8d5e8057005c02f802b25b203e410f40ada17e000e7448ded021a000c6f68e89021a013c0308e9f015a01dc69d94011d1237b4086804f00c2039c0d985dd172642046048daf26e501de03b80eb282603b2099ce891bda0434027806103660df2075c0ed1d1237b4086804f00c202b474482111bda11240758e491bda112423a81531d12084411a81331c6a39ec100832f1cbe05e474a41339bda112423a815301de3a241088107052206ec7028e350a02066c4e089ab114e0b348b840ed9d1237b40868eb681d7157c0c340779d1237b4086807681cf08d47448ded0d1a1a0c030821101d603b41b680e706ae2e4c75b8e5f005e505c5bc81e9165d03ae0fd81c101d6070c0f6835681db1a0c03092011d3d039e744868300c20b94108868d0bba0db41ab802f01d650040738daf26e62fd2075c1ff03fa4ef40e082f5014609e2073ccb121023adc72f8e49282e074407585e915e5000e6f6804f00c2000c056ce890422)))) (q (q (ReplayFast.packedGroup 6 0x1a610b800680ab0844003404d840a001a023c1a5000d010e0c18006807f126c11c403185d20bb431f84dd006211bc372403183f2008c58140278a4a009c0e781d9015e00c40eb82b10c8200fc024804b05ae1cfc3d685ab0b0100fe05781ad004d00c60bd82b10c8218ac33983ef09be4c443f387e90e5e1eec39e88a7240a107c37d81a0804f149418b82b10c8218aca19898916863d2487e8485039e075c0ec87e703de05dc057872f114e107c14e4005861e50cc83c865f271605ec02380048043134425e82150cea08d4248802117fe30748fc85dd024602a45db4021846a134410a95371c4e01c2004c0b3002e093c1ca8009081e003c02f80031a71002e05982350016477400786752a7a00840d481950322006425b82ab14bd0086005953d046a009c0108b17181a2e4c0e8938b1b2500860058235004e02cc8ee800f00422b2c58684d911e22c9a010c00b046a009c05991dd001e00840188b8709b223c45d34031801608d401380210166477400784b70cea074452f938b0369008627c80b30016477400781a717fe136433784751f91002e11a8031001618ac0e88021007e008c02181d10c224e2c0cd8a1e807f002c31581a903e6063c9e784c30ce6422c15587b8804308d40058031007e06a49e787330ed205a43d18191042a07cc0e880b3002e069c36c81f705560354264806906da08fc1ee80b5041e101c0f580210abe02fa01fc2350062002c0e8862b007e010e4e48c1d00aa2f9a01fc031004608d400581d1279e4e2c3998a1f02d2369468f4031846a266c5868acb156e06540598017164e2b9491884d700ee2c5a013c023004e54f458b40278166477400782a900462b2c5fe84d915ca2c9a012c023004a2c5c10e8acb15ca0364154402580462b2c57284dd0551008e14b8234802308e475440078062001c0088087004a170404080230dda301a011c023002200942e08081041200c4003821d081a4abc08280d100fe155c29f40258062008c0088087000e087401f82348023001c1018025230200c40118203004a068c34290db000e01ec10e80b3011a02443d9810501420042012c0230062087486d80250f660414050840d004e301c82f907106ca2bd42524027804600c40128105054a02cc0038a3f0a7d0096101803101a2034c298807e800f00c4003828b0475001e011821d016600c403c8203000e161c2c98025255e027c2068075180d0096071807f013e2e42003c0790406008c0188109043a436c0d18685000e1ecc082804301423324008d05f22da026c25440078062008c03c820303461a1c05980250022009c06880d3009a01fc29491531d06001c740407980f200c2048d05f004e0344069915322fa12940e2809a811b00c4011810920a2009c021408787360e7401380a102090206011821d00620a941598299020a4abc1ce80d11992301c104833680bb0e7404880a1068100de0f58a151826358c9188d9c80671a1c3418285010209fc88180ca806301740188087046a00dc14a8529036600cc03d86830ac6028c146916d048500de01180b31a7650045c9846d181a362401b8d5e80bb08d401880870816017401180b31d122ed4a00802308da33fc5f3871719ea00dc68a82950a5206cc01986830aca158c146916b0485017601180b3280211b403d840b1d122ed467f8be71a2a1c5c67a8037a102515ca9b403384e6431403d40318066021c2058e89006e39549de80ab1d0200c41444037806e013e11a8d1b03d22f9a01bcbb5145a08d2019c023016600cc01b8203052a14a43418269021d00de0278087006608d40878023270a0e6c01f820900ba030409f8c070aa60a6401b405d8d92384464e8299180d013e0fd8229021d00de01188ff193a08243684033810e500404694c5046a013c01981f9026a031c04e880913fa28045338673018900ce011846d006e0ac402e91f10066037202ecd6700ba12ac0618d6480bb054c0a28d66806f008c2368b93016e017405c908108821db43bb90370ef21d6c01b80c9135500de011846d2786137401b81da817326bc0e49231170902de5d18b89173e07a4322839112d21ea455a404f846a500409d84af016e2e4c598899f0362066c492804e816f030c609408f8336112a046c235004602340c5808f026a2e6c84084911fbe454c708810e811f021c0478491298a02da047d401004611b404e85bf017203746ce8d6303d648c4609408d8406021ca00802308da068c2d3808d046a023c05b809d01ba358c8f88c1281bb30249b38d5a8173280c4e391f1141d02dea0080c30281023611a8087011a023e5c98b87003226cc59a9231174d02363238023010e50042368141210203841ea89c915d21dda043c21d0045013e09d8235167230544e680c2805749844a140238056008c074402b8056069a011c08f0056069c02780231ce202341c880870469023601582ec804700ac04681a7009e1b0401182ed1f81008e046804f0d823f9406c8022811f023428582e2811b00ac0758203033a069c06e402b809e02e474482b5009e02e474486c1011a03b410a808f0b8211dc9a8855f240203dc64e8267060207c4015408f844a03b2027c203033a085407a82b305323a2404780b722da013a07bc0f7050a03e40818203054606744679526820707ec9e5937681f30a94159912a81ef) (ReplayFast.packedGroup 6 0x80c08980330002086c101802f002e1864228800709f207c41df80df0006094401684752031000e13690028003002400384f9000207c4001866f0821000e00384f903e20034205801a8003002402a8017000e13e412884750042003c02f831f001a0604077936d04f6000c71e801f077e127c00a8000803f001c75f84dd003d0086003825109b213e4337800704a211d475f400980aa005c00384f903e21144310800f0cde0024128847509b23afa004cf6d046e018a003c033006a0a24268817f00ee135c052800701b6010c00484512a7a105c007827b198200ec175800b032e00840b9403b806a0a240668043006605fc268800700ee00ec038800908a2003c04a809f045a03c404990292a7a07c40fe80e705ca08f410f852f0b81010e01a8289019a05fc2688077007600cc10d86190406489437f802d01be3dd4a9e90f304f6127c77e81471ebd00d60f88043006a13440bf80770076018c06f80091d31001e0bf84d100ee0a0435f8cbb000d010e06680359abe00d420581f109a205fc03b803b0086037c027800980aa06040198008809f05fc1408ff900e21082021c17f09a207c403b803b02fe018a01dc17f072e45f42119224806b03345c980cd18aa07c421688bb009e02cc029804300c2047408f81211b26138401d90011ee23ffc3f3872f11da29c401a86d51edd01867ac8f5b2996138422e845f0e8e423c6074043802e033408c90db0086116c06d86d708a640ec050907080a703341d5831f0232036c021404f8cde135c08d863f214a1f9c3978a7101b601ea026c2ef0351010e7b6840480671a1c3428069009a1a0c021800b051e0184027853300a600cc73793da80c3022403480430225014e341868700160a3c3428069009a010c027853300661682027c0690d06398ca4f82bc809308d46b1804183aa197c18b80252a6e0754572872d061e4e2c1f7873902f609bc168403d97ea02c45ff4027a6ee179c1808221007a2b9a012c5eb0ada009c012815722f1009611a80410396009c01280490352380c59a81d115962a2c0f88bb70622014a024c041039600942b685eb009206ac14f9377010207ec0f88acf00a5012602081cb004a075414f856d0bd64ddc04081fb03e202940294041809217ac2b68025004e169c0d482350b82155c2af94e5041e04f40dc804f0082077c02ec29715950126013856d0b82380c02440539d2615ec72b40499c7615ec7234027809200942f5802729ca179429587d1041e071c2b2804f83962cd40f08bbb0b21009e11a804f0b5a009a027c0251825009e01380250ce62fd4025c93517cd009e005802517fe22dc11a856d0ce617ac9bb85e703f612ac02e83911f6602cc00b8027074611d46098c0d2a7a2724029804e809300940d44027805e4062012c027004a0062013c0250ada0c5c0138023046a0ce40ba83310eae1c341064027804a17ac0138317156e4ddc0258b9b009208d2025c5e7062e15b429d8235067207ec2d68fab02ce07c4180898e804f00942f58027046a0c5c5cd8049a9ca14ac55b820f23ae2d048a79289029100f60b38d76804f14ec8bc40258bda17bc31e86730c560ac40128525007a009c2d38061062e012c02481e900e9018601280610dde08d2030c027008e00941588417011a07e400b845308a2036c1b692a5215208d2013c025004e15c42bd807900fe19f425a80870122105c2b6815300c20db478587a70e6e229c06d80b308a5018620e84172632115c3968071206e01847a082cd08c61ed2043c4b50cfa1494158862b0c7a19cc2db87bb0f3a1cb43bd836d114e036c21b81f9077211640a9846d10bd01fe03c803d0bd6021c03c82b10c7a01fc39d87e705aa054c04d84632149026e03c802500fe1f9c31e82b10e76054c292862b0ce616dc74d872d114e0b0406d809b0a8e1ee204dc6730f6a1f74270860d00f607e204cc8d726b501fe01280790c7a0ac4339862b0a4a1eec39788a701b602440a9841d00f702cc18f4079804e07a4024803d004a1494158862b0bda17bc31e8673062e01d603c920500fe01ec3aa87bb08c601d2013c03d004a0ac431585ed0bde19cc04c83172106012c5d480a70e761cf42d6872f0eae4d6c1988545029e009a04cc0250b5600f429282b10c7a17ac0a983910b021ebc35d808705a502460fc808d8832054a043c30d032a2b9c177403d804a4d742f081d70e661e8c2d59234804b021c0f5802501321ccc387803d0b4e08d40f481d1041500f604385eb0bca0094a72820f01321cb4877814902e600f4295822b28421f42043c317004a0ac413a4025856217b42f7856d0bd608d40f48087062e2b9412c80a70e761cf40bd872f0e8a1d5c9ad83310396073414d8025059202344ac809118b102362f58080804b0c5c0128a8b03e20232048c71302910236aab8e56810f15b40f5819529ca055410782ef02e645ec944847c81030ab457391d704420b6430f8dd080f70ccc03d833080ff121403d88f080eb0ac40a983170bda17bc31e807500fe16b42b882d3105201e203fc1530c7a17bc2f6831700ea3344025407b82ee06f203cc6bb0e7a1fbc3ab90a506661a5c198404b8a4a0ac418b863d014e0b4c5a1817b0e761cfc39e872f0f5a1d5ca9b85810662012c0de40758a4a0ac49ae82530e5a15c49a3400785b6001a038c107000d)) (q (ReplayFast.packedGroup 6 0x8d400682b1062e01ba00cc00119e9004e000801303f2006411a85ad00122fd200cc013002d00560348002802708d42d68013183a19cc0254013800a08d429285ad03aa026437781e903aa16b4158842f220d00160028234801300940f48317002500165d38005156e000c00481b300322cd400a8ba0800b000c002800880274c4475087e90c1247b2002c1b302aa0012004cb9b0012004c0d3853b03c600645fe8003008e00aca3b8f8c80272e9c00d800116f6000c84080190ce6169c29d899916da13142f3801300b22d0200dc00116f62e9c33980030b4e189c29d801b014a42044cc8b6d098a2d5200dc00116f619cc00185a700362e8449a8b6c803700045bd86732102000c03483010b4e08c41108531096a097c0e583d120cd004e2f5802529ba2e82004c00116f500165d380a517422cd419c8b41004a0adc750400380362cd400e8019062e000c002801f17260b9c00482030025007e00d8b870002006c59a801d00320c5c5bd8003000a067c5b6401b8002000c0028235003a006c0fc804117e9006e00d8003000a0074339801f181a0b9c10180130096305a00fc003000a08d400e86730082064417381530406106449d81b6803700740018005046a19cc00d804102a61064237927d03ed006e0018005003a2ffcaaf80b08007000411a80030396007400d80212802007c011814b00b60aac9c5907906da50cc15484670061008e00080212802006c4de80030396007433987b921164d6c00c8bfd153d008600181e30bca000400181e305ce185c85e85630aca0dfa00fc01b046a000c0e5801d017606445c98b751061006e0008b350006072c0d4801d1596008c5ee8bb717ea08d4339956717ce1d7c02b84c513921cdc18182c1055e05f2002c003039600740028b350352304c00d8c170c7a009497f8155176d00160008003039600740108143004e2e6c0f589591a2a35049ad938b20f20c3ca198005098a1cd4397801f09fa1dd4a664027846a000c00e801b004e00645d08339062e009492f8ea10fd218243d081751c25009e001801b005100860018021004e080c173801b0006072c00e81eb057e0c3a013c003039600849ad872d0e72009c0f58029846a000c0e5935b0e5a1ce401381b708fa05540074027856208d400181cb003a0c5c32f938b20f20c3ca19825907de09bc14d817705710086000801d000600645cd831700362e8419c80251d420adc3298b40803700040ef85e9048245ac13840038036000a009c2350b5a14ec00e84af174201040db40038002004c00182350042080c01382e1059e069ca3a929521ae081a013c02104060b9c11a801d1736304c0f589d315c9008611a8013003a1f445cd8c131b2e0ac4012806e8027004c00d87d103d5006e00184910469004e009853b003a0c5cab580010006007418b80130a7612bc10182e7007a02ea009c01d062e0082004c2e7040600743198ba1067200943f5857e800708d400d800f00360c343e8800905ce186c101821d004e45dca2e82f30432000c00988150d520792009c001043a063400984a307ea0ffc0a891530749004e1738203043a0854763848f00d6004a001c15b0466020c0948002804f1f4400482e7040608740d38013800220540fd801300520e14369401b801208d474c82e70406059c20a8a7e8013002400d80218fa2304a00dc00100122cd411a9401003a19ccaaf91f8801300040048143003608d4a00801d0ce619043e88021062e009c5bd8b9b16da0ddc0934027803a08d457284dd00910086000823528020074339801903d6002c8fc401b846a00745c98c0d032200140ea87d11b110026000801d001234ec5c98c0d03222844070801a801300840138001028208d400e8009005a281c35689c8805b0074047939b17fd009e0008021019e500400e86730eaa1cbc3c087d1046a00dca9b956a8043007459a8019136648c45c3401d974e000460e801d0cea19e433b86030cf600846a68c6303120db403e8b59143e036c0224021804e00840c74027803a19e460e823505ce080c6ce8a671b410086000801d00da19dc33c8675183a08d46a68d931b3a318ca9b8a670bce088401387350e5e36843798755052617d4016862107f6079450f8df5012d007600080212802007460e82351b3a07541099394805b0004a00819b0fa6038419981590522003c03289d4804300046a682e70406007460e82351ada36846ce8419127500760008c1d004200b42f48033042a0b9c1178617039609f4a7e80bd06da4d6c39a87751ada287c263801c806708d4016803301fe00040168d9326fa00cc0fd80211a9a307411a8d6d08de3ee40f48da0806717a4167827104820d6c15e402d8002307411a802d046a2c9c0e881b51a3e000460e935b0e6e015c05e402f831e36845a98b26805b50040da8a5f164d0086000821d0115007e057831705621cec3f3920521064c444c4817704d60fbc29c86990a9d006e18b88a70e5a1cbc81b87390eaa4c444c4920506620ccc01283ef04de0614168401780023532007c00f009900560128ab2801f4c1c412400d80022fd2005c1f70bbe07aa004c0010282054c00c81a9292207ca003c1410003001c00482550c3600cc00082f101f6002a004c007006602cc01c4007808e002c000803301e5000e1fa8ec6800302cc01980010436) (q (ReplayFast.packedGroup 5 0x6cc00381b7001e368460b8ae509ae08cc50c80e1299e1cd400e8775091e03f468d40078002000c0d98009182e000400181b30012001c6c68001000606cc00481b70002000c0d98005046a00240338ae4800f000400181b300123682000c007000219cc33a801500d9000611a800700160014000800d1b3a304c572810109ae08cc6c484db09360042006c003046a011c0058005096a004c03b84d718262b946ce4001800608d402385a70002001c002800b2102075441f87e7001a19f425a80130aa2006c03b87a703c6069c26b87372a6e0b041638c1d0bfe10cc7b390a4801b00140058003046a169c8fc85df042601045f34001802e00840018047000a08d4003800b0002134c03b84d715ca0032000c1d50002014400c4015802a00fa008c0150021007600a8e268037005411c4001800234ea009c0012801003e0008d46800f0004003809d000a304c00788fd1ac5003e0008a15013a533c39a877501c2131c378843a800f000c2d38005001608d4003908114c227240208a1e8017000400a81eb03f20014840800f0006002c0fb85a7008e08d426281d514820b140f3838f03e6036c0b987a709a606a418187370a420e549ae8171081e01cc0ca400f80020df40f581f9210200040fc800303220394205941704c90026009800903d6000400d800f061200240fc82350ada000c2f4804707a606a40f4827d01ca102c0118190801f007411a801b001e0014004856d02aa00040f4864503f207cc177816e803b004c00481ea801f06a4004c00f000a006c11a801f003a002450f400f8002001400d8235003e00740048003008e17a42b6830907a6003c0f4827d081602b406b8fb48047505c7da400f803600740028235003e3074004c0030b4e17a42b6863d004a0024011830907a6055400781f1176e28dc97f82011cad008e00185a700122722010c0011a81007e0a18005046a006c2b6801d0bd2007c12d8c1d004a003c3818bb6803f00042f48143018e03842b6864503d22a4412d800e803b007400980030b4e08d40048c12803b004c6ce401b846a006c00f81f3003a000c2d3800516a6007c00d89c8803f0004002801d03a2031c07082c70e6605a438780030b4e007c14b90231b4a2f9a00fc001000a007406381d101c2000c2d381a9056207a4883401d832a2b2c00280030b4e15b4004802e8037006c11a8005183a000c2d3856d005d006e11a801f003a0174002801d010a0094002801f146e007400d94e9159619cc983830317ce559c569817d21164f8200fc1a9003b00140f480030b4e00740e88fbb279d00760028025056207a4a5e819480370004012800503f2) (ReplayFast.packedGroup 0 0x5001200040018235008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32629 : (runProg 6 (evenMask 217) (s32629,get4 s32629 0) p32629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32629 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4071,Z7791,(R u1 Z4 1)⟩,⟨Z971,(R Z5020 u127 127),Z971,Z971⟩,⟨(R u71 Z2022 71),(R (R Z5479 u91 91) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2942 57),(R (R Z6756 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4279 u90 90) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,(R (R Z5607 u102 102) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3200 126),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4511 u100 100) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1535 126),Z5272,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2472,(R (R Z5723 u102 102) u107 107),Z2472,Z2472⟩,⟨Z3489,Z7028,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R Z4911 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5382 u90 90) u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2637,(R Z5831 u127 127),Z2637,Z2637⟩,⟨Z3727,Z7492,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4131 u84 84) u91 91),Z7844,(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R (R Z5057 u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2115 121),(R Z5509 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R (R Z6774 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4334 u91 91) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R (R Z5182 u84 84) u127 127),Z1210,Z1210⟩,⟨Z2330,(R (R Z5640 u56 56) u120 120),Z2330,Z2330⟩,⟨(R u126 Z3306 126),(R (R Z6859 u4 4) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z618,Z4565,Z618,Z618⟩,⟨(R Z1600 u91 91),(R (R Z5304 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2506 u80 80),(R (R Z5752 u102 102) u127 127),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3533,Z7161,Z3533,Z3533⟩⟩,⟨⟨(R Z780 u12 12),(R Z4938 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1819,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1819,Z1819⟩,⟨Z2663,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2663,Z2663⟩,⟨Z3778,(R Z7588 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2162,Z5545,Z2162,Z2162⟩,⟨(R u57 Z3031 57),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4383,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5210 u91 91) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z5664 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,(R (R Z6879 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z651,Z4627,Z651,Z651⟩,⟨Z1643,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1643,Z1643⟩,⟨Z2564,(R (R Z5776 u56 56) u120 120),Z2564,Z2564⟩,⟨Z3579,Z7276,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4957 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1911 117),(R Z5433 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6673,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3854,(R Z7690 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4236,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1125,Z1125⟩,⟨Z2198,(R (R Z5584 u56 56) u120 120),Z2198,Z2198⟩,⟨Z3114,(R (R Z6814 u4 4) u68 68),Z3114,Z3114⟩⟩,⟨⟨Z459,(R Z4467 u127 127),Z459,Z459⟩,⟨Z1461,(R Z5246 u127 127),Z1461,Z1461⟩,⟨Z2413,(R Z5691 u100 100),Z2413,Z2413⟩,⟨Z3428,(R (R Z6936 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z686,Z4704,Z686,Z686⟩,⟨(R u65 Z1695 65),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,(R Z5800 u107 107),Z2605,Z2605⟩,⟨Z3656,Z7388,Z3656,Z3656⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4991 u100 100) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5456 u91 91) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),(R (R Z6732 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3879,(R Z7749 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4081,Z7798,(R u1 Z15 1)⟩,⟨(R Z992 u28 28),Z5029,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2041,(R Z5488 u91 91),Z2041,Z2041⟩,⟨(R u57 Z2946 57),(R (R Z6761 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4289 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5156 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2281 76),Z5615,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3205 126),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4523 u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1546 126),(R Z5279 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2481,(R (R Z5731 u102 102) u127 127),Z2481,Z2481⟩,⟨Z3503,Z7056,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),(R Z4915 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1765,Z1765⟩,⟨Z2644,(R (R Z5840 u56 56) u120 120),Z2644,Z2644⟩,⟨Z3739,Z7515,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4153 u84 84) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,(R Z5063 u84 84),Z1070,Z1070⟩,⟨(R u121 Z2128 121),Z5515,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z6779 u4 4) u68 68) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4342 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R (R Z5192 u84 84) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2339,(R (R Z5650 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3319,(R (R Z6864 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z628,(R Z4587 u127 127),Z628,Z628⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5314 u90 90) u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z7179,Z3547,Z3547⟩⟩,⟨⟨Z811,(R Z4942 u90 90),Z811,Z811⟩,⟨Z1824,(R (R Z5419 u91 91) u100 100),Z1824,Z1824⟩,⟨Z2668,(R (R Z6002 u4 4) u68 68),Z2668,Z2668⟩,⟨Z3784,Z7600,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4186 u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R (R Z5089 u84 84) u91 91),Z1106,Z1106⟩,⟨Z2171,(R Z5553 u107 107),Z2171,Z2171⟩,⟨(R u121 Z3046 121),(R (R Z6801 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,(R Z5216 u91 91),Z1353,Z1353⟩,⟨(R u62 Z2368 62),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4647 u127 127),Z657,Z657⟩,⟨(R Z1655 u80 80),(R (R Z5343 u90 90) u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2581,(R Z5782 u127 127),Z2581,Z2581⟩,⟨Z3594,(R Z7298 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z859,(R (R (R Z4963 u56 56) u91 91) u120 120),Z859,Z859⟩,⟨Z1928,(R Z5438 u91 91),Z1928,Z1928⟩,⟨(R u117 Z2748 117),(R (R (R Z6716 u4 4) u68 68) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3861,Z7727,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4255 u90 90) u91 91),Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5125 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R Z5588 u100 100),Z2210,Z2210⟩,⟨Z3118,(R (R Z6821 u4 4) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4478 u100 100) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5255 u56 56) u100 100) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2429,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2429,Z2429⟩,⟨Z3446,Z6978,Z3446,Z3446⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4722 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5367 u90 90) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R (R Z5810 u107 107) u127 127),Z2611,Z2611⟩,⟨Z3675,(R Z7408 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z926,(R (R Z5003 u102 102) u107 107),Z926,Z926⟩,⟨(R u7 Z1993 7),(R (R Z5462 u91 91) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),(R (R Z6740 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,(R Z7760 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4095,Z7810,(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5039 u56 56) u120 120),Z1044,Z1044⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5494 u91 91),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z2951 121),(R (R Z6766 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨Z2295,Z5626,Z2295,Z2295⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z6848 u4 4) u68 68),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4531 u102 102),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1557,(R (R Z5289 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2488,(R (R Z5737 u102 102) u127 127),Z2488,Z2488⟩,⟨Z3517,Z7066,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),(R Z4921 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z5397 u90 90),Z1773,Z1773⟩,⟨Z2648,(R (R Z5850 u56 56) u120 120),Z2648,Z2648⟩,⟨Z3758,(R Z7522 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4162 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨Z2147,(R Z5527 u100 100),Z2147,Z2147⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6785 u4 4) u68 68) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4352 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z5198 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2346 u125 125),(R (R (R Z5654 u100 100) u102 102) u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3323,(R (R Z6869 u4 4) u68 68),Z3323,Z3323⟩⟩,⟨⟨Z635,(R Z4602 u107 107),Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5765 u56 56) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3566,Z7216,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R Z4947 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R Z5424 u91 91),Z1832,Z1832⟩,⟨Z2675,(R (R Z6014 u4 4) u68 68),Z2675,Z2675⟩,⟨Z3823,Z7614,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4203,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1113,Z1113⟩,⟨Z2183,(R Z5565 u127 127),Z2183,Z2183⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6806 u4 4) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4422 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),(R Z5224 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2386 126),(R (R Z5673 u100 100) u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z6919,Z3390,Z3390⟩⟩,⟨⟨Z667,(R (R Z4663 u56 56) u120 120),Z667,Z667⟩,⟨(R u1 Z1663 1),(R (R (R Z5352 u90 90) u100 100) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2586,(R Z5789 u107 107),Z2586,Z2586⟩,⟨Z3613,Z7309,Z3613,Z3613⟩⟩,⟨⟨Z875,Z4973,Z875,Z875⟩,⟨Z1937,(R (R (R Z5443 u91 91) u100 100) u102 102),Z1937,Z1937⟩,⟨(R u117 Z2761 117),(R (R Z6720 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3866,(R Z7737 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z285,(R (R Z4267 u90 90) u100 100),Z285,Z285⟩,⟨(R u7 Z1141 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R Z5596 u100 100),Z2244,Z2244⟩,⟨Z3123,(R (R (R Z6829 u4 4) u28 28) u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z481 76),(R Z4490 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1487,(R (R Z5259 u102 102) u107 107),Z1487,Z1487⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5710 u102 102),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3454,(R Z6995 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z704 u80 80),(R Z4732 u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1723,(R (R (R Z5372 u90 90) u102 102) u127 127),Z1723,Z1723⟩,⟨Z2620,Z5817,Z2620,Z2620⟩,⟨Z3710,(R Z7458 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z938,(R (R (R Z5009 u56 56) u102 102) u120 120),Z938,Z938⟩,⟨(R u71 Z2007 71),(R Z5466 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6745 u4 4) u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨(R Z3911 u90 90),Z7771,(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4112 u56 56) u120 120),Z7828,(R u65 Z25 65)⟩,⟨Z1051,(R (R Z5048 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u57 Z2086 57),(R (R Z5502 u91 91) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R (R Z6770 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4322 u91 91) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R (R Z5177 u84 84) u127 127),Z1196,Z1196⟩,⟨Z2319,Z5633,Z2319,Z2319⟩,⟨(R Z3234 u64 64),(R (R Z6854 u4 4) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R Z4554 u107 107),Z599,Z599⟩,⟨Z1566,(R Z5297 u127 127),Z1566,Z1566⟩,⟨(R Z2502 u80 80),(R (R Z5742 u102 102) u127 127),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3525,(R Z7075 u80 80),Z3525,Z3525⟩⟩,⟨⟨Z772,Z4931,Z772,Z772⟩,⟨(R Z1814 u100 100),(R Z5403 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2657,(R Z5856 u127 127),Z2657,Z2657⟩,⟨Z3763,Z7544,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4168 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R (R Z5075 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2157,(R Z5536 u102 102),Z2157,Z2157⟩,⟨(R u57 Z3021 57),(R (R (R Z6791 u4 4) u68 68) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4371,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1251 57),(R Z5206 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2354 62),(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,(R (R Z6875 u4 4) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z646,(R Z4614 u107 107),Z646,Z646⟩,⟨Z1634,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5769,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3572,Z7258,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R Z4952 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u4 4),(R Z5429 u91 91),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2682,(R Z6363 u28 28),Z2682,Z2682⟩,⟨Z3833,Z7628,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R Z5104 u84 84) u102 102),Z1119,Z1119⟩,⟨Z2188,(R (R Z5574 u56 56) u120 120),Z2188,Z2188⟩,⟨Z3104,(R (R Z6810 u4 4) u68 68),Z3104,Z3104⟩⟩,⟨⟨Z436,Z4443,Z436,Z436⟩,⟨(R Z1366 u28 28),(R Z5234 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,(R Z5680 u100 100),Z2402,Z2402⟩,⟨Z3422,Z6923,Z3422,Z3422⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4681 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1678 1),(R (R Z5356 u90 90) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2596,(R Z5794 u107 107),Z2596,Z2596⟩,⟨Z3617,Z7366,Z3617,Z3617⟩⟩,⟨⟨Z884,Z4981,Z884,Z884⟩,⟨Z1948,(R (R Z5449 u91 91) u100 100),Z1948,Z1948⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6726 u4 4) u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3875,(R Z7741 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4273 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z5142 u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z5601 u102 102),Z2250,Z2250⟩,⟨(R u62 Z3181 62),(R (R Z6833 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z509,(R (R (R Z4503 u56 56) u100 100) u120 120),Z509,Z509⟩,⟨(R Z1497 u125 125),(R (R Z5267 u102 102) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2454,(R (R Z5716 u102 102) u127 127),Z2454,Z2454⟩,⟨Z3470,Z7005,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z4907 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z5377 u90 90),Z1746,Z1746⟩,⟨Z2629,(R Z5822 u127 127),Z2629,Z2629⟩,⟨Z3716,(R Z7476 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R Z966 u84 84),Z5014,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z5472 u91 91) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2938 57),(R (R Z6750 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3939 u107 107),Z7780,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4075 u100 100),Z7792,(R u1 Z6 1)⟩,⟨Z974,(R Z5023 u107 107),Z974,Z974⟩,⟨(R u71 Z2023 71),(R Z5481 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),(R (R Z6757 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4283 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5150 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2264 u12 12),Z5610,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3201 126),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4515 u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1536 126),(R (R Z5274 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2475 u64 64),(R Z5725 u102 102),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4912 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),(R (R Z5383 u90 90) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2640,(R (R Z5835 u56 56) u120 120),Z2640,Z2640⟩,⟨Z3733,Z7503,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4142 u84 84) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R Z5058 u84 84) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2117 121),(R Z5510 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6775 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4335 u91 91) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨Z2332,(R Z5642 u127 127),Z2332,Z2332⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6860 u4 4) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z620,Z4567,Z620,Z620⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5306 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2507,(R Z5754 u107 107),Z2507,Z2507⟩,⟨Z3534,Z7164,Z3534,Z3534⟩⟩,⟨⟨(R Z781 u12 12),(R Z4939 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1820,(R (R Z5411 u90 90) u127 127),Z1820,Z1820⟩,⟨Z2664,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2664,Z2664⟩,⟨Z3780,(R Z7593 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5086 u84 84) u90 90),Z1103,Z1103⟩,⟨Z2164,(R (R Z5548 u56 56) u120 120),Z2164,Z2164⟩,⟨(R u57 Z3032 57),(R (R Z6797 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4387 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5211 u91 91) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R Z5665 u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,(R (R Z6881 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z652,Z4632,Z652,Z652⟩,⟨Z1650,(R (R Z5339 u90 90) u127 127),Z1650,Z1650⟩,⟨Z2572,Z5777,Z2572,Z2572⟩,⟨Z3589,(R Z7294 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z4958 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1914 117),(R (R Z5434 u91 91) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6675,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3858,(R Z7692 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4243 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R (R Z5114 u84 84) u127 127),Z1126,Z1126⟩,⟨Z2202,(R (R (R Z5585 u56 56) u120 120) u127 127),Z2202,Z2202⟩,⟨Z3115,(R (R Z6816 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z460,(R (R Z4472 u100 100) u102 102),Z460,Z460⟩,⟨(R Z1469 u30 30),(R (R Z5247 u100 100) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2418,Z2418⟩,⟨Z3441,(R Z6937 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z687,(R Z4706 u127 127),Z687,Z687⟩,⟨(R u65 Z1698 65),(R (R Z5363 u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2607,Z2607⟩,⟨Z3663,Z7389,Z3663,Z3663⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4995 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z5457 u91 91) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),(R (R (R Z6733 u4 4) u68 68) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3880,(R Z7750 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,Z7799,(R u1 Z18 1)⟩,⟨(R (R Z994 u4 4) u28 28),Z5030,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5489 u91 91),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u57 Z2947 57),(R (R Z6762 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4291 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2284 76),(R Z5616 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3207 126),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4524 u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1547 u90 90),(R Z5280 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2482,(R Z5732 u102 102),Z2482,Z2482⟩,⟨Z3505,(R Z7058 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1767,(R Z5390 u90 90),Z1767,Z1767⟩,⟨Z2645,(R Z5842 u127 127),Z2645,Z2645⟩,⟨Z3741,Z7517,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4154 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5064 u84 84) u107 107),Z1076,Z1076⟩,⟨(R Z2131 u107 107),Z5516,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z6780 u4 4) u68 68) u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4343 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5193 u90 90) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2342 u125 125),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3320,(R (R Z6865 u4 4) u68 68),Z3320,Z3320⟩⟩,⟨⟨Z629,(R Z4591 u107 107),Z629,Z629⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5315 u90 90) u91 91) u100 100),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5759 u107 107),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,Z7185,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4943 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,(R (R Z5420 u91 91) u102 102),Z1826,Z1826⟩,⟨Z2669,(R (R Z6003 u4 4) u68 68),Z2669,Z2669⟩,⟨Z3787,Z7603,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R (R (R Z5090 u84 84) u91 91) u100 100),Z1107,Z1107⟩,⟨Z2173,(R Z5554 u107 107),Z2173,Z2173⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z6802 u4 4) u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1355,Z1355⟩,⟨(R u126 Z2377 126),(R Z5670 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z6894,Z3385,Z3385⟩⟩,⟨⟨Z659,Z4651,Z659,Z659⟩,⟨(R Z1656 u80 80),(R Z5346 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2582,(R (R Z5786 u56 56) u120 120),Z2582,Z2582⟩,⟨Z3595,(R Z7300 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z864,(R Z4964 u91 91),Z864,Z864⟩,⟨Z1930,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1930,Z1930⟩,⟨(R u117 Z2749 117),(R (R Z6717 u4 4) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3862,(R Z7733 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z268,(R Z4259 u90 90),Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5126 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R Z5591 u100 100),Z2212,Z2212⟩,⟨Z3119,(R (R Z6822 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨Z473,(R Z4483 u100 100),Z473,Z473⟩,⟨Z1473,(R Z5256 u100 100),Z1473,Z1473⟩,⟨Z2431,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2431,Z2431⟩,⟨Z3449,Z6988,Z3449,Z3449⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4723 u56 56) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5368 u90 90) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2612,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2612,Z2612⟩,⟨Z3677,(R Z7421 u80 80),Z3677,Z3677⟩⟩,⟨⟨Z928,(R Z5004 u102 102),Z928,Z928⟩,⟨(R u7 Z1995 7),(R (R (R Z5463 u91 91) u102 102) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,(R (R Z6741 u4 4) u68 68),Z2825,Z2825⟩,⟨Z3884,(R Z7761 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,Z7813,(R u65 Z22 65)⟩,⟨(R Z1046 u53 53),Z5042,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2952 121),(R (R Z6767 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R (R Z5171 u84 84) u127 127),Z1184,Z1184⟩,⟨Z2310,(R (R Z5629 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3231,(R (R Z6849 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4536 u102 102),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1558,Z5292,Z1558,Z1558⟩,⟨Z2491,(R Z5738 u102 102),Z2491,Z2491⟩,⟨Z3519,(R Z7070 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R Z4925 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1787,Z1787⟩,⟨Z2649,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2649,Z2649⟩,⟨Z3759,(R Z7527 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4163 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z5071 u84 84),Z1088,Z1088⟩,⟨Z2149,(R (R (R Z5529 u56 56) u100 100) u120 120),Z2149,Z2149⟩,⟨Z3018,(R (R (R Z6786 u4 4) u68 68) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2347 u125 125),(R (R Z5655 u100 100) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3324,(R (R Z6870 u4 4) u68 68),Z3324,Z3324⟩⟩,⟨⟨Z638,(R Z4604 u107 107),Z638,Z638⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5321 u90 90) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5766,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7225,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,(R Z5425 u91 91),Z1835,Z1835⟩,⟨Z2676,(R (R Z6022 u4 4) u68 68),Z2676,Z2676⟩,⟨Z3824,Z7616,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,(R Z4206 u100 100),Z194,Z194⟩,⟨Z1114,(R (R Z5100 u84 84) u91 91),Z1114,Z1114⟩,⟨Z2185,Z5566,Z2185,Z2185⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6807 u4 4) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4427 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z5225,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),(R (R Z5674 u100 100) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z6920,Z3412,Z3412⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4664 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1672 1),(R (R Z5353 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2587,(R Z5790 u107 107),Z2587,Z2587⟩,⟨Z3614,Z7321,Z3614,Z3614⟩⟩,⟨⟨Z877,(R (R Z4976 u56 56) u120 120),Z877,Z877⟩,⟨Z1940,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1940,Z1940⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R (R Z6721 u4 4) u28 28) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3868,(R Z7738 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4269 u90 90) u102 102),Z287,Z287⟩,⟨(R u7 Z1143 7),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,(R (R Z5597 u100 100) u127 127),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6830 u4 4) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z484,(R Z4494 u100 100),Z484,Z484⟩,⟨Z1490,(R Z5261 u102 102),Z1490,Z1490⟩,⟨(R Z2451 u127 127),(R Z5711 u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3456,(R Z6996 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4904 u84 84),Z705,Z705⟩,⟨Z1724,(R (R Z5373 u90 90) u107 107),Z1724,Z1724⟩,⟨Z2623,Z5818,Z2623,Z2623⟩,⟨Z3712,(R Z7459 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z940,(R Z5010 u102 102),Z940,Z940⟩,⟨(R u71 Z2010 71),(R Z5467 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2863 117),(R (R Z6746 u4 4) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R Z3915 u91 91),Z7772,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4119 u127 127),Z7833,(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R Z5050 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2089 57),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R (R Z6771 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4327 u91 91) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,(R Z5178 u84 84),Z1199,Z1199⟩,⟨Z2320,(R (R Z5635 u56 56) u120 120),Z2320,Z2320⟩,⟨(R Z3235 u64 64),(R (R Z6856 u4 4) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z602,(R Z4555 u107 107),Z602,Z602⟩,⟨Z1574,(R (R Z5300 u56 56) u120 120),Z1574,Z1574⟩,⟨(R Z2503 u80 80),(R (R (R Z5744 u56 56) u102 102) u120 120),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3528,Z7093,Z3528,Z3528⟩⟩,⟨⟨Z774,(R (R Z4934 u56 56) u120 120),Z774,Z774⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2660,(R (R Z5860 u56 56) u120 120),Z2660,Z2660⟩,⟨Z3764,Z7558,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4170 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2159,(R (R (R Z5539 u56 56) u102 102) u120 120),Z2159,Z2159⟩,⟨(R u57 Z3022 57),(R (R Z6793 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4374 u100 100),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R u121 Z1279 121),(R (R Z5207 u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2356 62),(R (R Z5661 u100 100) u102 102),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3339,(R (R Z6876 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z647,(R (R Z4618 u107 107) u127 127),Z647,Z647⟩,⟨Z1637,(R Z5327 u90 90),Z1637,Z1637⟩,⟨Z2560,(R (R Z5771 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3574,Z7261,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R Z4953 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5430 u91 91) u127 127),Z1871,Z1871⟩,⟨Z2686,(R Z6533 u28 28),Z2686,Z2686⟩,⟨Z3835,Z7630,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4223,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R Z5105 u84 84),Z1121,Z1121⟩,⟨Z2194,(R Z5576 u127 127),Z2194,Z2194⟩,⟨Z3105,(R (R Z6811 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨Z440,Z4445,Z440,Z440⟩,⟨(R u76 Z1439 76),(R Z5236 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2404,(R (R (R Z5684 u56 56) u100 100) u120 120),Z2404,Z2404⟩,⟨Z3424,Z6925,Z3424,Z3424⟩⟩,⟨⟨Z683,(R (R Z4683 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1689 65),(R (R Z5357 u90 90) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,(R Z5796 u107 107),Z2598,Z2598⟩,⟨Z3619,Z7367,Z3619,Z3619⟩⟩,⟨⟨Z887,Z4985,Z887,Z887⟩,⟨Z1949,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1949,Z1949⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6727 u4 4) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3876,(R Z7742 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4275 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,(R Z5602 u102 102),Z2253,Z2253⟩,⟨(R u62 Z3182 62),(R (R Z6834 u4 4) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z512,(R (R (R Z4504 u56 56) u100 100) u120 120),Z512,Z512⟩,⟨(R Z1498 u125 125),(R Z5268 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2459,(R (R Z5718 u102 102) u107 107),Z2459,Z2459⟩,⟨Z3471,Z7018,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R Z4908 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1758,Z1758⟩,⟨Z2632,(R (R Z5825 u56 56) u120 120),Z2632,Z2632⟩,⟨Z3718,(R Z7483 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5015,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),(R (R Z5474 u91 91) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R (R Z6751 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z3963 u56 56) u120 120),Z7781,(R (R Z3963 u56 56) u120 120),(R (R Z3963 u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4079 u102 102),Z7794,(R u1 Z7 1)⟩,⟨Z977,(R Z5024 u107 107),Z977,Z977⟩,⟨Z2024,(R (R (R Z5485 u56 56) u91 91) u120 120),Z2024,Z2024⟩,⟨(R u57 Z2944 57),(R (R Z6759 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4284 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R Z5151 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2265 u12 12),Z5611,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 Z3202 126),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4516 u102 102),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1541 126),(R Z5276 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2477 u64 64),(R (R (R Z5729 u56 56) u102 102) u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,Z7037,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R Z4913 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u102 102),(R (R Z5384 u90 90) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2642,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2642,Z2642⟩,⟨Z3735,Z7508,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z5060 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2119 121),Z5511,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6777 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4339 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2334,(R (R Z5644 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3317,(R (R Z6861 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4570,Z621,Z621⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5310 u56 56) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2509 57),(R Z5755 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7170,Z3545,Z3545⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4940 u90 90) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1821,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1821,Z1821⟩,⟨Z2665,(R (R Z5998 u4 4) u68 68),Z2665,Z2665⟩,⟨Z3782,(R Z7596 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4180 u56 56) u84 84) u120 120),Z88,Z88⟩,⟨Z1104,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1104,Z1104⟩,⟨Z2167,(R Z5550 u127 127),Z2167,Z2167⟩,⟨(R u57 Z3033 57),(R (R Z6798 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4397,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1312 u28 28),(R Z5212 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2365 62),(R Z5666 u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,Z6889,Z3376,Z3376⟩⟩,⟨⟨Z653,(R (R Z4639 u56 56) u120 120),Z653,Z653⟩,⟨(R Z1653 u80 80),(R (R Z5341 u90 90) u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2573,(R Z5778 u127 127),Z2573,Z2573⟩,⟨Z3591,(R Z7295 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4959 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u102 102),(R Z5436 u91 91),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z6713 u4 4) u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3859,Z7724,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4244 u56 56) u120 120),Z247,Z247⟩,⟨Z1127,(R Z5121 u84 84),Z1127,Z1127⟩,⟨Z2204,(R Z5586 u127 127),Z2204,Z2204⟩,⟨Z3116,(R (R Z6817 u4 4) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R Z462 u12 12),(R Z4474 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1470 u30 30),(R (R Z5249 u100 100) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2420,(R Z5696 u100 100),Z2420,Z2420⟩,⟨Z3443,(R Z6939 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z696,(R Z4708 u127 127),Z696,Z696⟩,⟨(R u65 Z1700 65),(R (R Z5365 u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R (R Z5806 u107 107) u127 127),Z2608,Z2608⟩,⟨Z3670,Z7392,Z3670,Z3670⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4999 u56 56) u100 100) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5458 u91 91) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6735 u4 4) u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3881,(R Z7751 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,Z7801,(R u65 Z19 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R Z5033 u56 56) u120 120),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2948 57),(R (R (R Z6764 u4 4) u68 68) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4292 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2287 76),(R Z5619 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3208 126),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4527 u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1553,Z1553⟩,⟨Z2485,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2485,Z2485⟩,⟨Z3510,Z7059,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z746 71),(R Z4919 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1770,Z1770⟩,⟨Z2646,(R (R Z5844 u56 56) u120 120),Z2646,Z2646⟩,⟨Z3752,Z7518,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,(R Z4159 u84 84),Z35,Z35⟩,⟨Z1077,(R Z5066 u84 84),Z1077,Z1077⟩,⟨Z2136,(R (R Z5518 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6782 u4 4) u68 68) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4347 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5195 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),(R Z5652 u127 127),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3321,(R (R Z6866 u4 4) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z631,(R Z4594 u107 107),Z631,Z631⟩,⟨Z1606,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R (R Z5760 u107 107) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z7202,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R Z4945 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R Z5421 u91 91),Z1829,Z1829⟩,⟨Z2670,(R (R Z6010 u4 4) u68 68),Z2670,Z2670⟩,⟨Z3789,Z7604,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4195 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5096 u84 84) u91 91),Z1108,Z1108⟩,⟨Z2177,(R (R (R Z5556 u56 56) u107 107) u120 120),Z2177,Z2177⟩,⟨Z3071,(R (R Z6803 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4411 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5221 u91 91) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2380 126),(R (R Z5671 u100 100) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z6901,Z3386,Z3386⟩⟩,⟨⟨Z663,Z4654,Z663,Z663⟩,⟨(R Z1657 u80 80),(R Z5347 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2584,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2584,Z2584⟩,⟨Z3596,Z7307,Z3596,Z3596⟩⟩,⟨⟨Z866,(R (R Z4965 u91 91) u127 127),Z866,Z866⟩,⟨Z1931,(R Z5441 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2755 117),(R (R Z6718 u4 4) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3863,(R Z7735 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z269,(R Z4263 u90 90),Z269,Z269⟩,⟨(R u7 Z1137 7),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R Z5592 u100 100),Z2242,Z2242⟩,⟨Z3120,(R (R Z6824 u4 4) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z477 76),(R Z4486 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1484,(R (R Z5257 u100 100) u127 127),Z1484,Z1484⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3451,(R Z6992 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4724 u56 56) u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1712,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z1712,Z1712⟩,⟨Z2613,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2613,Z2613⟩,⟨Z3707,(R Z7456 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z932,(R Z5005 u102 102),Z932,Z932⟩,⟨(R u7 Z1996 7),(R (R Z5464 u91 91) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,(R (R Z6743 u4 4) u68 68),Z2842,Z2842⟩,⟨Z3885,(R Z7763 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4110 u56 56) u120 120),Z7823,(R u65 Z23 65)⟩,⟨(R Z1048 u53 53),(R (R Z5044 u56 56) u120 120),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5498 u91 91) u127 127),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2953 121),(R (R Z6768 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4311 u90 90) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,(R Z5172 u84 84),Z1187,Z1187⟩,⟨Z2316,(R Z5631 u127 127),Z2316,Z2316⟩,⟨(R Z3232 u64 64),(R (R Z6851 u4 4) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R (R Z4542 u56 56) u102 102) u120 120),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨Z1559,Z5293,Z1559,Z1559⟩,⟨Z2497,(R (R (R Z5740 u56 56) u102 102) u120 120),Z2497,Z2497⟩,⟨Z3522,(R (R Z7072 u28 28) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z761,(R Z4926 u102 102),Z761,Z761⟩,⟨Z1791,(R Z5401 u90 90),Z1791,Z1791⟩,⟨Z2651,(R Z5852 u127 127),Z2651,Z2651⟩,⟨Z3760,(R Z7528 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4166 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1089,(R (R Z5072 u84 84) u127 127),Z1089,Z1089⟩,⟨Z2151,(R (R Z5531 u100 100) u127 127),Z2151,Z2151⟩,⟨(R u57 Z3019 57),(R (R (R Z6788 u4 4) u68 68) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R Z5201 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2348,(R (R Z5656 u100 100) u102 102),Z2348,Z2348⟩,⟨Z3326,(R (R Z6872 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z641,(R (R (R Z4610 u56 56) u107 107) u120 120),Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5767 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z7248 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),(R Z4950 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1839,(R Z5426 u91 91),Z1839,Z1839⟩,⟨Z2680,Z6083,Z2680,Z2680⟩,⟨Z3825,Z7623,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4211 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R (R (R Z5101 u84 84) u91 91) u127 127),Z1115,Z1115⟩,⟨Z2186,(R (R Z5569 u56 56) u120 120),Z2186,Z2186⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4431,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5228,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,Z6921,Z3413,Z3413⟩⟩,⟨⟨(R Z676 u30 30),(R Z4671 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1674 1),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2589,(R Z5791 u107 107),Z2589,Z2589⟩,⟨Z3615,Z7332,Z3615,Z3615⟩⟩,⟨⟨Z879,(R Z4978 u127 127),Z879,Z879⟩,⟨Z1945,(R (R Z5447 u91 91) u100 100),Z1945,Z1945⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6723 u4 4) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3873,(R Z7739 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4271 u90 90) u102 102),Z290,Z290⟩,⟨(R u7 Z1145 7),(R (R Z5138 u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,(R Z5598 u102 102),Z2247,Z2247⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6831 u4 4) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4501 u56 56) u100 100) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1495 u125 125),(R Z5262 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5714 u56 56) u102 102) u120 120),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3458,(R Z6997 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4905 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5375 u90 90),Z1726,Z1726⟩,⟨Z2625,(R (R Z5820 u56 56) u120 120),Z2625,Z2625⟩,⟨Z3713,(R Z7472 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z943,(R (R Z5011 u102 102) u127 127),Z943,Z943⟩,⟨(R u71 Z2012 71),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2864 117),(R (R Z6748 u4 4) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3919,Z7778,Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4127 u84 84) u90 90),Z7837,(R u65 Z27 65)⟩,⟨Z1054,(R (R Z5054 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R (R Z6772 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4330 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2321,Z5636,Z2321,Z2321⟩,⟨(R u126 Z3302 126),(R (R Z6857 u4 4) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z609,Z4558,Z609,Z609⟩,⟨Z1581,Z5301,Z1581,Z1581⟩,⟨(R Z2504 u80 80),(R (R (R Z5750 u56 56) u102 102) u120 120),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3530,Z7105,Z3530,Z3530⟩⟩,⟨⟨Z778,(R Z4936 u127 127),Z778,Z778⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5406 u90 90),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2661,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2661,Z2661⟩,⟨Z3775,(R Z7578 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2160,(R (R Z5541 u102 102) u127 127),Z2160,Z2160⟩,⟨(R u57 Z3029 57),(R (R Z6794 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4375 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5208 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2358 62),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,(R (R Z6877 u4 4) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z649,(R (R Z4619 u107 107) u127 127),Z649,Z649⟩,⟨Z1639,(R (R Z5329 u90 90) u102 102),Z1639,Z1639⟩,⟨Z2561,Z5772,Z2561,Z2561⟩,⟨Z3575,Z7262,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4955 u91 91) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R Z5431 u91 91) u100 100),Z1893,Z1893⟩,⟨Z2694,(R Z6551 u28 28),Z2694,Z2694⟩,⟨Z3837,Z7639,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R (R Z5106 u84 84) u107 107),Z1123,Z1123⟩,⟨Z2195,(R (R Z5578 u56 56) u120 120),Z2195,Z2195⟩,⟨Z3106,(R (R Z6812 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨Z450,Z4450,Z450,Z450⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5241,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2407,(R (R Z5686 u100 100) u127 127),Z2407,Z2407⟩,⟨Z3425,Z6926,Z3425,Z3425⟩⟩,⟨⟨Z684,(R (R Z4684 u56 56) u120 120),Z684,Z684⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,(R Z5797 u107 107),Z2599,Z2599⟩,⟨Z3620,Z7379,Z3620,Z3620⟩⟩,⟨⟨Z897,(R (R Z4988 u56 56) u120 120),Z897,Z897⟩,⟨Z1950,(R (R (R Z5453 u91 91) u100 100) u127 127),Z1950,Z1950⟩,⟨Z2772,(R (R Z6729 u4 4) u68 68),Z2772,Z2772⟩,⟨Z3877,(R Z7743 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4276 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z5146 u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,(R Z5603 u102 102),Z2254,Z2254⟩,⟨(R u62 Z3191 62),(R (R Z6835 u4 4) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4506 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1499 u125 125),Z5270,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2461,(R (R Z5720 u102 102) u107 107),Z2461,Z2461⟩,⟨Z3472,Z7020,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4909 u84 84) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5380 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2634,(R Z5827 u127 127),Z2634,Z2634⟩,⟨Z3719,Z7489,Z3719,Z3719⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5016,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R (R Z5475 u91 91) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R (R Z6753 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3967,Z7787,Z3967,Z3967⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4080 u102 102),Z7796,(R u1 Z13 1)⟩,⟨Z983,(R (R (R Z5026 u56 56) u107 107) u120 120),Z983,Z983⟩,⟨Z2030,(R (R Z5487 u91 91) u127 127),Z2030,Z2030⟩,⟨(R u57 Z2945 57),(R (R Z6760 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4288 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2280,(R (R Z5614 u56 56) u120 120),Z2280,Z2280⟩,⟨(R u126 Z3203 126),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4519 u102 102) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1542 126),(R Z5278 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2480 u64 64),(R Z5730 u102 102),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,Z7055,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R Z4914 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2643,Z5838,Z2643,Z2643⟩,⟨Z3737,(R Z7512 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4151 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R Z5062 u84 84) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),Z5514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6778 u4 4) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z4340 u91 91),Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2336,(R Z5646 u127 127),Z2336,Z2336⟩,⟨Z3318,(R (R Z6863 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z626,(R (R Z4579 u56 56) u120 120),Z626,Z626⟩,⟨(R Z1603 u127 127),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2516 57),(R Z5756 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,(R Z7173 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4941 u90 90) u102 102),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1823,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1823,Z1823⟩,⟨Z2666,(R (R Z6001 u4 4) u68 68),Z2666,Z2666⟩,⟨Z3783,Z7598,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5088 u84 84) u91 91),Z1105,Z1105⟩,⟨Z2169,(R Z5552 u107 107),Z2169,Z2169⟩,⟨(R u57 Z3034 57),(R (R Z6799 u4 4) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4399,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5215 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),(R Z5667 u100 100),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z654,(R (R Z4640 u56 56) u120 120),Z654,Z654⟩,⟨Z1654,(R Z5342 u90 90),Z1654,Z1654⟩,⟨Z2579,(R (R Z5780 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3593,(R (R Z7297 u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z4960 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z5437 u91 91),Z1925,Z1925⟩,⟨(R u117 Z2746 117),(R (R Z6715 u4 4) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3860,Z7725,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z263,(R Z4251 u127 127),Z263,Z263⟩,⟨Z1128,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1128,Z1128⟩,⟨Z2207,(R (R Z5587 u100 100) u102 102),Z2207,Z2207⟩,⟨Z3117,(R (R Z6818 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z467 76),(R Z4475 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1471 u30 30),(R Z5250 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2423,(R (R Z5697 u100 100) u127 127),Z2423,Z2423⟩,⟨Z3445,Z6955,Z3445,Z3445⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4721 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1701 65),(R (R Z5366 u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2610,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2610,Z2610⟩,⟨Z3672,(R Z7407 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5002 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6737 u4 4) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3882,(R Z7754 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4087 u107 107),Z7808,(R u65 Z20 65)⟩,⟨Z1023,Z5036,Z1023,Z1023⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5493 u91 91) u127 127),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2949 121),(R (R Z6765 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4294 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5165 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u126 Z3209 126),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4528 u102 102),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1554,Z5285,Z1554,Z1554⟩,⟨Z2486,(R Z5736 u102 102),Z2486,Z2486⟩,⟨Z3512,Z7061,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4920 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,(R (R Z5396 u90 90) u127 127),Z1771,Z1771⟩,⟨Z2647,(R Z5846 u127 127),Z2647,Z2647⟩,⟨Z3756,Z7520,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4160 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5067 u84 84),Z1079,Z1079⟩,⟨Z2145,Z5519,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z6783 u4 4) u28 28) u68 68) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4350 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5197 u90 90) u102 102),Z1235,Z1235⟩,⟨(R Z2345 u125 125),(R (R Z5653 u100 100) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3322,(R (R Z6867 u4 4) u68 68),Z3322,Z3322⟩⟩,⟨⟨Z632,(R Z4595 u107 107),Z632,Z632⟩,⟨Z1614,(R (R Z5317 u90 90) u91 91),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z5761,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7203,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z821 1),(R Z4946 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1830,(R Z5423 u91 91),Z1830,Z1830⟩,⟨Z2674,(R (R Z6011 u4 4) u68 68),Z2674,Z2674⟩,⟨Z3792,Z7613,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4199,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R (R Z5097 u84 84) u91 91),Z1110,Z1110⟩,⟨Z2180,(R (R Z5563 u56 56) u120 120),Z2180,Z2180⟩,⟨(R Z3092 u64 64),(R (R Z6804 u4 4) u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4412 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z5222,Z1361,Z1361⟩,⟨(R u126 Z2384 126),(R (R Z5672 u100 100) u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z6918,Z3388,Z3388⟩⟩,⟨⟨Z665,(R (R Z4662 u56 56) u120 120),Z665,Z665⟩,⟨(R Z1658 u80 80),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2585,(R Z5788 u127 127),Z2585,Z2585⟩,⟨Z3611,Z7308,Z3611,Z3611⟩⟩,⟨⟨Z873,Z4966,Z873,Z873⟩,⟨Z1936,(R (R Z5442 u91 91) u127 127),Z1936,Z1936⟩,⟨(R u117 Z2758 117),(R (R Z6719 u4 4) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3864,(R Z7736 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4266 u90 90) u100 100),Z270,Z270⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2243,Z2243⟩,⟨Z3121,(R (R Z6825 u4 4) u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z479 76),(R Z4487 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1485,(R Z5258 u102 102),Z1485,Z1485⟩,⟨(R Z2449 u107 107),(R Z5709 u102 102),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3452,(R Z6993 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z703,(R (R (R Z4727 u56 56) u120 120) u127 127),Z703,Z703⟩,⟨Z1714,(R (R Z5371 u90 90) u102 102),Z1714,Z1714⟩,⟨Z2619,(R (R Z5816 u107 107) u127 127),Z2619,Z2619⟩,⟨Z3708,(R Z7457 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z935,(R Z5006 u102 102),Z935,Z935⟩,⟨(R u7 Z1997 7),(R Z5465 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2843,(R (R Z6744 u4 4) u68 68),Z2843,Z2843⟩,⟨Z3886,(R Z7764 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4111 u56 56) u120 120),Z7825,(R u65 Z24 65)⟩,⟨(R Z1049 u53 53),(R Z5046 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2083,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4315 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨Z2318,Z5632,Z2318,Z2318⟩,⟨(R Z3233 u64 64),(R (R Z6852 u4 4) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R (R Z4543 u56 56) u102 102) u120 120),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨Z1560,(R (R Z5295 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2501,(R Z5741 u102 102),Z2501,Z2501⟩,⟨Z3524,(R Z7073 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z768,Z4930,Z768,Z768⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5402 u90 90) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2656,(R (R Z5854 u56 56) u120 120),Z2656,Z2656⟩,⟨Z3762,(R Z7529 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4167 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1095,Z1095⟩,⟨Z2154,(R Z5535 u102 102),Z2154,Z2154⟩,⟨(R u57 Z3020 57),(R (R (R Z6789 u4 4) u68 68) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),(R (R Z5657 u100 100) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R (R Z6874 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z644,(R (R (R Z4611 u56 56) u107 107) u120 120),Z644,Z644⟩,⟨Z1633,(R (R Z5325 u90 90) u91 91),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5768,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,(R Z7253 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4951 u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1843 u4 4),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2681,Z6359,Z2681,Z2681⟩,⟨Z3830,Z7627,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4215,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5102 u84 84),Z1118,Z1118⟩,⟨Z2187,(R Z5571 u127 127),Z2187,Z2187⟩,⟨Z3102,(R (R Z6809 u4 4) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z431 65),(R Z4434 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R (R Z5232 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R (R Z5678 u100 100) u107 107),Z2401,Z2401⟩,⟨Z3415,(R Z6922 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z677 u30 30),Z4676,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1675 1),(R (R Z5355 u90 90) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2590,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2590,Z2590⟩,⟨Z3616,(R Z7353 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z882,(R Z4980 u102 102),Z882,Z882⟩,⟨Z1946,(R (R Z5448 u91 91) u100 100),Z1946,Z1946⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6724 u4 4) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3874,(R Z7740 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z294,(R (R Z4272 u90 90) u102 102),Z294,Z294⟩,⟨(R u7 Z1146 7),(R (R Z5141 u84 84) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,(R (R Z5599 u102 102) u107 107),Z2248,Z2248⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6832 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,(R (R (R Z4502 u56 56) u100 100) u120 120),Z493,Z493⟩,⟨(R Z1496 u125 125),(R (R (R Z5265 u56 56) u102 102) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5715 u102 102),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3469,(R Z6998 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4906 u84 84) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z5376 u90 90),Z1729,Z1729⟩,⟨Z2626,Z5821,Z2626,Z2626⟩,⟨Z3715,(R Z7475 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5013,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2013 71),(R Z5471 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R Z6749 u4 4) u68 68) u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3923,Z7779,Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4128 u84 84) u90 90),Z7843,(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2097 57),(R (R Z5508 u91 91) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2962 121),(R (R Z6773 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4331 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R Z5181 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2325,(R Z5637 u127 127),Z2325,Z2325⟩,⟨(R u126 Z3303 126),(R (R Z6858 u4 4) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z615,Z4559,Z615,Z615⟩,⟨Z1582,(R Z5302 u127 127),Z1582,Z1582⟩,⟨(R Z2505 u80 80),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3531,Z7156,Z3531,Z3531⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4937 u90 90) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1817 u107 107),(R (R Z5407 u90 90) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2662,(R (R Z5866 u56 56) u120 120),Z2662,Z2662⟩,⟨Z3776,Z7583,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2161,Z5544,Z2161,Z2161⟩,⟨(R u57 Z3030 57),(R (R Z6795 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4379 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5209 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 Z2360 62),(R (R Z5663 u100 100) u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,(R (R Z6878 u4 4) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z650,Z4624,Z650,Z650⟩,⟨Z1641,(R Z5330 u90 90),Z1641,Z1641⟩,⟨Z2563,Z5774,Z2563,Z2563⟩,⟨Z3577,Z7263,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),(R Z4956 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),(R (R Z5432 u91 91) u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6555 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3840,(R Z7688 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4234,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R Z5108 u84 84),Z1124,Z1124⟩,⟨Z2196,(R Z5580 u127 127),Z2196,Z2196⟩,⟨Z3107,(R (R Z6813 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z457,(R (R Z4459 u56 56) u120 120),Z457,Z457⟩,⟨Z1447,(R (R Z5244 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2409,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2409,Z2409⟩,⟨Z3427,(R Z6934 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z685,(R (R Z4699 u56 56) u120 120),Z685,Z685⟩,⟨(R u65 Z1694 65),(R (R Z5361 u90 90) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2602,Z2602⟩,⟨Z3644,Z7381,Z3644,Z3644⟩⟩,⟨⟨Z909,(R Z4990 u127 127),Z909,Z909⟩,⟨Z1977,(R (R Z5454 u91 91) u102 102),Z1977,Z1977⟩,⟨(R u62 Z2789 62),(R (R Z6731 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3878,(R Z7746 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4278 u90 90) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5147 u84 84) u102 102) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,(R (R (R Z5605 u56 56) u102 102) u120 120),Z2256,Z2256⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6837 u4 4) u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4510 u100 100) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1530 126),Z5271,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2463,Z2463⟩,⟨Z3473,Z7027,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4910 u84 84) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5381 u90 90) u127 127),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2635,(R (R Z5829 u56 56) u120 120),Z2635,Z2635⟩,⟨Z3722,(R Z7491 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5018 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4063 u91 91),Z7788,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32629 ok32629)
