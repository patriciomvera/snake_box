import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35118 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 909831590682116158) (lf 90117)) (node (lf 8117414157133615890572) (lf 9371810764144247308312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933327044768) (lf 918839882871832640) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114718415) (lf 6493974566855176880140) (lf 17114718415) (lf 17114718415))) (node (node (lf 79791760533807327459983364) (lf 1116978478555529244) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11476967587) (lf 864776896133988380) (lf 11476967587) (lf 11476967587)) (node (lf 5167947789) (lf 1035951066443415636) (lf 5167947789) (lf 5167947789)) (node (lf 17181671612) (lf 8560009907512451268628) (lf 17181671612) (lf 17181671612))) (node (node (lf 139273) (lf 105562176553024) (lf 139273) (lf 139273)) (node (lf 97318390243469) (lf 5771952168) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354476007576) (lf 7231754255613330292744) (lf 136354476007576) (lf 136354476007576)) (node (lf 3424537) (lf 8560181045397803286550) (lf 3424537) (lf 3424537))) (node (node (lf 88520954929301) (lf 1144034161180262490) (lf 88520954929301) (lf 88520954929301)) (node (lf 135252682408086) (lf 1116987273641623596) (lf 135252682408086) (lf 135252682408086)) (node (lf 1153045214430691488) (lf 972868788104249352) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3178821) (lf 972868789983297572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335429) (lf 3539327) (lf 8560181067388035842110) (lf 1335429)) (node (lf 10671579287) (lf 1008889885857841176) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692805) (lf 9150566950839874437184) (lf 46734143692805) (lf 46734143692805)) (node (lf 974899) (lf 8781397853597086302220) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 123154362794024) (lf 1269899) (lf 1269899)) (node (lf 10847144904496058220550) (lf 85767679016988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214727) (lf 9371981937213971415130) (lf 5302214727) (lf 5302214727)) (node (lf 1153061708849987774) (lf 882806691967041556) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1812127763) (lf 1144019866924613643) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 139646433132584) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867162) (lf 972858892499451912) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211553) (lf 828759098794573850) (lf 3211553) (lf 3211553))) (node (node (lf 119309428007049) (lf 6346382606463792283672) (lf 119309428007049) (lf 119309428007049)) (node (lf 12752076954) (lf 105558888153140) (lf 12752076954) (lf 12752076954)) (node (lf 65427854647335) (lf 118759604944904) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260753) (lf 828755801064947750) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630585349) (lf 83571943833624) (lf 4630585349) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 774704900767809564) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768226848774) (lf 139646433132616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523800663) (lf 999900281742016524) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046286980976582794) (lf 94567060373548) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 57727649128457) (lf 9372062967922403770396) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510190665) (lf 792714906532446228) (lf 6510190665) (lf 6510190665)) (node (lf 3326211) (lf 999917874464931860) (lf 3326211) (lf 3326211))) (node (node (lf 46732801187861) (lf 1008918475777507404) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 94563637559340) (lf 3288719401) (lf 3288719401)) (node (lf 69825498701855) (lf 8559964864919107715080) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424553) (lf 8191102054232423186464) (lf 3424553) (lf 3424553))) (node (node (lf 10671579283) (lf 83568521183256) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117039) (lf 981896874993221684) (lf 140200686117039) (lf 140200686117039)) (node (lf 1071984270166769830) (lf 8560181037701221892104) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3490139) (lf 7453376409769309945894) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 774704906874748956) (lf 1105927) (lf 1105927)) (node (lf 106113677861009) (lf 8043555121041219354652) (lf 106113677861009) (lf 106113677861009)) (node (lf 7047028745) (lf 1008918473160179788) (lf 7047028745) (lf 7047028745)) (node (lf 141303956185305) (lf 828744804740546580) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1433739) (lf 112155286732811) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 5771788328) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860928987282) (lf 118759067967536) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293453) (lf 8191102048734865047574) (lf 3293453) (lf 3293453))) (node (node (lf 10256777027746147745798) (lf 123154362794070) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3557187619) (lf 918828887084433452) (lf 3557187619) (lf 3557187619)) (node (lf 1144037465621381278) (lf 7453205256490795139080) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424565) (lf 7305766425083811184672) (lf 3424565) (lf 3424565))) (node (node (lf 121506840682651) (lf 9371720692151699734552) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389105) (lf 1035947767908483124) (lf 106115691389105) (lf 106115691389105)) (node (lf 1949898) (lf 7010429357724455305228) (lf 1949898) (lf 1949898)) (node (lf 3375473) (lf 118759605272624) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155655) (lf 3375485) (lf 1044942878038360132) (lf 155655)) (node (lf 4228128799) (lf 1008889885857742872) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 105558888316992) (lf 5033746499) (lf 5033746499)) (node (lf 909421) (lf 972865489837752332) (lf 909421) (lf 909421))) (node (node (lf 84122371432581) (lf 94560953106443) (lf 84122371432581) (lf 84122371432581)) (node (lf 29140078370853) (lf 85767544700956) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849485) (lf 1144050653250650196) (lf 121509793849485) (lf 121509793849485)) (node (lf 14093884496544902529086) (lf 7305649324896429572116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731940489) (lf 105562176651328) (lf 9731940489) (lf 9731940489)) (node (lf 792728653582860428) (lf 136347495497768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765696389844703002698) (lf 8559919828922833928200) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 1071975468637208598) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349911) (lf 1117015861950873696) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711688377) (lf 1116987273641639980) (lf 16711688377) (lf 16711688377)) (node (lf 1900740) (lf 828755799051681800) (lf 1900740) (lf 1900740)) (node (lf 3211591) (lf 7305703376888051138596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 105562176487435) (lf 8781541999571487998020) (lf 1597575)) (node (lf 14966579351) (lf 981868287690981400) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 9150620994035402981440) (lf 13758931077) (lf 13758931077)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987))) (node (node (lf 42334217707533) (lf 126450682626059) (lf 42334217707533) (lf 42334217707533)) (node (lf 15503515811) (lf 1116978477548601372) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 666607519493423112) (lf 7449731143) (lf 7449731143)) (node (lf 17249067201) (lf 1044936278552674324) (lf 17249067201) (lf 17249067201))) (node (node (lf 10403094675) (lf 119852807815175) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 136347495612456) (lf 11879702695) (lf 11879702695)) (node (lf 15101305051) (lf 5682272789415183171592) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 999900282681540634) (lf 3178789) (lf 3178789))) (node (node (lf 7969822186296669536392) (lf 702645110390882328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 1116998268757737524) (lf 12953559213) (lf 12953559213)) (node (lf 135805726957799) (lf 7231979435594699227144) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 8560081975002093977638) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 918817895927611416) (lf 2483200005) (lf 2483200005)) (node (lf 88521357631641) (lf 918820090991149084) (lf 88521357631641) (lf 88521357631641)) (node (lf 126457193447558) (lf 136347495612488) (lf 126457193447558) (lf 126457193447558)) (node (lf 2040055) (lf 972885281047347212) (lf 2040055) (lf 2040055))) (node (node (lf 253963) (lf 981879285827190828) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 918828887084204072) (lf 1400875) (lf 1400875)) (node (lf 794697) (lf 101165808132128) (lf 794697) (lf 794697)) (node (lf 3514795) (lf 7305604289999667413014) (lf 3514795) (lf 3514795))) (node (node (lf 86321931657349) (lf 9060401236) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362477613) (lf 1035922479140732972) (lf 4362477613) (lf 4362477613)) (node (lf 105785658228184424395685918) (lf 828747002958528520) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195179) (lf 828759099197227040) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 1035911484024356888) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 1144026463994478644) (lf 17114325167) (lf 17114325167)) (node (lf 8121032807) (lf 999917873659625480) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 999917875672891430) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 85771235524636) (lf 581639) (lf 581639)) (node (lf 8264866511433774596240) (lf 9371720694350722990108) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12175256455500821782538) (lf 9371927886321861476428) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1153058410315186392) (lf 828747003763834900) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1695879) (lf 9060401204) (lf 1695879) (lf 1695879)) (node (lf 59926403915789) (lf 136347495333928) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531287650685190164) (lf 118760007491646) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3244303) (lf 8781442895090918227990) (lf 3244303) (lf 3244303))) (node (node (lf 10671562903) (lf 136347495612423) (lf 10671562903) (lf 10671562903)) (node (lf 1387172460461588500) (lf 1008900880974020652) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556818464) (lf 6125057697579801018376) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162431) (lf 8191237162221244547104) (lf 3162431) (lf 3162431))) (node (node (lf 121506572230797) (lf 83568521281560) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744801) (lf 1117015860944044084) (lf 141300197744801) (lf 141300197744801)) (node (lf 15973564586) (lf 972858892767887372) (lf 15973564586) (lf 15973564586)) (node (lf 3482023) (lf 7305766433879904206896) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 1044943977549987910) (lf 548875)) (node (lf 6375596059) (lf 918817892505059352) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1116998268757901376) (lf 14161584323) (lf 14161584323)) (node (lf 909361) (lf 828752500785184780) (lf 909361) (lf 909361))) (node (node (lf 83572078723204) (lf 105557411561483) (lf 83572078723204) (lf 83572078723204)) (node (lf 11611185315) (lf 1035913683047874588) (lf 11611185315) (lf 11611185315)) (node (lf 120960038027404) (lf 1144034160575987798) (lf 120960038027404) (lf 120960038027404)) (node (lf 141304358887647) (lf 8191102047635353419796) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11879456905) (lf 105558888153099) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 1008918473160097832) (lf 1433647) (lf 1433647)) (node (lf 104576584825607806998102042) (lf 6051198663690790535176) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326235) (lf 7453205266386399789082) (lf 3326235) (lf 3326235))) (node (node (lf 119309428007063) (lf 1144037459983581280) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819341483) (lf 9371927868729675431980) (lf 12819341483) (lf 12819341483)) (node (lf 15570862244) (lf 7305703361494888349704) (lf 15570862244) (lf 15570862244)) (node (lf 3342663) (lf 891813892295540772) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 136348502523915) (lf 999917877820375110) (lf 1335443)) (node (lf 53328528793625) (lf 8486484142194890063896) (lf 53328528793625) (lf 53328528793625)) (node (lf 47834058006599) (lf 1008918473160097864) (lf 47834058006599) (lf 47834058006599)) (node (lf 991349) (lf 7231916387398939181068) (lf 991349) (lf 991349))) (node (node (lf 81000834017446539126980612) (lf 139647037456424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 22542605918217) (lf 8265123215508996046876) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 720650715424620552) (lf 16040714443) (lf 16040714443)) (node (lf 1157564758855778496) (lf 972885281584218132) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14161240211) (lf 126452897726536) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 1117012562409111592) (lf 12819226795) (lf 12819226795)) (node (lf 15101304989) (lf 6272568599774962565128) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 7453376403172240179226) (lf 3162407) (lf 3162407))) (node (node (lf 10404098780955983101962) (lf 8486204919017992585240) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956079) (lf 5771952180) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805324288167) (lf 7305793433487435923464) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359063) (lf 909828290939273254) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 1008889888475185176) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954585) (lf 1116978477548240924) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 1117012562409111624) (lf 57729259987013) (lf 57729259987013)) (node (lf 2039929) (lf 8560181039900245147660) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1035922479140667403) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 1008900880973791272) (lf 11611234467) (lf 11611234467)) (node (lf 12396644405983100600336) (lf 101166210785318) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3227913) (lf 7305631311597431685142) (lf 3227913) (lf 3227913))) (node (node (lf 83572884127876) (lf 123154631229524) (lf 83572884127876) (lf 83572884127876)) (node (lf 106114751783085) (lf 7527136367765052981292) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862863) (lf 972862191034384392) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391789) (lf 8560081971703559094304) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 7084324427007554584600) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 126450682986548) (lf 1581121) (lf 1581121)) (node (lf 57731273269289) (lf 5534689831825006821388) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408225) (lf 891813892698193962) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1630343) (lf 85767544340491) (lf 1630343) (lf 1630343)) (node (lf 8265006124671490523280) (lf 85767544537116) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13758980291) (lf 9372062994310682837068) (lf 13758980291) (lf 13758980291)) (node (lf 1153058409375531192) (lf 6051252713483388846100) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7600842271574581133446) (lf 123154631229492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532857727317475340) (lf 105558888153128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 65426780905495) (lf 5534653800828964536328) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195157) (lf 1044936278686892054) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 139646433148939) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416508055) (lf 918828887621337132) (lf 12416508055) (lf 12416508055)) (node (lf 141302345490593) (lf 8560027915313891016712) (lf 141302345490593) (lf 141302345490593)) (node (lf 3350935) (lf 8560181050895361425440) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 1035911484024455192) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288670369) (lf 918839882200711232) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 6272568601973985820684) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 7453376415266868084784) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 127557845844072) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 9150503878454858579992) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 1116998268757917760) (lf 1613893) (lf 1613893)) (node (lf 1657385143260479536) (lf 828753600296828940) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 221195) (lf 112155286634507) (lf 221195) (lf 221195)) (node (lf 56627600613411) (lf 8043699236229295472668) (lf 56627600613411) (lf 56627600613411)) (node (lf 647243) (lf 8486511200076538052698) (lf 647243) (lf 647243)) (node (lf 140204310257855) (lf 7231916391796985692180) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1543675923) (lf 1035933474257109003) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 119852807913512) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066907) (lf 7010429355525432049672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473693) (lf 828753601236353050) (lf 3473693) (lf 3473693))) (node (node (lf 119307280490633) (lf 1144040757645852683) (lf 119307280490633) (lf 119307280490633)) (node (lf 12752224426) (lf 9150620983040286703660) (lf 12752224426) (lf 12752224426)) (node (lf 57731273252903) (lf 855785093397463048) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 972886382169604132) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 702645114081869848) (lf 1089541) (lf 1089541)) (node (lf 53330676293661) (lf 9150593950447406153752) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687948871) (lf 119852807913544) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523817079) (lf 882806691430170636) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552966797) (lf 94562832187399) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112241161) (lf 8486511165991677591580) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231113) (lf 118756383612936) (lf 5302231113) (lf 5302231113)) (node (lf 3227907) (lf 972886381095862292) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122323) (lf 139647305891912) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 1144040757645852712) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701915) (lf 7305586267904576503816) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 6494001599448057430048) (lf 3309863) (lf 3309863))) (node (node (lf 10671595675) (lf 83566373699608) (lf 10671595675) (lf 10671595675)) (node (lf 1432213954964602910) (lf 136347495497780) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 131407143297191) (lf 8560172030501967134728) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 1071957877524906022) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 1116976279800709144) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 774704902646890524) (lf 123705863938201) (lf 123705863938201)) (node (lf 57729259986953) (lf 1144037459110920264) (lf 57729259986953) (lf 57729259986953)) (node (lf 206716307144808) (lf 999917873928060940) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 1400995) (lf 105557411659816) (lf 1400995) (lf 1400995)) (node (lf 6107619411) (lf 101166881923120) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 7305649325995941199894) (lf 3178765) (lf 3178765))) (node (node (lf 47830433718291) (lf 136347495596043) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318457409680) (lf 8265006130714777223212) (lf 97318457409680) (lf 97318457409680)) (node (lf 1144037465621479630) (lf 6493974564656153624584) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522861) (lf 999900283084193824) (lf 3522861) (lf 3522861))) (node (node (lf 1279038238836817932) (lf 8043555118842196099096) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 123151745466420) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500509225) (lf 6124985642184786214924) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424615) (lf 1044936280029069354) (lf 3424615) (lf 3424615)))) (node (node (node (lf 40133852274697) (lf 1008892087498440732) (lf 40133852274697) (lf 40133852274697)) (node (lf 2886000675) (lf 1116978477548339228) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 139646433149012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 208915397509228) (lf 7231844334202947633172) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 3288473613) (lf 136347495333899) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 1116998268757737512) (lf 97318390292621) (lf 97318390292621)) (node (lf 16644833497) (lf 6124949611188743929864) (lf 16644833497) (lf 16644833497)) (node (lf 3277079) (lf 8781532967083465801750) (lf 3277079) (lf 3277079))) (node (node (lf 1261025489527685140) (lf 1035947767908483083) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16577454247) (lf 94563772039212) (lf 16577454247) (lf 16577454247)) (node (lf 1013431976714764448) (lf 7010510420318724866056) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506497) (lf 1071975469308297248) (lf 3506497) (lf 3506497))) (node (node (lf 8117288054694580748428) (lf 864774696976515096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7121298999747529801888) (lf 1008911876090298432) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13503584176538181550126) (lf 828747003226963980) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408249) (lf 999917876343980080) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 118760007991358) (lf 155653)) (node (lf 1302559) (lf 83568521445400) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8043699256020504772672) (lf 1597507) (lf 1597507)) (node (lf 17114718383) (lf 828750301761896460) (lf 17114718383) (lf 17114718383))) (node (node (lf 79791760605864921497911300) (lf 1116978477548142603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11476983971) (lf 8043645193033766928412) (lf 11476983971) (lf 11476983971)) (node (lf 7315496973) (lf 1117015860944044116) (lf 7315496973) (lf 7315496973)) (node (lf 2089087) (lf 8781370836397368541204) (lf 2089087) (lf 2089087))) (node (node (lf 3288604689) (lf 105557948629003) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511117) (lf 119852807815208) (lf 103915728511117) (lf 103915728511117)) (node (lf 136354476007576) (lf 7305541231908302716936) (lf 136354476007576) (lf 136354476007576)) (node (lf 3490073) (lf 8781541974282720559126) (lf 3490073) (lf 3490073))) (node (node (lf 84122774184073) (lf 1144034160575987723) (lf 84122774184073) (lf 84122774184073)) (node (lf 135252279607446) (lf 1144008871808499756) (lf 135252279607446) (lf 135252279607446)) (node (lf 6913024067) (lf 8191102041038283653128) (lf 6913024067) (lf 6913024067)) (node (lf 3195205) (lf 8560036937906308562980) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597573) (lf 83571943604235) (lf 1071975471321563198) (lf 1597573)) (node (lf 12819095707) (lf 1035911484024717336) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 9371927879724791709760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007699) (lf 6494019602851450667020) (lf 1007699) (lf 1007699))) (node (node (lf 1400971) (lf 123151745089547) (lf 1400971) (lf 1400971)) (node (lf 10847144907794660253702) (lf 981870486714220572) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6375989323) (lf 9372063002007264231514) (lf 6375989323) (lf 6375989323)) (node (lf 1148553160883421374) (lf 891813891221798932) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3422740499) (lf 9060384840) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 119852807929896) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253801626) (lf 8191020976244990836744) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244321) (lf 7305703371390492999706) (lf 3244321) (lf 3244321))) (node (node (lf 6789122479188201341064) (lf 702645108243398680) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581245) (lf 981890277923356724) (lf 1581245) (lf 1581245)) (node (lf 108203214782563847118798918) (lf 999900281473581064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 828759099599880230) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 83572212269080) (lf 1409392645) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 85765396955164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 119852807929928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798679) (lf 1044936278015803404) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980775231620) (lf 94563637493771) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10920940892388331929636) (lf 94561490010152) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 630857) (lf 118757188919316) (lf 630857) (lf 630857)) (node (lf 3350935) (lf 1044953870738718740) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122309) (lf 1035940071326973963) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362477615) (lf 94563771777068) (lf 4362477615) (lf 4362477615)) (node (lf 69825364451415) (lf 5903651732698609958920) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457321) (lf 8560036935707285307424) (lf 3457321) (lf 3457321))) (node (node (lf 14698143899) (lf 83568655400984) (lf 14698143899) (lf 14698143899)) (node (lf 1564847) (lf 1008918473160097844) (lf 1564847) (lf 1564847)) (node (lf 1108013067185733798) (lf 972888579313844232) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3539291) (lf 972886382303821862) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 73735) (lf 73735)) (node (lf 123708011454617) (lf 8264916049926136627228) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663051) (lf 1117004865827684428) (lf 1663051) (lf 1663051)) (node (lf 141303956185273) (lf 7305586274501646270484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695883) (lf 9060384820) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 119852807651368) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531287650685304900) (lf 1044931878425788464) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3326221) (lf 7231916392896497319958) (lf 3326221) (lf 3326221))) (node (node (lf 10256777031044749778950) (lf 123151745466379) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3557187603) (lf 94563637723180) (lf 3557187603) (lf 3557187603)) (node (lf 1144036915530023070) (lf 972865489569316872) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3473717) (lf 8560145022098342395936) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 864774695634239512) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 1117012562409111604) (lf 106115691389089) (lf 106115691389089)) (node (lf 1949866) (lf 7231790286609372577804) (lf 1949866) (lf 1949866)) (node (lf 3408241) (lf 999900284157935664) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548871) (lf 3391869) (lf 909835988728627270) (lf 548871)) (node (lf 6375612447) (lf 1035911484024619032) (lf 6375612447) (lf 6375612447)) (node (lf 97322144410151951708749891) (lf 981890277923520576) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7449976881) (lf 8781370831999322030092) (lf 7449976881) (lf 7449976881))) (node (node (lf 684626317392527492) (lf 9060122664) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29139809902597) (lf 85767678918684) (lf 29139809902597) (lf 29139809902597)) (node (lf 121509793800333) (lf 1008926169741606998) (lf 121509793800333) (lf 121509793800333)) (node (lf 14093884496544902398014) (lf 6494001592850987663380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805715085) (lf 105558753935371) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580123788) (lf 139646433034280) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12765696389844703002650) (lf 5534689829625983565832) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244315) (lf 828750302701420570) (lf 3244315) (lf 3244315))) (node (node (lf 119307817394327) (lf 1117015860944044043) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622809) (lf 8265123224305089069100) (lf 16711622809) (lf 16711622809)) (node (lf 1900708) (lf 7231889363602151653384) (lf 1900708) (lf 1900708)) (node (lf 3227975) (lf 972874287541518372) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 112159246352395) (lf 8560199085085080240196) (lf 1204363)) (node (lf 14966841503) (lf 1008889885857857560) (lf 14966841503) (lf 14966841503)) (node (lf 112163408068740) (lf 9372062987713613070400) (lf 112163408068740) (lf 112163408068740)) (node (lf 111830139851395718072385586) (lf 972870987395973132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 42334217805837) (lf 126453166161960) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503581351) (lf 1144000075715477532) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 666607519896076296) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 7305766418486741418004) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 119852807815179) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 139646433148968) (lf 12819243183) (lf 12819243183)) (node (lf 14832853197) (lf 5903633718300100444168) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 1071957876719599642) (lf 3195173) (lf 3195173))) (node (node (lf 7969822190145161576584) (lf 702645110525100056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953559197) (lf 1144019866924613684) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777095) (lf 7305766411889671651336) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 855785095410728998) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 83571944095768) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910173) (lf 85767544438812) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457663250566) (lf 139646433149000) (lf 126457663250566) (lf 126457663250566)) (node (lf 17114783975) (lf 8781532961585907662860) (lf 17114783975) (lf 17114783975))) (node (node (lf 385035) (lf 981879282806915083) (lf 385035) (lf 385035)) (node (lf 10994466657705893576714) (lf 94563637493800) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510157841) (lf 101165808181280) (lf 6510157841) (lf 6510157841)) (node (lf 3383707) (lf 7453178242589612261398) (lf 3383707) (lf 3383707))) (node (node (lf 702645114753925252) (lf 5772050443) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288702993) (lf 1116987273641361452) (lf 3288702993) (lf 3288702993)) (node (lf 123710025195727) (lf 7231817306008113594376) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 7231916398394055458848) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236565) (lf 1116976278524985368) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325151) (lf 5772050484) (lf 17114325151) (lf 17114325151)) (node (lf 7047274569) (lf 1044953869933412360) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 1071975469710950438) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 864776894657298443) (lf 1122439) (lf 1122439)) (node (lf 8265006124671624773784) (lf 864776894657495068) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12175256455500754599946) (lf 9150593979034708475980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153058410315186360) (lf 7305604288900155785236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433759) (lf 119855827861556) (lf 1433759) (lf 1433759)) (node (lf 11068262641749675245580) (lf 139646432870440) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 47834326425623) (lf 118760812798026) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 891813891356016662) (lf 3260687) (lf 3260687))) (node (node (lf 10671546515) (lf 136348502523990) (lf 10671546515) (lf 10671546515)) (node (lf 12819308711) (lf 1035922479140896812) (lf 12819308711) (lf 12819308711)) (node (lf 123710025212121) (lf 6493992579054663139336) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244351) (lf 8781532972581023940640) (lf 3244351) (lf 3244351))) (node (node (lf 88521223348365) (lf 83568655499288) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171377) (lf 1144037459110920244) (lf 106115557171377) (lf 106115557171377)) (node (lf 893005) (lf 8191020978444014092300) (lf 893005) (lf 893005)) (node (lf 3506545) (lf 972881984928333872) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286739) (lf 3506557) (lf 1071965575314260038) (lf 286739)) (node (lf 4228112407) (lf 8043699234030272217112) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1144019866924777536) (lf 13624729795) (lf 13624729795)) (node (lf 893033) (lf 7305649320498383061004) (lf 893033) (lf 893033))) (node (node (lf 83572548509830) (lf 9060286504) (lf 83572548509830) (lf 83572548509830)) (node (lf 11611185285) (lf 1116978477548503068) (lf 11611185285) (lf 11611185285)) (node (lf 990904631520952460) (lf 1144037459110920278) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141304358756543) (lf 8560036929110215540756) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11879587985) (lf 981890277923356683) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 1117004865827602472) (lf 3288719403) (lf 3288719403)) (node (lf 122610379350219) (lf 6124985639985762959368) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375389) (lf 972865490777276442) (lf 3375389) (lf 3375389))) (node (node (lf 101715631349909) (lf 1117019160485757030) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819341467) (lf 8486511174787770613804) (lf 12819341467) (lf 12819341467)) (node (lf 1892455) (lf 7453277314084833198088) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 118759605174308) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 139647037456395) (lf 1044953874094161990) (lf 1597587)) (node (lf 35736342732825) (lf 9150566928849641881624) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 1035940071326974024) (lf 56630687899719) (lf 56630687899719)) (node (lf 958549) (lf 7305703363693911605260) (lf 958549) (lf 958549))) (node (node (lf 112710479126669) (lf 139646432772107) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727112241189) (lf 8486484144393913319452) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 101164197568520) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 8560172037099036901396) (lf 3162371) (lf 3162371))) (node (node (lf 945840594210685075) (lf 126450682888203) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040452267) (lf 1144034160575987752) (lf 16040452267) (lf 16040452267)) (node (lf 14832738461) (lf 6493929528659879837704) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 8191264180520473935898) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 9150287705672744402968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 119852807815220) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608413863) (lf 7453367386077380771848) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408215) (lf 118759605190694) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 1035911486239457304) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454623) (lf 1144000075715117084) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 1144034160575987784) (lf 40136939708425) (lf 40136939708425)) (node (lf 1693419988264583272) (lf 8781541968785162420236) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295879) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 1035922479140667432) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 101166210834470) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 972865490508840982) (lf 3260681) (lf 3260681))) (node (node (lf 85771907383428) (lf 126452897726548) (lf 85771907383428) (lf 85771907383428)) (node (lf 106114751766673) (lf 864785692092792876) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862815) (lf 8559982879317617229832) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440941) (lf 891813892027105312) (lf 3440941) (lf 3440941))) (node (node (lf 10477894764999764770828) (lf 774702703623634968) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356162593) (lf 136347495596084) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032777) (lf 5682263784414951669772) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 909828291207708714) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 85771235786780) (lf 1122313) (lf 1122313)) (node (lf 1335331) (lf 981870486713958428) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 119852807929940) (lf 14698520779) (lf 14698520779)) (node (lf 1040507) (lf 6125039689778361270292) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 126452897726516) (lf 1187857) (lf 1187857)) (node (lf 11068532859376786243596) (lf 981890277923356712) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104422856248672326) (lf 5682227753418909384712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162391) (lf 1071957876451164182) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 1008926169741606919) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577405095) (lf 8043699245025388494892) (lf 16577405095) (lf 16577405095)) (node (lf 123709890961569) (lf 6272640657369000624136) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 8781541979780278698016) (lf 3408193) (lf 3408193))) (node (node (lf 121506840682637) (lf 1116976278525083672) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695665) (lf 105558754000960) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523735143) (lf 6493929530858903093260) (lf 8523735143) (lf 8523735143)) (node (lf 3506547) (lf 972886382974910512) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 130856380727406) (lf 1106053)) (node (lf 10805829783) (lf 9371864807339775852568) (lf 10805829783) (lf 10805829783)) (node (lf 42336097181763) (lf 1144019866924793920) (lf 42336097181763) (lf 42336097181763)) (node (lf 958547) (lf 7305658327697637818380) (lf 958547) (lf 958547))) (node (node (lf 352267) (lf 5637472267) (lf 352267) (lf 352267)) (node (lf 56628003282983) (lf 8486421093999130017820) (lf 56628003282983) (lf 56628003282983)) (node (lf 647239) (lf 9150593986731289870426) (lf 647239) (lf 647239)) (node (lf 140203773386943) (lf 7305703368091958116372) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812111379) (lf 1116998269764829248) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 123151745450024) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 7231790284410349322248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 7305658335394219212826) (lf 3490077) (lf 3490077))) (node (node (lf 119309428007061) (lf 1144050653854679160) (lf 119309428007061) (lf 119309428007061)) (node (lf 12752224410) (lf 9372062976718496792620) (lf 12752224410) (lf 12752224410)) (node (lf 61029808365639) (lf 882806691161735176) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 8560181053094384680996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 83571943735320) (lf 872488965) (lf 872488965)) (node (lf 35736342700049) (lf 9371954879332323426328) (lf 35736342700049) (lf 35736342700049)) (node (lf 98530627489893313900199942) (lf 123151745450056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147495) (lf 891813890684928012) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 94567060275244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 9150593952646429409308) (lf 26940786647049) (lf 26940786647049)) (node (lf 647245) (lf 666609718516678668) (lf 647245) (lf 647245)) (node (lf 3252619) (lf 8191246162823429537812) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 112155823800331) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 864785690750517292) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 7453160220494521352200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 828753601639006240) (lf 3326247) (lf 3326247))) (node (node (lf 10537361555) (lf 864774695634141208) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 139646433034292) (lf 1581247) (lf 1581247)) (node (lf 135805189808295) (lf 7453376393276635529224) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391835) (lf 7305766428382346068006) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 1143997877296545816) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893777) (lf 7527046286976412385308) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028805) (lf 1144040757645852744) (lf 7047028805) (lf 7047028805)) (node (lf 136905775456473) (lf 1044953870201847820) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433745) (lf 105557411659787) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 4832264232) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 891809491497566256) (lf 5839151123) (lf 5839151123)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149))) (node (node (lf 47830836387863) (lf 139647037456468) (lf 47830836387863) (lf 47830836387863)) (node (lf 864788446912544912) (lf 8486367059599694495788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008928926708908190) (lf 828750301493461000) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211569) (lf 1044936279357980704) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305586188) (lf 8264916047727113371672) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1441187619047604256) (lf 136347495612468) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16712016103) (lf 6272559594774731063308) (lf 16712016103) (lf 16712016103)) (node (lf 3457383) (lf 882806693846089776) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134926016521) (lf 1008892084880637963) (lf 40134926016521) (lf 40134926016521)) (node (lf 3422871587) (lf 1144000075715215388) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 1008926169741606996) (lf 1679437) (lf 1679437)) (node (lf 2105565) (lf 7305631310497920057364) (lf 2105565) (lf 2105565))) (node (node (lf 139277) (lf 136348770959412) (lf 139277) (lf 139277)) (node (lf 95119232770189) (lf 1144019866924613672) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034163352) (lf 6272523563778688778248) (lf 15034163352) (lf 15034163352)) (node (lf 3293463) (lf 7453376400973216923670) (lf 3293463) (lf 3293463))) (node (node (lf 1261021641035644936) (lf 1117012562409111563) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16577454231) (lf 981879282807242796) (lf 16577454231) (lf 16577454231)) (node (lf 9445746397716005191840) (lf 7231871349203642138632) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522881) (lf 6494001601647080685604) (lf 3522881) (lf 3522881))) (node (node (lf 8117414157133615939732) (lf 8043645190834743672856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545776) (lf 1035933474257174592) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114718439) (lf 7305604284502109274124) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 1071975470382039088) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 891820490707484740) (lf 286725)) (node (lf 2214846491) (lf 83568655663128) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 9150503900445091135552) (lf 4765294659) (lf 4765294659)) (node (lf 140203773452495) (lf 7305631306099873546252) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 79791760605869319544422404) (lf 1144000076319801372) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93469629776035) (lf 9150449837458353291292) (lf 93469629776035) (lf 93469629776035)) (node (lf 121509793849541) (lf 1144037459110920276) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438225983) (lf 6125057704176870785044) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 270353) (lf 918839882200645643) (lf 270353) (lf 270353)) (node (lf 103915460010125) (lf 123151745351720) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 972854494452875272) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 999917874599149590) (lf 3522841) (lf 3522841))) (node (node (lf 119307280507029) (lf 1035951068658057312) (lf 119307280507029) (lf 119307280507029)) (node (lf 135252682260630) (lf 981879282807259180) (lf 135252682260630) (lf 135252682260630)) (node (lf 6913024035) (lf 8560036922513145774088) (lf 6913024035) (lf 6913024035)) (node (lf 3227973) (lf 828755800930730020) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 85770966892555) (lf 972886384317087812) (lf 1204359)) (node (lf 14966579355) (lf 1116976278525345816) (lf 14966579355) (lf 14966579355)) (node (lf 11953832472922519257092) (lf 8486511185782886891584) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1007667) (lf 828755799320117260) (lf 1007667) (lf 1007667))) (node (node (lf 1663115) (lf 123154631229480) (lf 1663115) (lf 1663115)) (node (lf 10847144907794593103878) (lf 1008892084881096732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 9150621011627589025888) (lf 7449731147) (lf 7449731147)) (node (lf 17249067257) (lf 118759605043220) (lf 17249067257) (lf 17249067257))) (node (node (lf 5570224147) (lf 9060401224) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 123151745466408) (lf 7449600047) (lf 7449600047)) (node (lf 990912328639266970) (lf 8559955857719852957704) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 891813891624452122) (lf 3277089) (lf 3277089))) (node (node (lf 7969714099905612644488) (lf 7084252369413516525592) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548461) (lf 1008911876090232884) (lf 1548461) (lf 1548461)) (node (lf 108203214782563847118798886) (lf 1044936277747367944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 7305703377987562766374) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 83571943997464) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919787536) (lf 864776894657396764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 113263053914246) (lf 123151745466440) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114800375) (lf 7453340366678639755276) (lf 17114800375) (lf 17114800375))) (node (node (lf 139275) (lf 94567060389932) (lf 139275) (lf 139275)) (node (lf 10920940892388331929608) (lf 864785690750451752) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5167980561) (lf 118757591572506) (lf 5167980561) (lf 5167980561)) (node (lf 3449251) (lf 1071975468502990868) (lf 3449251) (lf 3449251))) (node (node (lf 83418980732527781374738436) (lf 1117004865827602443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 981879282806980652) (lf 35737416605737) (lf 35737416605737)) (node (lf 105784551419033653416149022) (lf 6125012661583527231496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522857) (lf 828755800662294560) (lf 3522857) (lf 3522857))) (node (node (lf 14698111123) (lf 981868287690604568) (lf 14698111123) (lf 14698111123)) (node (lf 1564831) (lf 1035940071326974004) (lf 1564831) (lf 1564831)) (node (lf 1108016365720617126) (lf 8191264170624869285896) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162463) (lf 8191246172719034187814) (lf 3162463) (lf 3162463)))) (node (node (node (lf 188423) (lf 85770967089180) (lf 188423) (lf 188423)) (node (lf 123708011454609) (lf 8486276978811053899804) (lf 123708011454609) (lf 123708011454609)) (node (lf 99739700883462732043010058) (lf 1144026463994560588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303956054201) (lf 972859992816402452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302663) (lf 5637570571) (lf 1302663) (lf 1302663)) (node (lf 59926672416805) (lf 123151745187880) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531287650685304852) (lf 1071953476592713776) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162383) (lf 7305703369191469744150) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 126452897726550) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387172460461703204) (lf 94563771940908) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843297) (lf 8191075019440519381000) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 7305793446681575456800) (lf 3506485) (lf 3506485))) (node (node (lf 103914386186389) (lf 83567715975192) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 1144034160575987764) (lf 106115691323553) (lf 106115691323553)) (node (lf 15973564586) (lf 7305577262904345001996) (lf 15973564586) (lf 15973564586)) (node (lf 3441009) (lf 1044936280431722544) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 118760544862278) (lf 155659)) (node (lf 2080595991) (lf 1116976278525247512) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1008911876090396736) (lf 13356277955) (lf 13356277955)) (node (lf 909417) (lf 6125057699778824273932) (lf 909417) (lf 909417))) (node (node (lf 684626317392527492) (lf 3489988619) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88253503491431971867082756) (lf 981870486714122268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120960038027460) (lf 1035947767908483158) (lf 120960038027460) (lf 120960038027460)) (node (lf 14093884496544365527102) (lf 828753600833699860) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456909) (lf 105562445086784) (lf 11879456909) (lf 11879456909)) (node (lf 846771849111306380) (lf 112155823800360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12765696389844702937114) (lf 5682263782215928414216) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 7231844337501482516506) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462601) (lf 1144037459715145824) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184537) (lf 8486484153190006341676) (lf 136902151184537) (lf 136902151184537)) (node (lf 15570862244) (lf 828759097586614280) (lf 15570862244) (lf 15570862244)) (node (lf 3260743) (lf 8191147092427720228900) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 9060401163) (lf 1044953873959944260) (lf 1335435)) (node (lf 1318945) (lf 1143997876692238360) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 112155823800392) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 8560054939110678544396) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 136348502523944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 981870486714236956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 675614718748180488) (lf 13893198023) (lf 13893198023)) (node (lf 17249018049) (lf 8560145015501272629268) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 119856096297032) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 1008926169741606952) (lf 16040468655) (lf 16040468655)) (node (lf 14832853149) (lf 6051207670890045292552) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 7305793443383040573466) (lf 3227941) (lf 3227941))) (node (node (lf 7969822190145161560200) (lf 8043483061248158040088) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12684992669) (lf 112155286896692) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777063) (lf 972881982243979272) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 882806693175001126) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 83572212531224) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954589) (lf 981870486713860124) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 1008926169741606984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2089207) (lf 7453376395475658784780) (lf 2089207) (lf 2089207))) (node (node (lf 385055) (lf 1008900883591462956) (lf 385055) (lf 385055)) (node (lf 1342097980609806346) (lf 94563771711528) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 598033) (lf 792723702625468452) (lf 598033) (lf 598033)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761))) (node (node (lf 702645114753925252) (lf 119852807913483) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362477609) (lf 1144008871808237612) (lf 4362477609) (lf 4362477609)) (node (lf 140202833862875) (lf 7305604282303086018568) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309867) (lf 7305703374689027883040) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 1143997876691861528) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 119852807913524) (lf 17114325167) (lf 17114325167)) (node (lf 7047274537) (lf 1071975467697684488) (lf 7047274537) (lf 7047274537)) (node (lf 3342687) (lf 828759099868315690) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1237127) (lf 85770967253020) (lf 1237127) (lf 1237127)) (node (lf 8265006124671624773776) (lf 85766739230748) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410416455883) (lf 9371954907919625748556) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153058410315055288) (lf 7453178241490100633620) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695903) (lf 119852807651339) (lf 1695903) (lf 1695903)) (node (lf 11068532859376786292772) (lf 105557948629032) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641372183) (lf 122060287156318) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 118759605059606) (lf 3293455) (lf 3293455))) (node (node (lf 711652314142883974) (lf 136347495612427) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819308695) (lf 1116987273641525292) (lf 12819308695) (lf 12819308695)) (node (lf 141302345490649) (lf 828752500516749320) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277119) (lf 972886381901168672) (lf 3277119) (lf 3277119))) (node (node (lf 103914654638229) (lf 981868287690702872) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 1117019159478976564) (lf 106115557171361) (lf 106115557171361)) (node (lf 892973) (lf 8559955859918876213260) (lf 892973) (lf 892973)) (node (lf 3539313) (lf 7305793455477668479024) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 1044946176573243466) (lf 548883)) (node (lf 6375596055) (lf 8265060162915189489688) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 981890277923536960) (lf 14161600707) (lf 14161600707)) (node (lf 892977) (lf 8560027917512914272268) (lf 892977) (lf 892977))) (node (node (lf 1138699) (lf 4832165899) (lf 1138699) (lf 1138699)) (node (lf 94569074278532) (lf 1144000075715379228) (lf 94569074278532) (lf 94569074278532)) (node (lf 120960037978252) (lf 1117019159478976598) (lf 120960037978252) (lf 120960037978252)) (node (lf 140204310388959) (lf 7305676346494193844244) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 792721505079361672) (lf 1008911878707740736) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719399) (lf 1144026463994478632) (lf 3288719399) (lf 3288719399)) (node (lf 122610379350171) (lf 6493920521460625080328) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391773) (lf 7305649328194964455450) (lf 3391773) (lf 3391773))) (node (node (lf 119307817394325) (lf 1117019159478976523) (lf 119307817394325) (lf 119307817394325)) (node (lf 12684976283) (lf 9150593961442522431532) (lf 12684976283) (lf 12684976283)) (node (lf 61029942616135) (lf 972874285662470152) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 1044936279626416164) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 702645113813434392) (lf 1071975471858434118) (lf 1597603)) (node (lf 53328528777241) (lf 9371927857734559154200) (lf 53328528777241) (lf 53328528777241)) (node (lf 47834057990211) (lf 1117004865827602504) (lf 47834057990211) (lf 47834057990211)) (node (lf 958517) (lf 7453277316283856453644) (lf 958517) (lf 958517))) (node (node (lf 112711552868493) (lf 94561490010123) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663433) (lf 9150566931048665137180) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 891787500862357512) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 8781532965983954173972) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 136348502523976) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 1035951066443415592) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 828744803935240200) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 999917874867585050) (lf 3227943) (lf 3227943))) (node (node (lf 10404368998033204142090) (lf 9371648634557661675544) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1432179870104141854) (lf 123151745351732) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 135805726941383) (lf 972885280778911752) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 999900283486847014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 1116976279532273688) (lf 10000375941) (lf 10000375941)) (node (lf 88521223381137) (lf 774704901304713244) (lf 88521223381137) (lf 88521223381137)) (node (lf 7047028807) (lf 1035951066443415624) (lf 7047028807) (lf 7047028807)) (node (lf 1693419988264583272) (lf 972888579582279692) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187979) (lf 1116987274648551468) (lf 1187979) (lf 1187979)) (node (lf 1417387) (lf 1116987273641295912) (lf 1417387) (lf 1417387)) (node (lf 5839167571) (lf 118758665314346) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 8191075027137100775446) (lf 3293449) (lf 3293449))) (node (node (lf 85772108734596) (lf 126450682986507) (lf 85772108734596) (lf 85772108734596)) (node (lf 864788446912544912) (lf 864785692227010604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202699612367) (lf 6051252706886319079432) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457325) (lf 909828290536620064) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305635348) (lf 7527046284777389129752) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 139646433132596) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032745) (lf 5903624713299868942348) (lf 8121032745) (lf 8121032745)) (node (lf 3490145) (lf 118759605223466) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541666164741) (lf 85770967367708) (lf 22541666164741) (lf 22541666164741)) (node (lf 2617548835) (lf 1008892084880834588) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 123151745466452) (lf 14698537163) (lf 14698537163)) (node (lf 1007707) (lf 6493974571253223391252) (lf 1007707) (lf 1007707))) (node (node (lf 1140957193) (lf 126450682724363) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 1008911876090232872) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856248672278) (lf 5903588682303826657288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211543) (lf 7305766419586253045782) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 1008926172358901850) (lf 18143619768329) (lf 18143619768329)) (node (lf 16577405079) (lf 8265060173910305767468) (lf 16577405079) (lf 16577405079)) (node (lf 141302345441441) (lf 6494001586253917896712) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440961) (lf 999917875270238240) (lf 3440961) (lf 3440961))) (node (node (lf 103914386137229) (lf 1143997876691959832) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695649) (lf 105558888218688) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449927727) (lf 7305586270103599759372) (lf 7449927727) (lf 7449927727)) (node (lf 3252619) (lf 8191246178216592326704) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1044957171689521246) (lf 1138821)) (node (lf 12819112095) (lf 83568655761432) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 8265123235300205346880) (lf 46734143692867) (lf 46734143692867)) (node (lf 1007735) (lf 7453232280287582666764) (lf 1007735) (lf 1007735))) (node (node (lf 614411) (lf 9060401192) (lf 614411) (lf 614411)) (node (lf 10846892702916925472774) (lf 9150503880653881835548) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 778319) (lf 9371954915616207143002) (lf 778319) (lf 778319)) (node (lf 1153061708850118878) (lf 972874286467776532) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 3422724115) (lf 1116998268757737483) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 126450682986536) (lf 4228243499) (lf 4228243499)) (node (lf 120410684874907) (lf 7305577260705321746440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522845) (lf 7453232287984164061210) (lf 3522845) (lf 3522845))) (node (node (lf 119307817394313) (lf 1144050653250650123) (lf 119307817394313) (lf 119307817394313)) (node (lf 104466222497946) (lf 105557948629044) (lf 104466222497946) (lf 104466222497946)) (node (lf 56631493189671) (lf 891813890416492552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 999917875538673700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 83565568262155) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 9371981900930087698456) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 126450682986568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147479) (lf 909828289194442764) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 94567328710700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57727649128485) (lf 9371954881531346681884) (lf 57727649128485) (lf 57727649128485)) (node (lf 647241) (lf 666609718919331852) (lf 647241) (lf 647241)) (node (lf 3260675) (lf 8560181044298291658772) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 112159246434380) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 94562832252972) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690001951) (lf 972859992011096072) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375401) (lf 7305658338692754096160) (lf 3375401) (lf 3375401))) (node (node (lf 120407060603027) (lf 83567715876888) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114341567) (lf 112155823800372) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365787996358) (lf 972886380290555912) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3440987) (lf 8191210143922015158310) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 85770966990876) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938193) (lf 774704903452196892) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899512329) (lf 1144050653250650184) (lf 4899512329) (lf 4899512329)) (node (lf 136905775456441) (lf 8781695091172493295628) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695889) (lf 9060286516) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 112155286732840) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 909823890007081008) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301))) (node (node (lf 10256524826167014998022) (lf 139646433132555) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105564995960976) (lf 9150449846254446313516) (lf 105564995960976) (lf 105564995960976)) (node (lf 1144037465621479582) (lf 7231844327605877866504) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309873) (lf 1071957877122252832) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 8486276976612030644248) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 139646433148980) (lf 175926222913568) (lf 175926222913568)) (node (lf 16644907238) (lf 6493920523659648335884) (lf 16644907238) (lf 16644907238)) (node (lf 3285391) (lf 891813893100847152) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 1035913683047514123) (lf 40134926082057) (lf 40134926082057)) (node (lf 6644097059) (lf 864776895194464284) (lf 6644097059) (lf 6644097059)) (node (lf 5167996997) (lf 1117012562409111636) (lf 5167996997) (lf 5167996997)) (node (lf 2105533) (lf 972865490374623252) (lf 2105533) (lf 2105533))) (node (node (lf 2214731785) (lf 139647037456436) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059277) (lf 112155286896680) (lf 103915460059277) (lf 103915460059277)) (node (lf 136354476007576) (lf 6493884492663606050824) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326231) (lf 972886381230080022) (lf 3326231) (lf 3326231))) (node (node (lf 1261025489527685128) (lf 1117012563684425818) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 104465954029718) (lf 1008900880974118956) (lf 104465954029718) (lf 104465954029718)) (node (lf 1153045214564941984) (lf 7305658325498614562824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939724) (lf 8486367048604578218008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545760) (lf 1116998268757803072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911055) (lf 7453178237092054122508) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 8560289146082511536176) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 118760410644548) (lf 548869)) (node (lf 2214846487) (lf 981868287690866712) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 9371864829330008408128) (lf 5033730115) (lf 5033730115)) (node (lf 1144045712428351662) (lf 7453205258689818394636) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 79791760605869320014209030) (lf 1144000075715018763) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1351717) (lf 918820090991411228) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1117019159478976596) (lf 112713566560397) (lf 112713566560397)) (node (lf 14093884496544902529118) (lf 6493992585651732906004) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 401425) (lf 105558753935367) (lf 401425) (lf 401425)) (node (lf 846773498580123812) (lf 126450682888232) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232909840411) (lf 8190984947447971807240) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 1044953870872936470) (lf 3162395) (lf 3162395))) (node (node (lf 88520954929289) (lf 1035951066443415563) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 1008900880974135340) (lf 12953526425) (lf 12953526425)) (node (lf 15637979301) (lf 8781397851398063046664) (lf 15637979301) (lf 15637979301)) (node (lf 3162439) (lf 828759099465662500) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 9060024331) (lf 8560181070686570725444) (lf 1335431)) (node (lf 12819095703) (lf 1143997876692221976) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 9371954901322555981888) (lf 13758931139) (lf 13758931139)) (node (lf 811059) (lf 7305676342096147333132) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 126452897726504) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 1035913683047972892) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 9372063008604333998182) (lf 6375989319) (lf 6375989319)) (node (lf 17249067233) (lf 999900282278887444) (lf 17249067233) (lf 17249067233))) (node (node (lf 10134659219) (lf 9328836680) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 126450683002920) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 8781316786604770230280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326241) (lf 909828290133966874) (lf 3326241) (lf 3326241))) (node (node (lf 7969822190145161576596) (lf 702645109585575960) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548445) (lf 1035933474257109044) (lf 1548445) (lf 1548445)) (node (lf 108203214782563847118569510) (lf 1071957875511640072) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391829) (lf 972874287675736102) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 83572212432920) (lf 4630618117) (lf 4630618117)) (node (lf 87046201075363972785569808) (lf 85766739132444) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1035941177349128326) (lf 126450683002952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712130791) (lf 7305793435686459179020) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 981879282806915079) (lf 253969) (lf 253969)) (node (lf 10920940892388331913224) (lf 94562832187432) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 794701) (lf 792721503602212896) (lf 794701) (lf 794701)) (node (lf 3482023) (lf 828747003898052630) (lf 3482023) (lf 3482023))) (node (node (lf 86321931657363) (lf 1144026463994478599) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703017) (lf 1008900880973856812) (lf 3288703017) (lf 3288703017)) (node (lf 105785658228184424664121374) (lf 6493947543058389352456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 7305676353091263610912) (lf 3162411) (lf 3162411))) (node (node (lf 8043492070650799079562) (lf 1008889885857480728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2089151) (lf 1117004865827602484) (lf 2089151) (lf 2089151)) (node (lf 1908841) (lf 8560199052099731406856) (lf 1908841) (lf 1908841)) (node (lf 3244383) (lf 8560181054193896308774) (lf 3244383) (lf 3244383)))) (node (node (node (lf 319495) (lf 85765396856843) (lf 319495) (lf 319495)) (node (lf 7084274890716363292816) (lf 9150359765465805717532) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12175202411205714526218) (lf 9150566957436944203852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835801273) (lf 8559964871516177481748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433735) (lf 9328820276) (lf 1433735) (lf 1433735)) (node (lf 59926672416781) (lf 126450682724392) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308434414017740820) (lf 14497022075) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211535) (lf 972874286601994262) (lf 3211535) (lf 3211535))) (node (node (lf 10268893331) (lf 126450683002891) (lf 10268893331) (lf 10268893331)) (node (lf 1387172460461703188) (lf 981879282807144492) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510338081) (lf 8560009900915381501960) (lf 6510338081) (lf 6510338081)) (node (lf 3522869) (lf 972885282389524512) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186381) (lf 918817891967991832) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 1035951066443415604) (lf 141300197744817) (lf 141300197744817)) (node (lf 1654954) (lf 7453151215494289850380) (lf 1654954) (lf 1654954)) (node (lf 3457393) (lf 1071957878195994672) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3441021) (lf 999907981276201030) (lf 286731)) (node (lf 4228112411) (lf 1143997876692123672) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1035933474257272896) (lf 13624713411) (lf 13624713411)) (node (lf 7449944113) (lf 6272631652368769122316) (lf 7449944113) (lf 7449944113))) (node (node (lf 79174032212100) (lf 105562176487464) (lf 79174032212100) (lf 79174032212100)) (node (lf 10773096719422698307588) (lf 1008892084880998428) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 112713499443340) (lf 1117012562409111638) (lf 112713499443340) (lf 112713499443340)) (node (lf 141304358953199) (lf 7305658332095684329492) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805715081) (lf 105562176667712) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580074636) (lf 981896874993221672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12765696388194831515674) (lf 5903624711100845686792) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293467) (lf 7305631313796454940698) (lf 3293467) (lf 3293467))) (node (node (lf 119307280507017) (lf 1144037459110920203) (lf 119307280507017) (lf 119307280507017)) (node (lf 136352328261784) (lf 9150566939844758159404) (lf 136352328261784) (lf 136352328261784)) (node (lf 1605796) (lf 7231916385199915925512) (lf 1605796) (lf 1605796)) (node (lf 3293511) (lf 8560081973902582349860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 123154362793995) (lf 8560289157077627813956) (lf 1597579)) (node (lf 35736342749213) (lf 8265123213309972791320) (lf 35736342749213) (lf 35736342749213)) (node (lf 47833655337027) (lf 112155958018120) (lf 47833655337027) (lf 47833655337027)) (node (lf 2015442) (lf 828759097855049740) (lf 2015442) (lf 2015442))) (node (node (lf 81000833945388945089052676) (lf 136347495235595) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663461) (lf 1116978477548617756) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 675614719150833672) (lf 14966972619) (lf 14966972619)) (node (lf 17248821441) (lf 7305793440084505690132) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161207443) (lf 123154362794056) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 1035947767908483112) (lf 11745452199) (lf 11745452199)) (node (lf 15101305037) (lf 6124994647185017716744) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 8560172040397571784730) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 8264843990133075312664) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 5637734452) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 8560145008904202862600) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539285) (lf 891813892429758502) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 83571944112152) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910169) (lf 1008892084880736284) (lf 106113677910169) (lf 106113677910169)) (node (lf 4899528773) (lf 1035947767908483144) (lf 4899528773) (lf 4899528773)) (node (lf 2023655) (lf 972886380558991372) (lf 2023655) (lf 2023655))) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 11745468587) (lf 981879282806915112) (lf 11745468587) (lf 11745468587)) (node (lf 794641) (lf 118758262661156) (lf 794641) (lf 794641)) (node (lf 3211529) (lf 828750302432985110) (lf 3211529) (lf 3211529))) (node (node (lf 85772108734610) (lf 123154362794068) (lf 85772108734610) (lf 85772108734610)) (node (lf 91880723694654925561987088) (lf 864785691287486508) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123710025195679) (lf 7453178234893030866952) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375405) (lf 972874287273082912) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 774702702281457688) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 123151745450036) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 8560289124092278980616) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375457) (lf 7305703380186586021930) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1368199) (lf 85770967351324) (lf 1368199) (lf 1368199)) (node (lf 8265006124671624741008) (lf 918820090991247388) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893214411) (lf 9150621000632472748108) (lf 13893214411) (lf 13893214411)) (node (lf 1121531562716496056) (lf 972862191839690772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1695919) (lf 123154362794036) (lf 1695919) (lf 1695919)) (node (lf 11068532859376786292748) (lf 105558753935400) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 65427317907479) (lf 5460866824533992112136) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326223) (lf 999900282413105174) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 139647037456470) (lf 1253401) (lf 1253401)) (node (lf 16577454265) (lf 1144008871808401452) (lf 16577454265) (lf 16577454265)) (node (lf 123710025179297) (lf 972867688592605192) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 8191246169420499304480) (lf 3309887) (lf 3309887))) (node (node (lf 121506840682645) (lf 1008889885857579032) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557105825) (lf 1144050653250650164) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315497005) (lf 8781316788803793485836) (lf 7315497005) (lf 7315497005)) (node (lf 3359091) (lf 972885283463266352) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3359103) (lf 122060287705182) (lf 548899)) (node (lf 6375858207) (lf 8486421091800106762264) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1008911876090413120) (lf 14161633475) (lf 14161633475)) (node (lf 860209) (lf 6272640659568023879692) (lf 860209) (lf 860209))) (node (node (lf 106507) (lf 112159246352424) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 918820091528314908) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1144040757645852758) (lf 1695823) (lf 1695823)) (node (lf 140204310388927) (lf 828759098391920660) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1204243) (lf 1035933476472012864) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 5772050472) (lf 4228259887) (lf 4228259887)) (node (lf 122610245066955) (lf 828743704423596040) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 7453223280784909303834) (lf 3440925) (lf 3440925))) (node (node (lf 101715094446217) (lf 1144040758250029158) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819194011) (lf 9371954890327439704108) (lf 12819194011) (lf 12819194011)) (node (lf 61029942616103) (lf 8560081958509419560968) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 8560172045895129923620) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 702645106632753163) (lf 8560289158177139441734) (lf 7158066364012550996100)) (node (lf 35736342732817) (lf 8486511163792654336024) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687883331) (lf 1144026463994478664) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023543) (lf 972874285930905612) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 864785690750451723) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727649128487) (lf 9371927859933582409756) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 891787501265010696) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 7453376399873705295892) (lf 3195139) (lf 3195139))) (node (node (lf 29139004465171) (lf 139647037456456) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 1144037459110920232) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034775) (lf 7231799291609604079624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 7305649331493499338784) (lf 3260711) (lf 3260711))) (node (node (lf 10404368998033136959498) (lf 774702701744554008) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732696719620923834398) (lf 126450682888244) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 135805726941351) (lf 8191237149027105013768) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 1044936279760633894) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 1116976278524854283) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893785) (lf 7084324429206577840156) (lf 106113677893785) (lf 106113677893785)) (node (lf 4899528713) (lf 1117015860944044104) (lf 4899528713) (lf 4899528713)) (node (lf 206716307161204) (lf 8560199054298754662412) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187975) (lf 1116987273641295883) (lf 1187975) (lf 1187975)) (node (lf 1433771) (lf 1144008871808172072) (lf 1433771) (lf 1433771)) (node (lf 6107603027) (lf 101166881873968) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 8560009908611962896406) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 136348502523988) (lf 1237015) (lf 1237015)) (node (lf 105564995961004) (lf 8043645201829859950636) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202699612319) (lf 6125039683181291503624) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506477) (lf 118759605141536) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305635340) (lf 774702704428941336) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 119852807929908) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047028777) (lf 6051198665889813790732) (lf 7047028777) (lf 7047028777)) (node (lf 3514795) (lf 999900283755282474) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209157) (lf 981870486713761803) (lf 40133852209157) (lf 40133852209157)) (node (lf 2885984291) (lf 1035913683047710748) (lf 2885984291) (lf 2885984291)) (node (lf 14698504387) (lf 136347495612500) (lf 14698504387) (lf 14698504387)) (node (lf 1007725) (lf 828750302298767380) (lf 1007725) (lf 1007725))) (node (node (lf 2214731789) (lf 136348502523956) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 1035933474257109032) (lf 103915728511147) (lf 103915728511147)) (node (lf 136904298930329) (lf 6051162634893771505672) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227927) (lf 7305793441184017317910) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 1008926169741606923) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819161239) (lf 9150503889449974857772) (lf 12819161239) (lf 12819161239)) (node (lf 1153045214564942040) (lf 828753600028393480) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473729) (lf 1044953871544025120) (lf 3473729) (lf 3473729))) (node (node (lf 6936696433977169445004) (lf 864774696171208728) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197630113) (lf 981890277923422272) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523735087) (lf 8781325796003048243212) (lf 8523735087) (lf 8523735087)) (node (lf 3375481) (lf 8560181059691454447664) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 972886383914434622) (lf 1204357)) (node (lf 14966595743) (lf 981868287690965016) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 8486484164185122619456) (lf 46734412161093) (lf 46734412161093)) (node (lf 974931) (lf 8560036924712169029644) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 119855827861544) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 9371864809538799108124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 909391) (lf 9150621008329054142554) (lf 909391) (lf 909391)) (node (lf 1153061708850118846) (lf 8560081965106489327636) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 5570207763) (lf 1144019867529101376) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 136347495596072) (lf 7449468971) (lf 7449468971)) (node (lf 999920078253867210) (lf 7453151213295266594824) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178785) (lf 7305676349792728727578) (lf 3178785) (lf 3178785))) (node (node (lf 119309428072601) (lf 702645107438092312) (lf 119309428072601) (lf 119309428072601)) (node (lf 12617859226) (lf 105558753935412) (lf 12617859226) (lf 12617859226)) (node (lf 61029808136231) (lf 909828288926007304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 1071975469576732708) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 774702701744422923) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 9372062965723380514840) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821732469624815622) (lf 136347495596104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523800679) (lf 118759604977676) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046280383705464964) (lf 918828887084204043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57727112224777) (lf 9150620974244193681436) (lf 57727112224777) (lf 57727112224777)) (node (lf 794703) (lf 118756652048396) (lf 794703) (lf 794703)) (node (lf 3318163) (lf 8781541973183208931348) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 981896874993221643) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 918828887084269612) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825498701903) (lf 8191029983444245594120) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408169) (lf 972868789714862112) (lf 3408169) (lf 3408169))) (node (node (lf 14698127515) (lf 918817891967893528) (lf 14698127515) (lf 14698127515)) (node (lf 17114341567) (lf 112155958018100) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365787996326) (lf 8191246156226359771144) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473755) (lf 7305793449980110340134) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 85764591550475) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 774704903586414620) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 1144026463994544204) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775325369) (lf 6493929535256949604372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302667) (lf 9328721972) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 5637570600) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 118759067918384) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 972868789043773462) (lf 3260685) (lf 3260685))) (node (node (lf 84023517438318590189256710) (lf 119855827861590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105564995944592) (lf 9371810775139363586092) (lf 105564995944592) (lf 105564995944592)) (node (lf 9371954918371161129118) (lf 7305631303900850290696) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 7231979448788838760480) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 9150359763266782461976) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 1008926169741606964) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040681643) (lf 828743704692031500) (lf 16040681643) (lf 16040681643)) (node (lf 3309935) (lf 909828291610361904) (lf 3309935) (lf 3309935)))) (node (node (node (lf 79790579942186610048679940) (lf 1116978477548142599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11208532131) (lf 864776895999770652) (lf 11208532131) (lf 11208532131)) (node (lf 5167996941) (lf 1144034160575987796) (lf 5167996941) (lf 5167996941)) (node (lf 1810621) (lf 8191075026037589147668) (lf 1810621) (lf 1810621))) (node (node (lf 3288473609) (lf 139646432870411) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511141) (lf 5637734440) (lf 103915728511141) (lf 103915728511141)) (node (lf 16644776088) (lf 828739306377019400) (lf 16644776088) (lf 16644776088)) (node (lf 3408153) (lf 8191246163922941165590) (lf 3408153) (lf 3408153))) (node (node (lf 1261025489527668744) (lf 1144034160575987719) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135252682408102) (lf 1035922479140995116) (lf 135252682408102) (lf 135252682408102)) (node (lf 1153045214564909216) (lf 7453232278088559411208) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359043) (lf 7305658340891777351716) (lf 3359043) (lf 3359043))) (node (node (lf 8117414155484147122316) (lf 9150449835259330035736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595480224) (lf 1144019866924679232) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040911023) (lf 972862191302819852) (lf 16040911023) (lf 16040911023)) (node (lf 3473785) (lf 891817192172601406) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p35118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeda8d7c107093a034a398c6eb01a5061e39880b08117061c036816d003e022a8d6c32d06b943de03180d300c643da8d5c09b223146a63c386cc8d7f018c04e86bf2321469e204846aa1b30c6c86c51a58f121e564038794a347028c19380f0a343018c06986e5100a1b34041800522f543ee08982688f17034c87d815e8dd3034c37286e9100a1fd4366878b0102001c21d519f80de0ca4078519d88ba1342893c20f0132449a8cdc0dd233303bc1ac5197807602c287cd0f901a5465606e835ca323126403184092321464e031919188ae10f28c6d18d01a5463e39880aca31b1ba436880828ddf1bbc069518b832a13ea8c4c06302ea057a8c3c0d9230b03ac1ac51838da21e7a35dc0630d75460606986eb0fba1db41da517f81a61bac3ee876d077145160ba9144a2fb1b94069517ba1b60a7a3f8c80d0fe218aa8bcc3af070945de206842aa2eb066c0a5517380c60ac401f807ea2e305d407e82b5062a1ce28b7c0630082117c040516d840603640758685076e438e1e8835c8e73018c88187cb0e720a74009800521c5440e03186d50df6440a87cd0f9054545ae3ee876ca2d30b6c1aa50e78032034c87386b68e9b1f2c3a6516780da05b4113837ea2cb049c8b1c06d045205b23c2c7f50f094586140830a8f231dc43c8515f87c20d728aec12702a11cc639880d2a2b7015c17d915985020a52373c6e701a543a606990e90361455e89983dca2ab04341aa515380b644928a8c06301ea02b4040914f8da21b728a6c4d90a6e142a8a1c0eb22850b2e04d82caa29744b48a4c2c30e861ffa896c6312259451e1a283dca28b018c07e82070482057437b8722a28703641ae5131821a44c28a0c667071d44fe089835ca27b1e8c3b886e2a277016c0a851398e9a1f2c3705137821a0c041aa513586520d72889c09f021a0c0488951338ff61dd2898c30106b1195632a912f8cf21fe4406880a8e871fa43a146c98d921eb284ed09d0ad144b631c8654a257206c3ddc80d0f7544a61a683d48ff71ff43fd46ed8dda034a86ac7b70fae207a3d3c80d0f4d1a2e320853b0d1541fe08590d4902f206440b907e8117043c0c3808aa19343245c7512782424462361c1090d85449613f82948e93034c87387488e8f20143a3512380a20242890c2790b3e0a9288fc7f50e69447639186d18fea1b4288bc067056a445a88dc06502b9446603280d321f6059288bc03d00fd1b6e40386daa22b1b2c345511380ae02ea888c733221f201c3a450f9a1f21cd2883c067220d43d610281cd01a602bc398c6e5100a1b62361c09f009a02ea35fc79101a61b0c37746b58e621ce435a86bf0d9a1e3c87a510d8dd2034a35dc0d30dca1ba435a86bb0d9a1e2c87ad0f50105442e069843d0dd244263fa878aa20f09e414f5105824243f2881c07f00060572880c05120d51d6e056834f0db6201c3ad50ffa1f6034a87ed0f701a51bde3fa86f6a1f71bdc87cc7f50dd143de375908502b91d7635f875ca1eb001c21e50d5813e07ac86a46f3900a1bca879c065007e03f40ba90f180fe435e06990d70d991c363ee870ca1bf437c39850ef841a0572876c8050e6143ae035808a8e13201c3844787900a1e1a874c70921cf201c37350e58e3e090a37cc6f90fba1cda871c15d00fe438637990df900a1b32378c8070de1437635f8738a1b71ce406986bf0dd9436613c829ca1af201437250d580aa02ea3f3c6190d8f1b1c3f350d38c721a24868d0470ca5433e038840d0891433601190cb806a0a52864c5431711431e34486cb902e1b2c404c8090cf1412631c90488d931b2440050c5846a15a2861c0b3092941fe31c907ea1831fe43afc80d0ebd1b163fd86c50eea0f5285fc33b07a942f631984d509c942ee321843309e542e60778560a16f192435683890cd942d611e8568a16718cc26a87d30f521392858c23d07ad42be3d3880d0fa141fe339868a8ec30d9c33c907f0ec1195e3188656a15b1c5c3d4c7fd0f511ee63dc88190e2542ae322869e8e071b2438150a98f4a429e40c87b8a14b13cc3d287b190321ec2851c7fd0ec142861d58680a13f14ac239848ca13b1fec3fe87d2a1371a9433550998c6613542715097803e00cc215509585020e7a849c3bd0735424603581110115024603580908abb104c2ae508f88aa36f2846c3a5073d422e06c80dd0ab51da64028768a1130ea4340508781ba03b4134444580e21112842c7dd0df1420e2d7862ea103038c0748036a0ff1ff4407507d80e212b4222507b8326052a281c667033e140a83cc4b701e141de09584e0a0eb14bc2485073843e156a838c03302a50236087806b033a02323e2c8050f8909c6297849484d709c406c826aa0df1914336506d86ba03ac136408f80d60444047506b80d6023a834c11306b5419e089906587e20d72831c4d10f0e20143cd5061865a181a2aec0a5095a11e2223c071081a111a2acc55d01da156282fc67907aa202c4068772a0bb14cc82dc3ad0d0141662998680a0af142482ac6790f722064404505385da414633c87550fd22042827c52f0d014136095813103f5412e31886390ce6170c2e285c70be2412632a8689208f1fdc822c819102d410e318863d0cad410609881c6a07f18c432b862106c940f633a853709b2142281dc3490bda0bb2329c6310ca540e626184c918d5) (ReplayFast.packedGroup 6 0x186c945c3a30d014a269388954a50f0b541cc461b8c364a3443e461ba50e246404c809d25021c4c38e90a7251225e433a850f0c3619e2943c64d077a1a8429a928b0132027433a850d0f824a1c405528d8a66131c4a1528b92f24a26263852b12854a1e3198954a50b44bc32b52838d320e6a940c099012e49f293fc099012e0e9c43e927d8472075a93ad14d24ea1ef293dc14111e949e62e392778832162293ac7fb0cad49ce3578680a4e3135c287526f813e042c078526d803e0a52935c52b0a49481e1209207015949a602c80bc8f131b6c3c45267881211648d4c43d2352020a932c04300ca03dc930815d24c71bcc36c526183a202b292fc31707a60ed222fc04101fe0b0422f8082a3030c5c1e99180a4bb14c4100525b8082114c21e9259a352020292bc5290a5e071c00f80bca4ab013405e52538a3241022bfc57f0cf615e2928c0ad240e090a927c111249b014c835524b8426446a924c0fb008e120405852478d9a020a922c05502a1490e2ba8680a48314142ad523f8b6a18ba91ec4150c5d43a604d831d21d11bae04d831d0dd5437e86f829ea4774544215523987ee0fbc340523787be0d6a91ac32b02260f941aa52338a6e090a918c27523aa45ca917c113242d48b6366922b893a1e4a914c3eb0d01489e01d845d09020204912d14f015d488e1d681fea4430e9c1cf521f865a0d623b6c06d0ed948761f2921b865644fa90cc31f2219485e1f2835ca42b083c0d8521387c20cac1ae5211845641e2907c4050875483602f842aa41700cc2225209848602bc903c6db0e4147f625b91fca0f30ce483c52058966112a901d11d0485480620691ff896611128fec69b23bd47ee0188150a3f3090c8fbc72323eb1bdc0ae4e57890202ba726ce4d0b32395a8cbd1970db947ce2d5844ca3e31be415246bda10a1af28f7c6f721dd47b61828680a3d7199c2c985dca3d3103422251e58f261bbc366879123c9479e33384fea3cb020c8f1c007087547862768164a1cb1e4c87251df8672181a8eed0950529476e0e48152a3b3009c14a51d78da2020a8eac6cd23a743b414e51d1a1ba0a728e7c4050879469e25a80f0a33b1e6c2685197a23e0a728c9c3d1228918ae3db862aa3131bcc877517d86de18ba8bdc6790ef60f5a8b8c52f04d94546208862ea24f08443c9512180fe4384877506f8d4a41ba365c6cb0d0d445602790ea8eb70c5415780f9008a0b8c3ad50f9824e05b287ac17521dd43ce33385dc8dcb041c3725071804641c23adc0970eb5061e04b8186a1a7019c8bd506d80ce43e2824c6732229206607b90f48d7f128435f46b580d21ad240ac20721e5204e080919c902302748d3480f8642449a406c0692241201e04b9150900b19cc82447fd822641b20aec20702b91fd610391888fe7081c8b847e98936464a3efc097232d1f7602d82948fb719cc869408380c6020a03fc06300fd021603180848103018c040408780c6021a288c6750a21143633a850c8a1319d428441b1813206c214ec067053902c604b80b0836702640d941b7813206da21fc069087d10f6034843c815b025c0564467813a119a21dc0690875110e0348442888301a422041b5813206d2150c06705410a9603382a4853f019c14f42a380ce0a8a0b2c06502c9057e032815e82c301940b0416380ca058a232c09d08c911a604e8468815f025c05743678c6a0d9a1b4c63506d113a631984e889cf18cc27344e58c6613921b2c63506c90b3604d82cc88d7027423546878ce61a1a287c6750a1d142e33a850a8cb318c432c44e38c66138a344c6730d111a36339868c8fb31ff43ec47b58ffa1ed23a0c7fd0e811c063fe87008faf20343f94751901a1d4238ac80d0e291ae63fa86b88e5b1fd43964793900a45f2359c8050d651df640287928ef71df43bd47678efa1d9a3acc77d0eb11d163be87448e3b1df438e47058efa1c123eac7d70fa91f063eb87c08f6f1f5c3db47ad8fae1eb238dc7d70e351f363f487da8d832064360440b9032102a3b8c7710f991e8e3b887a28f971f2c3ef472f8f961cba3e4c7dd0f911c963ee87248d6f201c35b4783900e1e0a395c8070e5519e640a86789017204c33c47f3901619e23f7c8110cf11dfe40786788c571fcc31546c18fde18aa205c77f0815006636080188d7b1af400c46b98d72006235bc6b700311ace3598018a39b083c18e83b4a1b3019c86c50ef8242019487751cb80b641ea8e1c20523854726084804d21d5453633a914c8d1719cc3454479814a11e2061c09f018502fe04f80be855b01bc156409380d6024a05ec09f017902ee04f80ba8183027c060416d80da05b2820c0a12081071e05081c6889301c4224444b80e2112a83ec41320f9023e028808ea38f014c04651c58d4e1a028e1c0990236072c0d851178ec61d563f4875483f303fc88b41f783f219fc0fb51af862e040c1e9834e8dcb46bc2b386e5100a1c7c1a48244a38307ac02a8154a37f087c2b78268a37b15bc135444d80e211328ddc6670a011dbe2b7821f0ac11cd63e5876e88031cd43fa876a87f3100433e83f8a373084c39c47998ee21e62848c051212146de36c8707900a1c1a8dac09701f20b8c02280ac82bb04640b8815ca36704341ae51b1870e0d723b6c21b01e11d2606c80dd0ac51bae3a482cc81a7034c37587dd0eda)) (q (ReplayFast.packedGroup 6 0x223e450823d111d4ec6436814111b94ebe038900ea75b01bc036864907054eae2f98686a7530f449c953a787aa4e963bd8820a7470abc6cb527b875a49ea9d0c52d037e07ea9cfc92f108a08f4480539d82321e2a9cdc43311394e6634093978a6610aa9cacd57056e35629c9c0e701ae0d7279cc2b905823ce29a8c3bd07460ffa471c8e326a14e462968680a71f01bc0358e811ce60ae4687538d9d3e345415c8e8aa71701bc03683c707094e26038806d00d63bac6ce81751ea54e1e15a82b11f0d4e1615a883aa70701c40358d9d05623e429c0c07100d64dfe6ce82b51fb94df609f90bca6f71b4c3c684570876001c04053798bbe16f292fc20924bd0946035906b0126007412880f0a6ef0c5486946b58d6a0a7a9bac3a507354d96110818f02d946de07d8211039e141c72b91b726c94dce13a8323053d475e26891d70f3d4dc60298090a6df1e143cb536d896a11327a8c5b326053d0e7a882b51e854dae2fe85bca6d3121c9b3c40f08f14d9608d81cf03654d8e326869ea6c302ec05f935f874e41629aec507036d4d6e106812102c94d6603282150dd906060c0816ca6af0c6c1525355821241aa9a9c7a90ee94ad61d192b4a6a320d442581411081238e4718865027e21ba471c13d0276238a9a7c06f055a00b407841d78f72075a9a6c64b0d3942263579088a697013c04853498c3e188499253478c9a4c761df931ca68b0874964534388e6124a9a0c58b0b12017c38c533f875a02e418540c380b2030a99ec64726771ab433550dfa1be020a7eccfd91c860b7c7f25339814a027c83a5337827a42f299ac3af0d3d4cce1718e24a663191c33552cda59a15a2997c6bd02b94cb68228688a6571fe42f687d69cd339dc73481cd1bbd4ca61b387671006195a993c5f10d3d07660ec867891cf18c489788738baa194a434c5c70b15213626b84e4907320e4434884302822132434c13d0276239a41cc83910d204fc439532589ca4c8e1b393218ece1eba98fc01d005a0a5298ec6a90d411f9e3f387eea4cf1284933531b814a028c2f35319807602048a787dea62f095c1fe53158d921392989c6c70fdd2346468877ea623250c2714e09839e3822987c32f05060ab2986d16f2617438488d530986524c0a174c6350ebe1f5c1748368a60f1eec3e88568a60b026c18986eca60709fc15651a5a34a11aa980c06704ea1aca97fc11307e20d5297ec59f08814bee04e84a30f254be61608fb6a5ef0c8410b910c851b0ac413a828ca5eb043417c80bea5e718fc34452f18226087407852ef82264bb610f80f0a5d7117475052e9896a112a973c32706b14b961f883e31fd14b8e1eb87730eea1d7c3fd903e902f205c3fb52e189ae142a96fd2c901e202841cf52dd88fe11f46f152db8692417a96cc6190d8e1ffa92cd259087544ae895850aa5af00ec23f80aea5ab141c23252d38e1a1b7c05752d1841a04840d852cfa29e02b2966c7d510154b2e08084990f154b26051833101e14b1e08c81211ba51e2e032878aa58b0b7c13c82caa587017c01b52c18c9e18ba95fc31304ee0b7416552bd81de037495dc2ad004241aa47ac4ad11e943fe10390ff02c54ae61d782c907310d7e08680be86af0d7c06d8356a56f0ff40f78680a56b0eec1cc527b8a6602e41004999896e41820aac4d502a9265629d868b0ad21f5440f41558d1613943d4881c829f055400f814e930f106427149798c661fba4b3c4b70c0d25561c6866c9267124c8ad85e691eb104c22641d98e3a0762454c6350fdd186e499861b0992261a43ec059090e1c66207842a8c3724cc4aa88f51152265435586810e3222a44ca86ab1266255447a86810c66259c26a861b09ca0e9c93d887c8c37186c4cc867312871eb440548f58992261c47a852f0a5214c43de894312f221f43d4841f09ae49ec27352b189aa4a263d384e29153186c4cc88a90ff21fdc3d387bb208a4ac44a1928912f2255495584d32567138c20c909ea56322a43fd861b133218c433992af8bd61dfa956c1bf03fd4aae295863908e6147c2f085f10a6a1a1a954c58b0b12017c208842aa54f0b548465291a5221392952c25f07f94a4e2959292a54714b40df8520a52f1834343450d8a721432948c7ad251f200432b49198132027493884d70f7a23463d484e48f7f18e432b461b8c361a9c4c384c91265186e30d89870f7e25e429492908f7f1efc33a92970f82186c4c3852f128625542f5863310151efe94b87bf0eaa4a3c04b809b0d020e9446882ef06920e8c48c52a1874a1a0294fc63d0cae44cc1eb529d84ba0934078529b86920bba94bc61b130e23d4944897925234a4494b8942a53305040ec48a99152194c31e8966915317544545297898624ca948c61b130e1534948929388e6147a948c4730c36261c2a685230c5a1a841c98680a513026404e928891eb026404e8529252d186e948861b11ea21f4299929291eb4a4430d8099013a23d448c92810e26429c2f589430a564a5e9448978a52b0ebc1eb48f5a522186c3268099013a0ef4350853511ea1c4c853850d12f214ac94948f58132025c0ec88f502822552949c5eb12854a4630d928f8d021c661d28718a51b0b542f147198bda234230dc61b251a246438c8680a4ff19e430e86568e33025c04d927f074a1c6446888f50eaa0bc414488a8a51b) (q (ReplayFast.packedGroup 6 0x1fcca0f542180e201b477e541fa06215c47b6482983ca253c091807100d636f4a0a807100d6423c9e08dcb089e126c6da94190b0e35bc414941d8b0207b4340482980de01ac6c0827500da34f403086af0d4e1aac2b893931ac636541038105062a0abc414829d223e443441888330c221f6a414c315040e01841e9829d1052436aa0dc817225907b60c98025003607b40a554198052006c297842aa82b01ac6d053e3855e4dda91bc6450cd135ce037806b062a0c4c6b948c5921e0d2446250338bf61a7a0f2d033024601ac0f28e951b450796091894f20664f8c22a84c901ce035c037806d00d615bc2b5856d276e05bc0cd8d771a6a356c34081e51a920484a0a831b06420c546c48d991b1a0bdc91b5415889e01ac6cd8029003610ac23d882b00de35dc6d285871ada09d4082806d1a6a081c24d80e701ae01843c9878b0e3e10cc12290d307a20abc1ae8d8ca827039c06b8358a7e706fc1cd53e3a066048c038806b1d2a36729c5c64d271540ce4a78123099201c468c90330ade4f8c9f9819b277e476e00d80fd00e201bc036802508ae118477590111f5e081c2c38f9122e61b4c39291db04854fce9db8122a7c701c474a84571ea5457e22b8f64a06701c4012801b08ae403c7e1c19b02a13a560cd93b69a33009400d816f02a1253e9fb8d1900d63a544a78ebb889e36d24a7c4c9111e26244a7806b1d2a01b469e8d1900e2106484786590ff21e9c27384eb12c13a5622b8d1980e201ac68c93f71cd736f4691c45d204923361d688cc9a33132468c81228eb7039406b8071032609a413781c903d60f443ad8e4e9a33223c038806b1a4634646864d2380e201bc03593f31b3a3ebc23090110b0e4e0c4504d199b7a32ac2d0c5870b423e62686c07100de3f0a655c4612065048e2648123195601c40358d1d08c23af49ea806f1d1e161c2d08e889957048c038806b1a3a118475e8eb902024f5475d806d1cc601bc74784c901ae006c2b7856b0ada39ec10381750b0e3a24340803f04ea0ac48b986cf0da61cac392828f04860b6c0e480bb1bca07341708e6b072a3a52654d3d512a700a400d842a8247115c09146c1856a22822d0c2b11141048e0358d2312a6048c44785011a41048e035806f1a2601b46858d1701d20184a098d0f040e34849ea93e3093611540828667024610cc2d088050d82025c04e809919de347c686851b26d12016035806f1a26039c06b8321062a34648af8d148d83081c37690dd05491686035806f1a2609d42c38d1084fb09f413d86c0824701ac655806f1a2601b46858ca900c220b44b59417100a0c848869119221200540918125088616842ce9414900b01ac6938ca91009505e2cf8323221a442422180152231505632986c10fed504e2b78d2092a701ac68b89531a1e067c690495380d601bc6898d2300da342c038822d034a4fdc27b8455089e504c693859f12a6193c2e2541380d601b411681a50ad615b49ea93e30d0200a400d842b020a113c22a849b09ee05bc68580d7004a504c21989530b52138428b90750bce0bf49b054138be201ac0378d1300da342c6548061105a25ac9fd88059a32201434d896e92a7264c4a9896509d613c427386c90ca516a62d4862ea8231e348849085221a00340af53a3a746361240cc0991031503e1d5838ea81b0c8439c540b8ebe0da29fac0e501ae4fd2a04c19f27650796012801b03ca054a6fdcdfb1e1e073c7024dfb83a2072c6fd54078de6446aa02c07100da3b440b98e7aa807209c3c954018c721a1a9ffc4730bc14ff61818354a7f70c8487f53f9817212529fbc88f09f14fd60cf826ea7e7066c28053f1881211929f7c0e5004a4d7c0e353ed8ff21d7c1b24cf399e633d40e78d4299e707440e58cf2a7d7039406b816f04de4eea415c06b012e02744158cff090e367a9f4c82d0f154f9e6c684571fb93cfe9df8d9c911f01b44478f3f0cce196c0378382a7cb01c40358d9d08aa36929f1c07100d6349422a8d1c9e7f4f4479f51a9802e00148d453e180e201b40358d4108aa34e29efc07100d6359c22a8d5e9e7f4f7c1c58f3ea7bf4f3c9ef4f3fa7be3cfc07480e5213615829efd3df2759426e322909aa7bf0e2c42253a1874e4e829eec04101024f6e21287830d9d4f661d78154a7af135485d53b1a762248a9eac07127aa115c22e8eaea7ab01c40358d1d089e346a9ddc06d00d64eea9e8c16f09f6223a9dfc45708ba40129cfc789015d4cee324838926753cfe038806b1e7e40dc2308dbe9e7f115c22a8dce911f42dc9df93d1111e224c42280e501ae09bc0738f3f056a4e7c1ae8f4ea7a3223c9df80e501ae01ac85b826f273e358a447d3bf216e039406b826f27a24f3c07280d704de01ac6b180e7111e132448a835d27a70d346ca53d1a79e01c403684571dfa05d47b653cf899221429dfd3cf07164efa9e7c38b202d4f361ae8d90a7971d7c9e4c773278f0d341ee525b880a496a9e2c07100de01ac6be8f7f05763e929e1c2af0562365279fc06f00da01ac6c08edf02ea3cfa9e0c06b1b914efe07480e5277e1a942b053bf81d2039433686450ac14eee9dc93bb1a2e01b403593bd82e234d29ddc06d277201ac6ad53b9a77205d40bb8e60a77339dc0b98ece8df30a9437c8164a76f009400d8150a76b0e2413753b381ca035c13783ab04d1) (ReplayFast.packedGroup 6 0x2ba6c7c07100d636f40368d390232363c9fa806b00e201b469c83e31b56084c0378d7d07e2364418a8eab020e12f488c880f012e35340ef8d029b1f01c40358dbd033e363a755c19f00de01c40358d7d00da34e407280d7237e099c6df83f1042a364418a8107093a3a56416911889df01ac03884ef1b7936ee83a842a89df01ac0388549024601b469c8d9d09de05bc0b88d5f1b1f15d42b9884b81ca035c34083ed074e099a277c06b00e215240368d3909de212c2b78dbf042a1274411806b00e2048c0368d39023201bc6be8d9d01ce01848338d91062a041c87e484b89de01ac03885490aca048c6af81051a92212a6aec4c31091212e27f884b196f1aac82744ef80d601c42a48d9d024603a407280d70052009400d819f09de35742b585290a5e14c46df81c7085611e405e8d4d1b6236ec6818cb5809646da277c06b00e236742a4819f1abe01b469c84f70ada36fc27785490d4e1abc0358071196e32d407380d7279a185430892850fae246c4cd881b07a61a226aec12300d601c42a485651abe04143408d4980d601c40368d39040e01848fc807100d6074468180d70036072468fc3a50175346e0e89208918b006c01391ed0529212e425807100d600a400d88490856107c6d8454980d601c40918d9d0a920e2c035807109f236f22a4c06b00e201b469c80e501ae36f4280888f0a924ed46af454982e2159c42841239a3e1524038806b118a152468f81231a35351e038806b1aba113c6af4d1b80e201ac6808db108b63702680c4550af3113c6dc4123a7aa15e40cd8123237508ee2278d0083db113c6c741239a3e15242bc807100d6048c6a3823b1a36357c0f68d1c9a3708ec035844f1a3607b46ae4d479a3e1524685c07100d62312091cd1f0a9201c40358123118b3674402c44f1b3516861cb8d488247347c2bc807100d6048c74a8d1c824715e42a481230477009400d853122ea4f52091c1230a92347c22884ed04751146036806b089e34da11dc5491a3e15e40918eab08a21a049ea86a70d5e1994253820b12de25ac2e985a104e2243c41680e701ae01ac030819b109e08cc11d8875282e4fe40f187db06b623144078d4688a301b40358451100a342c6a0819b284e199ca07445180d6114474a8d1a900b13b4253820b00d6163c75b88051a4a0e9ca1348058cfe01ac030801b004e199c74a8cef100a0a5404b80f721121cc41c7908502de058a75bc01b004e0c1414a4eab9a3e15e4037806b1aee3a546894e8f856a1ce268fc45d1a3d07b60f692429d1305d4901807e9cc70b8c0584d1f88ae15242bc846100e2401481386671d5e066c27f493d874e1a022a4c0290036152421545a1898624f22a4c5a10af2009400d8fc30a9132a6037806b020a355a4bac79508cd1b969c983f387e648a22a4c1230dca129c2d0857900da01ac22b84551a16349427685490aca159c2818d0e8a9301ac4ba85871a2213342a44975812e027467784871a3d1526035806f1a2609d4402806d1a160854030910d0dde447c3b88549054a1a0c07480e700d6164c2f986071a4d1b962d08579024625d4264807100d634742308ebd20f639ec654807100da398c0358d1d02ea3aac10a810100de3a3c030847b0dca37942438eb725f61b342c391731d111b96038806d1cc601ac68e81751d56085424e810100c2025c01d8731030e1c94372824527523a6a83dc07100d634742308ebd204b199c0cf84fe9d5701bc0388e8f062a0c8474d8eab20170f849c949758b423a542bc494f81ca0094417c3a7038d20a63b383688eb7345c22b8ea28b43048c3ad84a70052006c215847b0b4201ac2bc853500de01b4012845708aa4f9468b8d771a6a20ac414821509da356c0828567105e15f433086a702a201840b793fb12d650cc4b7482f80d601b4a0e8d348eb715e409180711d4620a47a985670eb520a60ca93b68eb701ac0388d9d2712476c7a945a18af2048c0388029003619ec215852f0a5612149f785a108ae3a8c8058f25276e141c0ca89750ace3d4a2d0c06b0052006c215867b0a564fbc242852f1a2e367c6a493b70a0e06544ba85671ab515e62bc81230a6a01c4a0a94310eb620a4417894f1a1a32ac7b6845d0ace1684812482f8a6a1d6c4148457283d20a607280d703de064c134475b804a006c2bf853120f515e6091806f00da01aca1794310af2253c25388291b2a34f46c08107062a113c2768db5105a161c9ac8d6f21ba09d4157829c8af3505422b80711956343429a806d1fe63bf422e8101093a0ad418a8215204a161c7cc803f0af21d6c7b68567105e20522bcc0e501ae01c403085770af21abc0c98267039207ac727809705c6463a860c65321820d9aa1ac0ff056a0c543c9878b0d9a000c03f5433a82e1f6aa18c0712862115c75c543180d63482a17d42f282a0fae1f59392a85f50bca0ac071282a115c806482988ae20a2a17c68107e64e4aa0fc06d00d6358c69e8567283b13b44b0494f80e201ac6de482980e201ac8478dca824720a422b812283cb09d414e41238246253c0f28829283e01c4806845d204a5064a0e542d84ea0b6c147542b8636441aa14c2b12461509e012801b02a55096a1180ff00e201bc7bf8e1b007e0b8c3ef914f00fd508e19d82b52789507e357941f08ae01c49c98ff2a83f115c686942100e2)))) (q (q (ReplayFast.packedGroup 6 0x7240ef92151d91106e036807100de3b742c38ed904ea0c540cf80e501ae0f8c13381c9053a1ccc36d8897083637d244bc2e3015912e6277812305fe1524038886f1102161c681819f007a01b4080807f0d9a1bcc25c93851dca046492592e527ea15bc7fa8849842a446a25cc0711102161c2a4803d00de01b476e8fa5023201b4038806f1dba04040cf882300c2340c03f86cd0de6225c7dd831704261e4c25c8499109250942438fc0912f01b4038806f1dba0f8c9fa856f223608547e24881833e152444081731046225c1f193f50ade11840b9807100de01847e38ff7206e0c5408081f9042a48b244bc88100e201bc2308fc71fee408418a8101056a46e2440c07100da1184780486f89de01c437084ef00e20bfc8128d228e570d241ee46e188ba1184813454987e24e4a260c0e501ae14cc8b8441b81ca035c0cf93f504ce0d3e2b9857503e21a0217fc4ef024601c403782ff1ea63cf41a78f4d0836504c2a483011e6e0ac406b801b017a1b9444b8531098222822a4c0710dca122c395441b80e201b4768811900de3cf409a9405007a0184014801b1c0a025c07a86e110de1b7405680af05b611ec2a48f3722e609d436786b7083610ac7b2486f80e2381407a806f1e7a04d4a02803d0da201fc8b982b91e6e3dc42c3872b88ba3d92370c0711c0a03d40368ed1023201bc79e8135280a00f407380d71bf61cac7b082130642492c39c86fb05621cd479b83b507a20d5416d82f50dc23d1a395c0e701ae01c41f083971e8e45a4370c06f00e23cf413c831b01ea025c03082cb0e961d3436886b90dc201fc8b987df05723cdc20d8f710b0e3d921a7c12300e201b417f8ed1023201bc79e813509de50140fc83150d9a1d1c379924b1ec20d3c3958e051bf60e5c9628f468e57048c27782ff00e23d4c1a781c9026a50140378f3d03f21b34367872b21da0c5415a803d01ae006c05d886f08c23dc2437c06f00e23cf4a02806b00da50b479b82fb10763d1c0d291eb220d0d3e038806d1da2046409a940500de3cf40fc86cd0de6492c7b086cf0e561b6c01e806f00e23cf415a80ff01ae00a400d845d08c2457c7b8858708563cdc23d8275015e0a3c70282db05ba122c05d8f47072e0e9c0fd42ff824613bc01e807100de01b407e8177069e0bfc43782071dba3b9422e8461099207e415a8ef71e021b3c369872b0e4a091c036807100de3b742c38ed904ea0d24147486f89de048c0bb80fd007a01c4037845d08c2132412187230da201fc681886f03f23efc2c38fc690df01c47f685871fed20d6038806f27023eba17fc34f05fe13bc07e8123007a01c409a80e700de01b441a84c910de3ebc7758d8f040e3a24298925d270649cc89b486f824613bc1a7845d106a21bc038806d0052006c77b93970dc921be08c9193272520d61a784ef024605dc09a806d00d620d40d284ef024605dc41a845d08c2352427b886f10ea220426a863d0ca64a243fc434f824607440e484ef02ee03f403880d700de01b4030801b08ba23144718eeb1dba37d477b80bd0176122c24382db0dca3bec7728dbb013a12640fc82b50d9a1b543c9875d045e0d3a471c0250392039409184ef08ba118446281c703a20bfc03880d700de006c4718faf1c363efc7e38e13017a02ec37284871f4a3f0404e84991c8e3aac1cb8d031efe3eec18b88149c8f384c3728587060d238e09180e503920094277845d118a071c0e8807111c638ec7238e130dca1fcc7194e138052006c295842a9abf14ac24848e381ca00940e384ef00d6048c09a80d700da006c05e8d5f1c26068c4714e138a561b926afcd5f01ae006c05e845d00e2121c3f98fec9abf36ec103817701fa01c470984bd1abd384e04e8e8f1fe136ee038831506420c6c7f483971f9d357e103811902ee03f46a6c06121f923160e581c902ee03f403880d700de01b4030801b1bf63c6c7928ec91e5a02f4103848b090e3cc4372809d09323c8c0fc831521ad0bfe277812300e2035c037806d003619f433f82ff0afa353446281c9039611746dd8dfb1e363cb405e80bb090e0bf41828f311e4a1b9478f8f15013a12647648d0306362052462c4ef024605dc17f867f0cfa16042be8535118a35342b280fd007a01c4036845d1b76357c03f86d30e4a090c10382051d91357e1d583ad01ce035c6af4dbb80e200a400d894f1a3e146c6dd8e469a9b19fc33e82ff0afa14d42c084ef024605dc0e883a7118b20d427b886f10ea220426a863d09e61edc94742ff9b1e0bfc091813500e223140fb8dfb1a93132443c48c58cfe19f427788c50992228468183f31a910bfe277807100de347c6a68e1b09920bfc3608e3285ff01bc0388e1b0cfe039c06b83f311420d5415882ff1c25363e277812302ee04d4036806b03464f3a6a6c12303a2347c6a684ef02ee00f4264820701fa039c06b925110f23a2416d83ab1abf0d542a48d029a9b048c038806d1bea13246a64d1f81ae006c0f38d1e9a9b07441d388789a93039c06b93fc9a07508c03893c505623e222a4c01b23b113be038806b024636742778dbd1b1e357c2a4856500d601c40368d39040e04640b8815f0dee1c8c37e877101ca035c0128105048635240e481d10396340c6a681c724ae1414340856d1b7e12742a24dab83a236aa755c0d700360bec05d4dab81ee) (ReplayFast.packedGroup 6 0x25ac0af86f727f61e2c3918315048a20d636286588e5b00a400d842b08f6126c08c806b00c235849ef809d0812161c6aa8049003309d400c879908cd1a660fc83e30992258427693f689df11ec215423b83da00a400d842b03da12e424286e503da121c1ed81f900de01ac11d809719f233f422a8d090b0e33dc1578826847707b4243848508f60f8c1ed84b9033e07e4091813501ca01ac012823b1ab233d424d93df020e13bc10a820d1aca350c28d894f0402071a277c04300d601bc6ab831500c2061c17185871aa908ee0f6848708f60f8c1ed84b9033e05bc091811903f20394037806b00c2009410384ef19f233f424d810509920c5411d869909da090c68381c919e61b0628d81c689df081c0b78123008603dc2648d1a898b19f406b801b074a4d8211dc20702061e2a0f6c1f907b6131403584ef03da0c541f184b9033e351c081820702de048c08c80610d8208ec396844f0992091434c809b1b16456c2c7472d83f2126c396482b8ada15ac340472d80d60f6c27781f903da0f8c25c819f1a8e0f4c360823b098a0c54081820702de048c06b80610036113c2648da90e5a090c0e481cb0176352c16d83971b1609e4165874d26091cb603091f68d8307e41ed84c500d613bc0f6831507c612e40cf8d470206081c0b781230232018404b81d10d32132412146998e461c7c37b87930862057a277c3db07c612e40cf816f03f2048c0358d47040e504c9c9858f05b60f44180823b00860744265c0f7240d1316037806b089e35ea260c4e10c5d0f8e0fc845707c50fb60e881cb1bfd0f8e09181f9026a01b403583ed07c606942608431109d13061f6806b024604d403683e3034a358c25c8823040e046403084c1020a43f2260c06f00d6360418a83211b2a402c6d643e387da12e40fc812300d6113c24d8db50d821304262821307c636b2262c11900d6018487e8097013a34146e1848712a5130603580e7020e132a1f1c06b03f2113c6da83e3283208346a8839309dd0f8e25c81f900d6048c08c83ed09360f8c26084c501ca035c13686990d8208b40378d8100c243f410a820d0992223c6a889151312078437288ef1142365415792e28d8301bc0358d8101ce0c54265d0671b29130603584c0898b01ac07280d707c609b434c806f1b020184190821321fa130626584c5020e25046ca84c10dc91a6604b80991a0a077c6a843e380de01ac6c0806107e20f8c6ca8dad062a041c10990fd070e208a2d0c7d50ef10fb603581f91d7601ac09181711ac605bc25c80e501ae00a400d83ed04d209bc9d983f527311406316838487db048c25c806b02e2358ca0c850107ea0fb43404501a83201ac091816f02e2358c07280d704ce0e9c277c1f900d6126c0378d810246046425c86810dca15c46ca8dc9062a041c10a84ed1d2912e6091806b097213bc28081731b411406277806d1dd913be03581f900da13bc22b8d3489df048c09a84b9277605bc0fc806b02e6342c27784ed1b4615bc9e8850089df12e40918135277605bc07280d709de4fac13394190aea24f2277c02900361684277842a8b4312e409181352776097c43a813b11d113be25c8123026a4eec0b780e501ae09a4299806f0972048c09a93bb02de01b49d9868107d20df225cc1f9024601ac1ed844f27ca366c25c80490b0e35b225cc72d08f61b0403583db024601b469a811903f2126c2278d9b09de085427686991b1a168437a86db09724f940378d7701ce035c03085871ada09d435b84091b3e1214243923919fe03ec8b480b08e5b01ac1ed81f9089e254c6cd46c187b601ac0fc844f1b3620ac23d89528d3301ac0368d3500de35dc18a810727d113be25c83db00d607e422a941500de35dc038806d1b4615bc264888f13120df41d784ee8b4312e41ed806b03f21154a0a812300da34d408c806f1aee01c49258d99051a368c2b784c9111e2624277d41b131a1a6c34c8da70b3e17144c244b987b601ac0fc849b024601b469a813500c2068c6ad8823020a13248fa806b00da34d4103806f1aee0184391910d04860c8418d81cb1b3216846c4441b8052006c245842a87b7115c0fc42ff8812119a146c21509da057a0fcc07109de0a349df84ef00e20a340fc8461202107e6091806d00e20a3477584ef02e601bc7d7810103f21b348b985871f2107e614684ef024601b40388eeb02e6046417f841b03f215bc8078215280d07e6277828d00e2048c0368eeb02e604040378faf00c20f6c8078215093a12e47ee8835062a07e4a0186cc89730a3417f84b901ce035c90b44b980da01bc1be43db851a0bfc03685c700de14d444784c9131212e41ed8549875e0df21edc0711fba08b47ff83e5122a0f6c8998658897313bc038828d099201bc3608fae883701c4806828d85fe01c42a4828d1fe60a34437812309de01c407f942102e6106c68682b5062a161c9188f98883701c4655428d90de048c27782ff0a9200f4038806d033e22042c38d03097205cc03c8ee51db2106c77a828d1bea238c46281df02363b22146c06d00e201bc0b98edd033e00f406b8061012e0b8c69181c9027646fc1468eff0e5a127497b4d2384ea0c548cb8896918b01b4038806f1dba0c540cf806111c6077c4628ec90e1a026410784bd0e61238e07280d70036099c13480bb0ae64222462c06d00e2)) (q (ReplayFast.packedGroup 6 0x168a744c1412179398e0a08e578c7a4a42723c4290526163a709d0a306cd38262f992f29c0b10a424a4dff80ca43fa4d7c13f028226ba6fdc59910dd37d62e485f310dd37161c3837c9b8719cc3eb87f92259237600c88dc9b7705046d6486d803221b26d6c4e91b574c841b449238032248a6d4c23d1345367e0a082391cf9366632286a09b2708641364d8f89ca362e314836683b318cc0a081d89b1319cc31c92849b0f44bc32c4d858a7621ba6c1c10123ad35fe07b92509af7083c87446eb841e1baa1edc10307b5212e07b884a9af304049bd4251821e09426b9cf391e85358603392f69abb0c741dc46bf82021afa450c09f114135660228e629aaf08449ae4d558a564d0a6a8c4a925f9353607d8e569a930cac9784d47808649826a2c0fb244d350e18e82ca9a771284408480d863e2032403c03b100d341e2968d0690a312644284d37833a1ca2372c2250dc934d611286c08837043420d4d31808636aa696c32d20cd060610d81809a5704b49b2415d80ca05723efc0f50fbd34a61d19092995f1aa46574d238d4a48da68fc04d26a9346e11292529a1b1a948554d0b8b3e1ad2683c1bf0a45341625b8d03866603c2680c6730cea260a67ec33b07fd1b26364904299eb1fec3294cf38bb619ac1b585be85df41441774cf18c7a194a657c3bf26c51ba6374800100224962150d1a9054132b60ba940c995703fc35a4ca9a1c202024c4c0512249261616e91ae8d6b46a435a4961896e08ac34d855e92a709e49ab494f8d4e1a824a0c05b02a50fb61f68e091e252456321863d0c82329a484c1130afd23be22b86e091c7193c2de48d58b92175458348c19182423a466c11106b923166e588c188ae32aa411c03b10452286035810920f1225e13a832105392206084925490f303ec24f818690df18e4868868690a3101c23e8464907716ac9b6482381ea4b3c03f4729821e024a372c4af0a36157a281c4710bc1131616a830689730ca4156441b85f2091e02c80ba8477014c87541f984d2422413341ed8222024a091c09301220374014c023088900660fc80190052115c036806b1a7900a6036806b003212e40fc823b0052115c695850327c100a60fc8457003207e4014801b024610ac0f6412382460064036806b083633c40e8822d048e08ec09a8d4908a314cc100441b80d600640368cad195e08ec25c81f903da106c22a93e10992199c37289891a6619643fc86150fad091e00c81f9048e10642298450848f12e411d940900da01ac00c81f908ae34ac1238d3687d71b641f1c77d08cd091e035801900da01bc69784b903f2048c24d93e1099204142c38d2d009209d41f58d33062a0f8c6788d1f048e34a41d681cb10f10f8e264812303a20b8c4668d4887b7074444b4247848e035c036806b00c2006c68f80bf017634a424381f1023634ec6958409040a439a123c06d00d6026c04c8d31072a34a211dc01907b601b403593e103f207b411d85871a5908ee036801900d60f6c25c81f903da50649f086670246091c11d8d33020e115424d806f1a5e01840248275055e20ec4568827113a0c54219842f0c7a4ddc14f86530e661fdc40086b70f621c0c08f817d041613d2123d3e128321594036806b0052006c0cf8d2b0856161c23d8d2d048e1b94699424780d601b40378d2f04ea05bc18a82af07c601ac036806f1a5e0abc13a8049020a035c00d86d90e3e1ca46d5828f19e20b6c1a480bb0392091a1f1d0ed27360a7a0f6c45708a100660fc8457003207b41f184b903f2131427f472d83be02f2262c06b0cce34021f9c687208e195a00cc1ed024613140b88d5d024613140b881ed09922144a0c8823020a081c0fc845508ae12e4073806f00d611ec425872d1a1236142438dc710de365c00c83f3009244dc6b8486f82e20c54460401983f21024035845708aa01bc6c2812302e2081c08284c9109634240f688230936046425c80e700c2365c1f99137003235c2425c0431a351cb61f184b90cce07b427f469984ea4f8a262c1f908ae07b41f184b90d3213148dd93de898b039406b8029003609a49d984c527311a660fc81ed07c612e4a0c86990aea212a34cc45723ce4f7a262c3f527e908ee1f9838e83db0f8c09184b900d600a400d819f07b607b426280a7047619eca0c8e1308564fbc2998cf31a9108ee11d81ed098a029c014801b092210aa262c1f9024612e41f183db03da08ec24d819f00de01ac34c8ca91afe33e4264809d083613143728d74898b01ac037819f1aae081c0b78119098a057c3c586f7062e35cc3918d790486072c1cb8d44898b106c035806f033e355c0b780e901ca13b46c1872d062e0c646bc8d870d3615842b684c50d011cb610388a08d33048c0fc84b907c60f6c0f6823b033e1cb40f6802900360f8c34c842b024607e41ed823b2832124427b8455093605bc08c806b10de13b444088c1013a02646e28d4f0ada347c34048c1820a081c24d88a182323532440c1f9024604641f1816f07b607b411d849b08aa1a6427b8029003610ac43784eb09e2506420c806106420c5419188810dfa0572440c1f9085e11ec248845509361e644408957114201ac2f688d508ce179c17c8d929143186495887e29103194c3fc87ff10061e9c363877b0c3217b41ea84e311824224484486f820a081c2b28061105a) (q (ReplayFast.packedGroup 6 0x51c47d182b91b1951ee1c5837ea8f331b42618c5892030064480834d112551de26f8520a817502c3f154758bd619529c4c38f271148a6329912d2451325e31d8c96a8e30adc1608d76a67f0eb416a933f037e0e7a99fc2d50bc6179c258933f08f2105ca385473869a1f9a99fd46f05aa179c05285e3075a02e42998e47267e11c4186832d05220d7406b8113006e06ec0fe547185aa0eb494892c123be0e62a37c2d5256951b631e89249177006445d546b837e1492a34c2e31045519e7f08611203551960b99428a8c7193c2df54618c7a1952a2fc4d709aa3052a09d4131011515e32094570d0d44ae320854309b244ac34349558d5613dc4aa545d8c82431aa2dc3a7079606e41cd51d989ae47628ebc4d723ad5076a0e9042a8b3029c1005457a1aa13d2a0ec7f90fee20043d387b10faa507240bc639102d51560d79274a8a706fc85454518ea21dcaa27d13d09a1465e8cb877ea89b08b439547bd89b21ef4285532da65a1f826ccc6a51b3250ec2ad544b816e1142a24c38b0cd53c8e09f877f0ec21ea47915447827e20a2a22c7d728871dcc3955441a29a14dc11e9306a87f14e429d8a28a5ef14e497b543da85a0f52930c7d7075e1f8c9308d0ca8771a9468684b71b3147ee01091fa8f7b1ef427a5439895e156a8d3c071234d50de0df9342a86714dc2b45431a47a11326d6c13f1b5950be09f9172a59f0e9c96750478cae411c344542d8d8e1dda93ac63d24e95096325869ea84717c41d78d0ca8430d241a38aeea83f0d345a7541da17a13d4a0dc1710ad136263188d88a8330d241a38af2a82f0d1c30c541586921f9aa09d0a70a1519c627d86708fd71f543f5540f869250261a68acaa80f0d34567512f883e44baa02c38b0cdd432e865842aa8070dac1cc5385a70a1492a00c3490c314ff61a68fe0a7f700c401a84e0a1d304fc8745399806a4e629fbd3f727f32d641a68ad0a7ef0d241a38af4a7df03742b0468d8fae206c34653ed883e42629f4c28916614f96359878108494f8e29a86a0a7c317c429a9400a7bf14d434e52e1847a0f7282ad05525c14f560fd81ff021602fa942c021006a10aa30fc61f225d49fe93f876706ca18943109284a7a331b420f8c58a79f17742c453cd884e163a9e2c5ed0ca9381629980b71c094eee1a382eca7670d141ea53ab9a3e068a9d4c09f014a12429cdc01910894e6601884c08b8311142e053978d624d7a9c4c16d06f94e162578560a7074e0c5f2853717b94e0e29d853917ad4e061a38ae4a6870e9c9a1839b043a07ea9bdc5d30baa2b6a6c3c6311b0d4dde05080a307394d9625b9072a5970274965535d84de07f29abc34d13951d8631a8760a6ab0ef41fe534383f607fc085826ea4ff200c93f532986920f52990c0ef0ab54c461e38380a60b174c32c510580ca44126c5cd8b0a154bf62ed866ea5ef14ec60a51db8776476a979c28906c94bc696c912ca5cb170c2df92e3896a11127e1c4d91f854b3e0df9294a58b40ec3aa877707a94a561e3839aa5230f1c1cc51a98cea46a2947c7d724fb1dcc1ee5273847248e40ed52618be2186292bc3af20bd495629d90c4a4a70b8c1b452518d4a40923dec7b50f7942b635290ac9c27384c30e86252651490e02a80ba9d573aac32c52398c6a1c5c38e90a30cf218941b3523789b23252709c6311c2548c63189284a45b18e431e8c90a45318ec31e8c968cab18c432a5227a13a195a90bc289166d384e805877f0c42384a904c2d10619481e83e85c0a3f30f0c1cc51f78fb216928fac34520bd47ae324862ea3b70dfc1c2838702d9476626c8b788d8b1b1432951d789b231da8ddc4d5191d46e633f8494a18714cc86151b78c661f5a8d7c13f09c946a626b912ea32f428c3108364a327042c05d518f827a27d28bac4ed1bd545ce99184e8a2e31a646ec51698a761a1a8afc22d252942fe1d790be918b1edc3d6864109aa14ec4625157850e162a380c7750e0205fa89bc51d0c5d44ce0758266a25f18cc98850ff8c6643fc4055125827e269a883c3af209143fe3d6937ca1d34c8c9be50d78f5e1c140bf50d1847208cc4f750ad8c8a1a72855c4170c5d20a64148678a1530e8c1dd839aa1270504792508f80ae02f2792d3491e490f6638e877b04720e948468399035e0ebc93e83d9014e0cec185507b89f23eca83cc14126923fa2827c4df038a148281bc7650ece1eb433c862309cd40961e3864d0d4140866c584e6a01718d494250058a764b327ffc3c507313fc684683990446071a7f6d0ad21793fa675586569f9f18243434fc38a8614227e0c6a51b313efe00c89349f7700644804f998c6218d447b45a18b420f727c4c033004605427bfc6ab0d013dc68ab8656849309240784f43878e3d0a7b2c7c11e8f207c3434f438c9a1a8a79ed05524e13ce632585c49e6f0e04798c221025a071a796c2870b1d3c9632b8d8f8ff21d7c3d38d8e9e4718a42724f1f850e3c6e20c858e9e2b40f485490bc9e274fb432c4ec98bb63b22780c23903b53bee6d584e49def176c2c44ef59286139a76ec6671ab53b6631f93aa9da30f141c04ec98c8e16f275dd0a306d13ade29c853b18e526d60a0813f13693aaea0587f8918b138c22784f29183230446249a5828204fc4d24e6389aa398a74ad0a70f9d395e26a8e56902f205c32b4e8f8866) (ReplayFast.packedGroup 6 0x266c49788c512ad2176024885b111e25aa42dc649009224bc32694da906701c4036900d09da3bb2412c92f1236223c322891f0a76243a024c841009220cc497890f0a76193448f404990660124326895e809324bc4198049047224bc29a88250a7618b432692a311090126419885b10820122412c62d254621d2024c637125e195c401877b07ae0f7418b82170c5a14d43fc8715104a0064318806b00c2127408387930d9a18541a6927f2016384c0248083196232cc9fa8cb8904b4a04412485b906624bc326911d11d120ce419892f108218dc07480e50cae1fdc822885b0c9e19342b0885d122e3b6448f485d90ba193431b865710021f54a6288850fee1ec40b788c91302136493a84f521de4b4437a485d8c6e195c326886512ca20043ea94c502de039c06b801b004e205c1f983b3076217c4475889f11922174946899710c1232631692a2913f039c06b801b004e227c464928d132f0d141448355052a3e32475c6570fee1ec43fc87bb09b249d481e84f50132126488248658c6e195c40087d5298a18b447e8865102e0ebc1d392a307365154475496590061dec11f810707b9136e08c84db09e9216e327885b1bea2592419c83301ca2104328806f004a205c1d79388906720cc42dc64d12dd20ce42080d701ca09bc497863701d201c4037806d00d6193c3268997123e158447e883310b608f400c8ed51e823dbc6b28f7102b2166421b8173056a03fc9238eaa931b14b4a1b48f3837e22761d3839a90a70064492484181d203943268561108224bc4c688f30c9e214c1dd889c90a71944038806f00da01ac012801b02a213f47e48f051b9240c476081731bf6214a479c63712de256c1dd84d5113a507442d489d80de01b46e248418c9a2102412d2a310490496092811909c92106479895f0a6a21044c686370c5a4a8c43a892f01ca035c037806d00d6009400d83bb06fa0e1c44e94df029609a409d82351a1e3fa41588e7291e7263449790430ff21e9c29d895f0a6a210431692a3110a23cc85e895a91e705044ad488b89aa13ca420c64d125e23a407480e500e201bc036806b0ac223f429d88f31dfe36fc7e294d910824ebc0ba8f6f11160fc415a8ff4a9b301c41c3900e91e724bc47488fd0a7603a40728561131a194447994e500de01b477088e9070e5362a72c92f11d223f429d806f01d203942b084fd1f9123ce6fd864f11e537ee2cf8dfa931b24bc4c688f711d2223c322911d8a7623f24c6c64d131924d607e8241223a0202462c07100de3f2481894e5103e231449a54e3925e536c07480e50ac2255c012801b10aa054427e813f1d81263649786491336536c07480e50ac2255c4b5807100de538c7e4903129ca206c4c687a726fa2152a72c6370d0e167c3278992a9c7192427c498d80da01ac40d881f0f4e1f5485e8569026a08b41c381a292bf24bc4c6853b0a72257aa70c01929b9537e42d853b109d5376492853b126d536e4cd853b12d5232694688c8a9b301c40378faf09da3ed2980c17302e2359a923c03f2602491a98ad3150ca5535e95887f8a9ab01c403794b8a50f0e94943492f803224baa66c5d5068e17b497854778b72522a1edc04307b535761078d5ca6ab1aa49aa546b8a5a51aa450c22b114113161d284c49ab303e46ac4d4781ee351aa08c52d28ed06060938180a56f1924355838b299945b6192916ca1fb019487e527d87564ada8c0c20923014966032941099e7191c6794d7988ba010404047f582ea35e422b90850fea00540019258a4a7494c174c67705ce0ba493e52538fae1dfc3b990a324a60f721a9c35306a203c2a69c05d212e0532a68d0972909533e3538645299b13dc33654cb80ba10aa968c70925a151d62e49474a9930feca63c32d25dd4d561d19354a98b08e42b44ea59d4a36840b98eec9ccb028404f8e64a98718b409954c18e161bdc9ad52218142028c91054bf821202fa699c17702e234caa5ec7090d9d132e0218209099552ee2db862e8af714d42bd54b98c9e170a9f4c2910b154ef601b81bb0735325e8bc86c4922b245464b437586ea18ba9dcd3b91ab64ef468b535d8142028c1cf5333a7d22f8a7e6c67d04013e167e693331f09399606a80df26b91b960528e648abf157c37294b784560e6aa3bc1bd28ed52d62b08522a9670c9c19685e2a9633e4c71f82e31fc152be110816ca933162ca4c94ad80be16226a6c0471a9949b6018926c9ccb103c01b4dc38c62370a69ecd3d1cfa34840ba8e649da700343c94d3da95a34f40bb8ed2a95b05c40b98d62a957105c23c5167a2ce0e0aa54cda11fc20ad47d954a783220e128ebc335055946ee8eb91bb18f9529631692e4a94700f404054878bde0bca9c3d4871ada4e1c7be54a185120b0aa4fc383293b04bc317549b88aa11846ce54998bce45642c5549582ce0692a43d495290d525e00c8892a9170cdc15650478c72411a1f9c63907e550d603394349d6f3adca45549585760abc6bb498d931a260429b896ea92736947f282b51f6d524626c85432175523e4f6854313d5400e8018fe107a63d5aa46c1771b19522e63a854318f550fea1f8a2f0a8628aaa44ca35145b14dc51654879f464e1c6c646e980d21ba2a42c05d02a1520e324837ea90314c47bf547f825618baa3ec5750d61095606e80ed04dd092612a8248a8e3))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2a4a1d0bd0c66250a8f0c4e123d5477e2f692da8dc3171c22c86e09ef70ae416082bf1ef5463605180a1211945e62b085290a4905360cc814ca26f028c05083c7074144d60e68242a20b028c0509104a23b028c05083a5073944161d1839c9dab192c76a42d1874a44141688398a20b00dc0e2839aa1af00cc16a928d0bce423425881c508f1429616a83a5098a0c3408680bc826f0d8c09b8366a07b4c3c2f150318672178a805c4b123bd3fe62648bb09feb062c1c04fcf8a3641ca0b0c11902c109ee13a827b06c93f26105884a9f8b30ec0a08a8e8f031e1c3c04fbd820235e27d4c28110813e76554813f14f13e660868200935727ac4d5814114393e36a1f948914753e0e32783849e830ef4a1d8fc11a1a0e8c35494c926a93c2e2fd85e29dff51fc01b4eed86fe0e0c113949f02d93b861de83fa9dbf0f542f893349dab17ec2de4eab8bf632ba748c6750efd33ce3528cf31a1939fe25b94c69cdf11cc6834e59896e12bc2f04dfb844a52da6e2cdc5274635c26e2cdc5056a0ac47c74dc59f060aec7d44dbf86c20d9a6b2c06301fe0c4c3984d51874e0e6269fc5290a62071a69cc40708ce34ce9b784249a5f0134a5f4d19a13213548524d0ba26e0e7a655c6330c6a27a24cdcd0b133632aa685c1d1195533b62548d0a997303d40414cb38b86181a658cde91cde073473e4cab9c06072c6fc499b839e3c2a48fc03f123d265e1608086932700fc0404981856a3b7a4b7cda102ea3bb24b5cd9502ea3b9a4b2c03b0159052ea3f814a92bf12bc28d936692b7115c75e4957895e4d9a4a4c2830b5a0ab2497c505038d247e15d807e92371024250843c922f00ec040419b833634cc68a417182e2377a487c1cd008a02ba47ec3ad290123de54a8a8f0a722a32475c6ab0b0123a62ed858a9193044489a48c5825a52ba458c10f04dd22b6704834d274d227e196919520c117e625585f8910b11cc935487585520a52432d0d709d1218638287ae90bb12bc23c485b88ee147a42ac38704ae0fe2420c05f0dc920ce40d92969063535c3df482d862a32aa412c1e3038d205e031918c8fe716cc22346bd836652f4040468786e650c22cec10f0b01152625084090875150608d8205036514fe0968d3489d708548f0423f9a62498c0ae419b82ee05d472f4193875e4f8a0aac0ff010503a6036806b004a006c0a88d3c80c34e2c024c049032603a40308687125e05542ce90430fee411403788330d1505560c9815501d104963c2842480c301240c980e911d204940aa896f121e1efc401877b003220b4497807100de01b4035806102de252479281390286066c2a0853f09d60f5c82383d5047e0c643c5910d22121b440408d2f1aa234e2275c06f00da45e20cdc06f00da45e440b4125809204920aac65109f90496072806f004a476a074c0e90fe625aa074c92f01d223dc47e853b111d03a609280e902de064c02494e302de039449780d7111e14ec0aa826f123e4fac11e866711624e3c09f895a82ab0e2434341259a3203a60c9892f00de01b427580e9026a066c092888f13360df41d78154824b538449740e989d6064c07480e50ac20124497854900320494a6e888e824b067c038806f00da01ac0308f991336536c41888f712ae1af44128387040e246c11f891b12ae13543208831115a2104345881b103a20843d387b50ef60f5419f812509e6213e24d90fc908301bc419c3af294d209626a864100e201bc036806b09ea515c69f8ee11dfe1ecc254859f01fa1e9c92d90988d7b359473f8f411ede3b5401e81390d791526275892f00da01ac0d1822d0fe6536c4cd806f00da15a43e790450a921a2a3f9c92f29c2223a275c825125d064e07480e50ac224bc0c984eb0fe5209642a94df111d1fce036806b03523a94a6f901689d7064c07480e50ac224bc038806f00da167433987f30c6218e43df87f7208a214c29d868b278240c47e48f051d820c842758dfb0232084c0b9911b04fa47c23f9c59d032603a4072856100da01ac3f9896b0716213c69e80e501ae4ed23f9c92f00e201bc036806b00c214ec44793c120623f247828ec119da20c401e8173023221540d2822d12ae1af627586410a7619cc2b487d10f9e1e9c822827d21321a2c20286bd2495167600c89368327064c4b78135125e01b403580250036256c0a890bd0f5a1e9c40087d10b3a06ac11688330ad116764b790430716266a0c9c13501d203942b0892f00de01b4012801b004e054c0a881c902de167429d93c1111e3f247829017032600647ba80fd104a0c843f994291ff23e7414a82db0602201c72c48258a76205c0aac15512ad1676012801b02a224bc09a804911d225242ce8f2529b60e2c343c06f00da0e0a2cec88f1e4a25aa024c64d009110e631681bf25460e9c941404990ba012442d888f1f3218dc4cd86730872255c26a84f30f661edc3eb881f1f9d10e642e885b111e0124420882501d203942b0859d0c9e264c21c806f00da3b84430899b11ee20c4497806b12ae538c0b78687075e0ec41d9837d27ea066c7a08e91047e04e487e4687932a05547de822d026a0dbc0d1459d90ba216c4478049133623dc7cc892f12ae135433988310c6e01843278993086e167c2ce868728ae206c40f87a70fe21f5485e812506c215a40a1932e90c303a40728561111e) (ReplayFast.packedGroup 6 0x80c8818dd7007e448403f8dd30d9a08943798deb274613b49ca8de4a20720546f78cef01fa3784a818de508b21ba40438deb0d9a089437990f51ba53b4e67780fd1bc2080c6ee82c122061cd492f48158c1e33bc07e91751ba608946f584ab102a080c07280df00c6548c15f8dd71bbe09fc1b9862f02624b0c6f1916f261a3b4c36655239bc237ac07e820322061cd48b6550381d616e498146e981fa080c06c80eb08b213b425386e9062e0c746ee8ddb26db0bd41ac5175902a33bc8ba8de5095243da8bac81519de43dc2528de7082603b422250f78242026410190f6902b0c941e28de0805b0a0c6ed827f1bae00b4013936d0b7220548ba8de4a6db0a0c6ed827f1bae00d4016802726da37942768deb1bd212dc908869b2a061dbc08a55218b724db2a8fd4b51bc10a8622c82b90b320a82a8ec16f223637a4103819f1ba9546e2578deaa36304441948ddf236207b2a8cc5871bc5545e98494f11bad5456089876caa2718bc8a8812f09c1544624c840708cd543e2ef8ddaaa1b003488d460f8c1e3772a85c21300ca1be48869119223e004c15246f9801a003c37c5507aa16374240ac5ad1bda037406c80db01aa205467794fd299120562dc8de50b5a37b4079803f08b20afc04186cd0e8e205495f8ddc902b205424d849f1bca16e46f748158226375407986f30f0e164c04d95071bca1fa400a8815019a0c746f083771ba205d488d481580c620543c98dd10412542e1bb8de0aa0f00fc2d98ded08c2531c2c986cd21da541c6ec85b90b6637bca84c60d1bd9541e13b831b05620a7aa81d50501e6044467781131baa540c6ec80db2a123794a8382acaa13044c6ea811119de05d4103809b00c603cc22b87f509da264c6f586cd0da21e4ca7a831f1bc247f46f75507806a037422655058932126c6f388f51bc9540e0ba831b285145e6115869b0bbe45e42b155018f1a42140b154ff8b26181aa7ec06b022203c2a7dcddb29f30bd41ab54f784120c5c3c954f581360c7488654f38312377aa1dc49b0932127424f8de51bce37ac6f780a511ea39fca1d8ddca9e30ac46ef83711bb14b0e8a892c2a9df52f46ef5171a9ae45c2a76c12d02d945c6082822d081201a424c809d25a237744a491710f2e4434104820b040e08146f08deb1ba2374c24c86111bde11ac2828f3112c24e9e1d3925ca5a337a49688ddea1c7438c122517189321024884843d0b2615240828069013a25248b88deb0416159c27687930e6237446f4879b0f92063c9d388c50c22036c06e8dd31bde181c28386830a8d45c68b88207040a37446e9818d118945c64a48069013a126408286e70f2a1e4c6f49493093202748918dd722e23794a76856526e2024c6f180d901ba49069208850a2e348142c985b322e153b624c879b26e2378c96e844f09a125261888313062a0c646ed8dd9129237baa6bc44f1bc6014ca57cde9292602428e8c2af04ea0c5424d8069020e037425b84b11bd6379c04e91d11baa082c2b38793221a1e6c88493a7089e52ba9d3c49b09a2152496e84ed047606346e851d1a97e4744a6b41e5a97e377408382bb007e020c36690ed274e376418a81e4a74f52fc6ee8107057600fc04186cd0f0e125ca758def096e12c46f58de7013a15242768dd11bd2062c46283771ba6378410793a6a9d718446ee54e9821e33bca5f82bb007e531aa71c28304fe538ca73c3a9061953961f08ddea9c70a0c13f88c90611538601a82a9089945d69089174a3a347443c754df9a6e37a2a6ed13f29b70fc46ef54d98c2237baa6bc54929ae3744045c21b0115535e2768de91bd606742b784faa993185c6ee54c78202020aa5fc457089e33bc6f491c71bc552f61b88dd0a96f0dc46ef54b586d6377aa57d24d1bc5529e6f494938342377aa44c10706460ad4676c45719d94dbe2cb90df26dd51c62c9831521be468424d9455a0fa379286fc001001e437aa24d07d1bcd50fe04e8499234150ee2d594378c2e37b2a0ed30f1bb506466ef81911bd14fd6049818d831a377a9f5c1a122453d1622784571b6939a62b38f449337266c7344a77874a29da9f1cc11150a05045d453c194f6289a5a0d3c11682297409f8a54968304ec09e8b40a783275c4d08141139d4ed6299848ca75f120423e8de6a74f0c5c40b53a382ea058a9cac4b528ee16e401a844ca71f046487e531981ea4c629c6c05502a54e2602e8152a6df0c8c15c91a0a4670834842870d0e4a057c91981b2a3e326e44e08141133d463e987930906193dee3c592591d27005421d4dc59b8a3e547db82b11b4937166e282b9056635b26e2cf7d057e35da53bd08d04460e624d8c9b1154e04fc53b4d75a8e2524a6b9cd73272a359a53dc9b5231e29ea57acd75149f293c11e82351489293e57a8233149d35d64e389bb0472267a6b5d38d1ad6349415a8e929ad747c415b8d129ad337146ba8f7b1ad237146ba8f7b1ad54d56a3f94849aeb371415e82bf056635d26b4c2b71ad14cd62f782f0a65f1924a2452db847a16842b451efa3de1b722bcc4570af14b4608892978342024a941c4f70ab1255e242851312ad457602e915ca4eb05043b0526b8466202c38d81d49963135c09e84e487db0fb46584e138276384a931c5312389491e31c90c681c7038c06f80a5014252d2732c67b0cfa39928f8c2b90582)) (q (ReplayFast.packedGroup 6 0x6240b64155856a05521bac12f06e91ba625a802d065a4c6ca7e46bb8b2616648798dec8c1f183c10b820b1bc23754a72921a8c1f115c0af84a900d20c7c04d87310f261bbc84286cd0f22183c35d859f1bb24c246eb803f0106545c6e884ed1d2613aa35dc09b063e12a4307806902be1bb486e86ef0f22115c35d916f1ba2545c4068dd88c1f01a40af86ef0f221e4c3668457005a164c3f4916f000e3744040816f02da04bc9604443863e0b2a111c59304463764194835d06b210fe1d4918e8447088c67785930936057c034802d0b3e37bc25b832d20c247f43418de1087e468c0788ddb014209e43758dd2887f0c840368dd10426377c69693931baa0f440ba83b70ed645ac37b950d0e61088e01694df1baa4c6c8b88de7095e467ca7e8dd9065a167c6f74203a4b210ea033d0dd12a500b6374802d0c1e3794076845d088100b601684991bce183ca2a402d8dd232b46ea815f005a0264000800d1ba608841118dd11bc205d4654924a805b32b46ea815f130a00b46ec8203197632f40338ded057210fc8d08deb06420c542b38de10886021c3698725048a184c82f47378f461342033c60f1bca019c6f785ab1bbe43cc6f4406782be183c6f2802d1bb2019c10180ed0e6e0c8c88686d11af21102656c15f130a00b46ec820329be086c10c821d19de37446e992c71bc2026419091a121fa0ad46ef87371bba34b46f7415f820204140af49858b26183c6f280ed08952056092910c8d0f177c6ae460f805a37643438dd1044e378419082030442374c04c821b1baa0414033860f19de115c24d910d221226142cf88151bdd261635a843d05620ae42028dd72a3237b240ac6871ba200b46ec8227045203b407585930b32181c6f68fc10bb9183e343860f1ba11d76227920e8d0f126c0168dd904061a1c6ea81050eba13b46f5822b044a37846e992c70642026487e816f02ea33bc06c80928ebb1a1c6ea849b020a1fd4374ccef1bd2036494b8dde8d0f126c0168dd929be086410f821d19de374c6f58de1020213b4407460f81b24fd22d8c4131075110e10e82271baa05d46e84441a3d2378a21fc02d1bb2080c114822b043e37446f08cad1ba9058e08180ff02bf3754a6f8cee80ff03fc48f402da96e00b406c807f0d0e057a03fcded00fe10fc6f7415f80fe37bc6e880d901d6057c6f285b10b264aea0afc0ed01d65384042c5b3055900b603f8def1ba233bc39b802d02bd01fe6e8816301d601fc156808528ee16b46f2844319de05d46ea8ddf0432087c10e92c71bd6378422084ea80ff0364010807f294e43aa03fc07f005a3742220c6f50dfa443c3c8844104e609fc1418dd71bb6350c16d82dd25fe3772220c2ad28ee164c2d68de51bda129c22c916e82bf375410e8de1043e37ac10c8dd302c601fc0428def21de12ac19286fb21ee1cd407f916c80ff375410e821905060e82016ccef02c603f40ba84411bde021413f82831bae376c01f807f0d9a1b54379875d005a3784374898521e900b61018223005a4b1c0af444199de05d48ba8441007e375c1e28814888305d40b180fd0406110403f800d2615110639b806302c6080c07e912121e2374c19282231bc110fe8d8860e82c753bc075843f19de058c39b817500fa37bc6ea925f0432087c13f9303258e37aca3b85931bca13ac27684a70dfa1e44220443f887e164c06c84430b5a16cc6f78de50b621a1e0b780928b6303649268de329be37542548405020a113c6ff843d1bc21e34111822b210a4b1c2758dea888737b48d894c8887f036407592ba82c7080c0758cef02c64c0c9878dd724be376ca788def01360c7c6e88ddf06d61a1c6ea95050202086496390fc82c710fc6f68cef0b2616b42d985b11bde379425481631ba2086c6ea80fd24b6110c6f1506586b23772221c0e501be0aa4a78816b2586375a0b1c43f1bda16b46f785b31bca12a467781631bd608ac10f86871ba9058e6f284ed1bde164c10181630dfa1e448b7844300f6004400a90fd064a547a21fccef01b203ac1608ddf1bba0dc41b58dd10dd241946ea408581d60ab42d68ded28ee37942c9820301b237a4042843f19de11649868deb094e52dc6e884ed2a0245ba986c2290456087c6e886e91ba910fe875937100a21632042cded02d2374404284ed1bd608ac10f8dd529261ba2042c0eb02d237446f682ad0b26080c0b186fd210a1e44369949319de11640428007087d497e6eb82bf057643d66f690f51bb91cde6f4816f0e6e37b48f38ddea207112c6f247379bbe45d439b8dd9220652f28bac4a9094a51246f247378b2e0ae419182030e6e374410d8dd501fa11849b747378646080c0ba8dd50432087c10e8dd31bd6378404c82a320da1cdc07f916b22db45b46ee510382ea37548818ddea2df13b42204d5d9aba376a881c0eb20ce53aa343c6e91bda33bc07e8de101da20546eb82bb1bba377c87a8def1bfe37942d98686a1eb036407585ad243e0d7498794e69bff080c19284a91bfe13b46f582251ba64b1c04c90fc9bff49646ff809b1da700446ed84430b264c3a40ac6e91bda33bc07e80eb1ea24c0c6f285930b5a37bc254925b2a311ba667780fd1bc220546f78ed322060afc6eb93092a06164c6f284590dd237ac1128dd321ea1bf484287910da6020400387e8a20720546f78cef01fa) (q (ReplayFast.packedGroup 6 0x5e0af91791bca0dd46e88de9065e37641bc8deb04fa374c08b80250056005c10382131baa3784a6f856f0df233bc34c8def1bce167c204807529121fa46ee878d25de0f9484282552a3a377a03ac56f01b603bc3b79073078206f46c9401780ea37841bc8deb0dde1c3c6f7846b096e1a6ca7f801680eb45e46f283751ba20cbc6ec806501a2045c3878def08d6443437390fd0da2447c0b78017086610dc03a889722ea1cf46eb407582de0cbc6ec83751ba2019408b801f05321adc03a809119dd005e1ba8dd101a2045c87e816f00ca443488f9109065e37648bc8de520da0a9400b8275087a375c03e873da24633ba387c6ef065e37648bc8de506ea374403280d1022e167c387910d21fa442488f816f0c220a946ee801704ea10f46eb8457212233ba387d1791bca0cbc6ec859f0be20de46f5827d1ba60094015802d013a186c6f384af0a3603c479c87488ddf0cbc6ec83791bd609f46e991791bca00b407786ef013602746ed8de70666146c6f785630b3e3ce430d46ef8dde377406d832f1bb20dd46e8806501a2045c00f910d21fa447c0b786111bde0ccc6ed90d9056a43ac67746ef865e37648bc8de506ea374403280d1065a0c9c6f78ddb0b3e026c1dbd0db12a50cbe1bc8deb0e1e0cbc6ed809b01a20ca46ee816306ea374403283351bc2084c3778799101e1bb439a80ef005a1cf46ea83d30426158c34183b6901f09f46e991791bca141428d8d3b1bcd1cf6387832f1bb6026c06883291bba058c1ba8dd100ca0cd46f082130dde1e6407783791bd609f46e991791bca37a42b7869920e6379c2828d3a8e1f09f46e9813100624b0415646f9896e1a6c3b74699895e3f3a1bcc6991bb21be413e8dd302620de431746f99bc245e46f2811706ea374427586fd0f221bdc34c8dd9042a13b403280d102be4464a7a8ed28d3345e46f286991bde167c1ba8dd1042a13b4068811702be1be488c4709aa1637846ef83e1227d1a661ba8dd1042a45e46f284ed01a2045c0af846b223112e60b7809088d7026c04e8ddb0bbe379a13ed1791bca126c04c84b91bb20dd46e8820d04fa37740b1846b0b261a646eb80d11bbe41b415a8de927d633ba13ec27d1bde0dd46e8820d013245e46f280d1022e0094015802d065a057c38480f129fa044c6778dd502ea213a384c27d1bde0dd46e8820d013245e46f2806501a2125c25884b70dde379c6f58791081213b46ff843a88d745e46f2849b1bba11ac6f0816304fa37bc1ba8dd1041a02648bc8de501a2045c88c84ed0d0f47f46f5446b8d0e058c13e8def097237641ba8dd1041a02648bc8de500ca0344012802b005a460437386ed101e1c243ca873509da376c6f58de9102203c42ef8de7081211ac28287490ab61a0c2b783b707a63752343c16304fa37bc25c8dd906ea374410691791bca034408b802d01de0ce41998de11bb61c3c38481b7094e14146f586030ac513c68c88de684fb45e46f284a9097237642cf8375035e3744106809900ca034408b8cbb197a04cc269815f0dda1bbc87e911920da43743c884f10c220a9400b827504fa10f439e807d08aa0b1a25cc0310d0e43dc0b184b91bb943de8c090f7065e0cd41948ddb1bc21c246ee50f78d0e43da8c0d17909363792343d4b50d0d32b634d87488d0f057c3438ded0b5a45e46f28def09520dd40d794c31ba2083404c80d1022e43f40b78de923ce0e02384d1791bca0dd46e88099041a045c06891191bd213b46f590fd02de019437687350dce1c2490a91cd039246041e891bd1ba91a1e6f091791bca126c1ba9179035e171c905815f0b26374410680991bca01940688117005a1bb437787310e6a1e4484284eb1bd612dc22a843d0812379c3438683195a158a905d4c30b7916ee09885baa363037422251a1872e376a8c7c1751ba945e690584b31bd60dd46e88497042a057c08b80d1095a379c04e8de921fa05bc25a8def1bbe18348f38dec8fe71fcc6f65175a1ea020a8b6c2b502aa43d6002829c8e1f1c3c39a874d0e16447c13c8d43053a0d148e650f39bce164c47a4811892e12d425b84b11bca37ac6f3850710211cce399910f0599355e01682b705723774a7e8cee86eb0dd46ef45bb8b7618ba068d0f31bde43d46f28d5701a2045c016916d0b2616b42fd85fd297637b409784df1ba2158c6f584eb0dfa1e4422a916ea2db355c18890f780620ab2879c32521e6378287acd572a3e355c01983252a4237ba879d4b51aad37fe22b94d719dd355e6ec831b1bb60c846f083971bfe0c8c6f7802d1aae37ac34d917909be158a6abcdd90636376c1918def0bbe379c1908de1072e374c6ff80d1022e141c6ab87110f3211ac234840925ba43be8f48de49bff37641918def0962379c25a8de5081212dc6f5831b1bb60c846f080d1022e0e5c6e985071aae1c443cc846a9abb085c1b68de09a5b0854108820b1ba2374c6ea812d005a53cc0b64cad89be4b02654c0350891261610a82172a0d0056109806502be05d44c28ca90d9a1b443c386f32236003400a86eb1bde4e546f2849b0fd253d42c9941c9953057c6bc8de322a2020422b84611bca37b42d98448930b084c032815f0002001c001803f2236375c37e86f726121e442c987e91bca16e46f786eb893e0c9488641899bc2084c6e8820f1ba604b41048dd5005a) (ReplayFast.packedGroup 6 0x4d646e84223814a088c455427d9bb6026c0af817119de018c196832b1bde37840c486ea844716ac2f4418d88863772063c18d1bca034c016827d1bce031c6ed80a32346467c6ec843f00da37440b88cef04461afc19084f08447081c1098222818f3794069817119de09f46f391910f1e437406389531bb1031e164827d031a0a846f6802d018e17a213ecde5093605c4677815f031a018c01680a5233e37641f8843f1bb60d748d68ddf065637bc6f0818904f910fe016939323450fc60c6802d014a467c6ec8de501a60fc46f7950f093605c4677815f00c6377c1f08de1031253d488f895287e3126c0b88cef02be018c19184a50562375c6ef83f107c237546f082090886376c13ed4f5223e20320c6cde501de0d748cc849701a605c4677827d1bb2536c6ea80fd031a37bc25b84b1087e37ac6f39109013a3584278d4e51bc106360b88cef064612941588dd71bbe0bd41f08ddb0312183c35f818c894b05c4677815f19d910fe0b88cef096213c213ec0ef02e233bca6e827c87c7115ca63435188ba4ebc20394c7065f0f8c36642238d6e3782069c0d3235a37bc1978dd90b3e37942c988f51bce05c46778223219e378a111c4a5008211749d78d3881a70cbc6ec859301a6487c1ac8def064e167c6f288f50bcd034e150832f1bb20d4416d85931bda05c467785dd01a637942cf8457044637bc21f8dd705ea53947e0906108b312c42f3443f856209d401f94c7051f0a3c39786d481a7164c1978dd9005a23d421f84b301a612d46f740d39bd6379c24c809d02be0f440b88cef00c60c8ca728de10d0a085c069443f80e203c4017844c865f164c1508ded261e376c1978def0df237940b88cef0c1e088c6f5432f8652487c21f835c854305c4677931b0542164c37485b71bb20cbc984815f1bae00fc37c8de50b2a11646f78083096212dc3668de71bd61e1c2a48ddf09da52f237cc32902e20dd467745b785424c6c01685970b3237bc6f2832d234d0a860b88cef054201bc6ec82b9114e0a842e394d485430a843068dee85434c6c0b88cef005a0cb4078815f092e12d42588de51bce46443c790dd0b6e1ba4933803f1bae4c241508dd88dd305c467782b9057e37649848dd68b6f4c6c0b88cef0962379c25a8de523221e4436b878f21ba125c230815f065a0a846ec85b70dd252dc0408dd11bbe419c8c746e982e233bc00b8041007e378c6eb86bb84fe4b0a150c171054233ba35bc3e51ba905c60b885930e121aec35b8ddc82e305c46f686fb0dd237940b88ded0e1e37642cc94c90d6f1ba46f286f91bde05c46f6931b29be3754035802d065a1adc1ae80f11bce0f440af849b08aa12dc2048deb087a082c2b3878d22121c943cf824509a205bc11d92dc8e1f1be46f781711bda0cdca45870929c6185c832470982e237b437dc11129911ba637c8def0dd2377435dc171286d11ae6ee8dd708870c9c9b6420386b20b6c221418daa36379a0b8c6f91bde05c46f2883b004652ba0b8c6f91bde4b446ee894902be537c6ea818d1ba2081c032849b1bd2080c0b7817126e2448c6f18dd7089e1bec886910908d612e435d8dd88df7026c44a8ddb055e37642d6930e84071be46f794df1baa45c46f384b1031a374400b802d040613b46f586fb0132374c69a851b274e156a37dd4df1baa06346e8815f25a237744a4849b040e0194886910929ae529c4de846b224637641578dd68407537c6ea818d1ba2057c9688ddd129237a424d820704061bec7bd4203a5a237744a4818d1ba2126ca6f8dd5040e057c6f4801104061bee2278de329264dc237cd2d129d51bbe2d992bd08951ade258832d29f9063600b802d031a05b225cc49b089e473a235c49b01264dc404880db1bc600842278405055a164c21e41e59bca37642358dd703ca5362235c31500d2057c24b80dd0c2237bc25884b71bce37ac04e8dff1a5a1bb43c990dd0d9a45d48808cee83cb0c5419d84b11bce12dc6f58dff013a057c24b91d119de00fc0f28817041637521e0cdef0962379c25b8deb013a01a40af849704fe0a0c6eb8ddb06262614376874d257d0dd61ba84b51bde54241bccca901090dd614c802d269d0ce601684b306720ca414c934e867312cc6ee844d006a522ca6c432f805a467c14cc11304fb375400acddf06e20dac1b98dd1002a37820dec3150da2447c8b64165856a0c540b18593287e51c46f340d182da3742063c3370b5a4d3a03ac40d1075019e10592fa802f45e46f2849b002e01d46ea4017a2f237941978dd9297e00ac01280671bde0de46f58e7f1bba031ca6f8cef105a164c1ba8dd101a2019400b815f08d6479410991fd1bc1031e0338def065e37641bc8deb004a00ac03a8dd529be39fc67782b51bb901d60338def08d6057c00b91791bca0dd46e880d1022e007c10387f50f1612e4677406786f237ac033815f002e45e46f283751ba2034408b801f005600b43088ddd00ea375410387f519de53f408884af21d6379c0b7809d0f1501d603386111bba005c1ba8dd1065e37640af80d122f237942cf870880cf005c1978dd922f237941ba8dd101a2019c03a8def0b3e542c6f0832b29d5019e00b832f1bb245e46f283751ba2045c06381631bba0cb419381651bde376c37d859f00cd01d600b83751ba2034408b8339066637846ed82132355)))) (q (q (ReplayFast.packedGroup 6 0xa84551813b17990a8609e813f14e50a7e5ca84c716ed0a7605284af25d90a661d183fc84fb0894a1c42758c5a0e02111c4330b4d080e35783ab2549079632488c5070106f603786ba832325bc7ab417185d6445c1b241658be2178a0b1c2d50bcd055623985e681a719d4319905481a319cc2f987e6819f127410b8792818f05bc0a793b8810b04a4412402d893a03ec23f850703661c4438687990dbe119400380ae802f19ec7e64015820a48aa009c4590c0d003e08682f925cd001623785e08007001400180d31bb1000e6ef802d1ba205c4677800f1baa05d406380f3002a375c01f80030642378418d8ddb002644841cb8dd2802b000c1908de1062a37741f0831b29f5004e001817119de004c6ec831506420c6c1588ddd1bc2376c6eb8ddf07c253e2009c00f1baa000c0b88cef296a378418b80151bb9003e0638113000b377400183171bc20c54a5a8dd88007000c24d8de5019e00b46e880c701e6037406d80d502e233bc0028dd9093e12646f78de70826003c0898dd502ea1ce46ab91f31bd9003e00180c701ae05c4a1d8114800b126c6f2817119de127424f8deb1bde16e419c400380063764a5a80128007000c0028dd704ea47540028dd702e233bc01f8003018e03740c883e321de378a002c003018e035c0b88cef002e021400786cd0322378c002873b223e43743c880d1013602746ed8fa91bcd03460b88cef018e00b46e881911bc603cc031910d26b203446f592011bca115c8f183e2800b000c0b88cef001e1b340c88de300be0a740b88cef0322378c06380d701aa005c1398005006e0f8c2068de4801f004c0b88cef005a374400180c701e6018c876800f0f26083486c91a11ba5003e007829c810b000c009802d1ba20554042820d1ba6058c36690ed21b246820b1c0c7005a37441038dd5042a37ac079817119de35e40438de3297e48046f24085810a3774001802d1ba2031c07980dd02e233bc0318793221a43c4a1a86cd223e0014043829f0866164c8814155805a374406380f302e233bc0648738810b000c0168dd1018e03cc0b88cef022637541038738800700b46e880c701e6037406d80d502e233bc03182b51aae0ac46ee8ded1bae044c6ea8175040e05543c986cd010a000c87e4155805a374406381131baa081c0b88cef02ea0552042c0c701e603740b88cef1af202046f1845721dd004e6f080131bb205940428de3002e026c6ed8283013a379c06380d71082375c04c8dd3001a00040168dd101ba05c40698ddd022a37a40b186cd0de647a46f284eb1bd606262b7869882c705c467782bb018e03cc06e808329d2058a0afd11b21c2247a042c165001a00040168dd10426031c079817119de02146ee81131baa11740ba930b010102160b2809b1bb6057c3c394370506031c06d930f010a06220afc17119de1b3422f8ded02be4c3a0b2c02d1ba2084c06380f301b605c467780630f264434366910901a605946ee8de30322117c15d8ded1bae3d4498181899bca164c25c4165805a3744109817119de018c06380f30f261b3406e80d701aa005c0698ddd022a377c1b986bb1bae00fc15d94e9102e058e6f284610fe5034e0638171053233ba009c02d1ba2378410980c701e603740b88cef00c6034ca0694290572375c6f681550f26443487e86cd223e000c0098d7901020a946f184570b26111c6f24155818e00b46e880f302e233bc006911b0b0e42146f186d31af1034e0168dd11bc2084c06380f301ba05c467781751baa044c6ee82b501a6378c8f48de508ae06f4000800f23aa0552069c0410322117440b86cd001e474a063c1891bca058c06384b31a5a37aa063c1650312379406380d31bb20c540b88cef056a079436690ed053a0a8c002859311ea111c6f383511bc507960c48de502e233bc06380d31bb20ad40c8844082c705940c48de5018e034c6ec831502e233bc15a816303ca378c020845d102e437c04e90f283cb06246f2840d0312379422281891bca031c25a94d88323010422e94c682cb059424e8dea82cb06246f292011bc605c467780cf0312379406380d31bb2126422e8de702ca23d2016c017005a06440b640d182de005c016815b01a106360c5816c831310b406380d31bb20c540b88cef056a058c016948903ca115c24d8def0d6a164c0c68ddb01460ccc078806d1ba2062441381bd80c6443440b911f21e9062610981891bc106360698dd902e233bc063831508ae09e40de874b0599062610a868681a7031c069833729b1034e063833b01a653246f640d3818e034c0afc5ad29b1034e0698de5018e0cec01694eb055a0f049a740d38b660de2063c17119de37741508ded018e034c6ec83290b660dd2069cddd018e01c4016820301a6127c24c8def1bce0cb405280f081a706240c68ddb0636026c0b88cef02be37740698063076d06266ef8ddd24260622101c18d1bb609e418d817119de377c0af8ddd018e018c0778497096612d46f58def0406357410a8dd08407026c376874d040506360b88cef031a0ac4235418d82be3774063807101a600b46ef82232346063424b84b3095a12d46eb8deb1bce37bc13a809d26e60c8c86e83f121a5088e6ef815f1bba031c03880d3054237b40b88cef00c600b46ed809b063650ac88f90dd04fa088c078849709661bb46f583f19aba) (ReplayFast.packedGroup 6 0x3c6c89181831dfa06847754183a24605bc0478ddb1a3e0ddc0c18371031e400c75c8e4f203e3db40e884ca882f448c0478ddb1a3e105c4c482db1c6635fc1bb818f203e0c5c7f94e339c660c6472990351ee649940cc8ebe9c673fcc7a68e3303323d1a6bfcf0306323b9220bc989019a014483580db2606448c471859302de376c6bf84171c963de40cc8e830b0e04647b588172235392e68f912300a241ac16d80db2606164c72581970332406a725c5871cae49940ae8e4b102f205c37e4e5780063ad472b84b8882f0c646bf805120d6036c981827f05b6193c0478ddb1a3e3ba47d484170bc13ba6028906b01aa09fc03580db2606238c327862f1ef6037468f85870bb613e413894ab0bc135fe89182db019a023c7748325063235fc1bb818f1fd535fe028906b01b64c0c89188e302de023c6ed8d1f1dce3b346f981991cbe176c02181d109f215946bf4ee9811e3bcc77483711fcd3bce89183171e12063c0d08ef29e133c241bb9022a053146c18a4dfd812e02746fe4417814a18bc20b8de69ff3145c25794aa9fe340a42408e529bff159c6ff4fcf8dea1e0c2124fcd893211fc268913d016138a604d8097013a38a2254c40509513ea671b8f4f24ca3a72254c0690952442a7cec4d918153e4ea45903c9e8b3d142ad4f7b8c5e3d4626f84dd006d3d1e9328e9a9e8b158c353869e905f20bc1204f2395aa0d2457c4f1b85b6262277fc12b258125064a093890b1d3b8624592689daf058c258928c9da7342c8204ed184f20c6c1654e6b8c6a05044144315862a0e8272bc789249134160518d049c4f02648934dff89320414033919c9bdf2fac2a18bd89bdb14e429b8c4a9bd70e141c391629bd3082c10a8ed69bcf01ac0278efe9bcb026c189910c9bc7026c04b8e269bc31244123848c9bbf17ac4044ddd8b6e1712182c5dd0b150bf617e83050b1e21f42f34ddb821e44026ecc63b0b9e194a0c9c7d10ee608f40c990b09baf3e4c7f082af1f65064e0c985689bab3c6c2714dd3896211e253dca7b27822aac09d8bd49ba3006c012806b1ba10cd613a8335115537460a981a885430a8450f814113d9362e0ea87170e26428c8538d8a9b2705fc03e8b309af335e47ce813d02762f4a6bcca25136605044f94d6582760b3431487609ac33a0468782c11ce9357674093011dad355e3198635173d34ee319863515bd34b6190831d1f4129f653e823d151d340e26c854309e5234610288d099df17b4a004ced894e45ba65ec64122d115e622a85789977026c6b2490f81ee243a4cbc0ff132d32e615a92f8995312849f84c8d88fa54423aec49b0eb9322e0cc9114831b086c0c6491781ea245a53fc03b197115060e58540922b194448a43fd8d4e0ff2221c1dd0885157e257855e93630e9c9de49858c6a49fa4b7c633206d259626e94a4922b18e448a493d8a5a24f24a4cc4318a614ec6264937a0fa124248fc5e10bce12d4681472d82161cb213ec51b04f9234607b913487cf0b7c4b243df87be0f9c34048ab8c5a0e0a453cf451cd5225e23193b4912b18eca3a484f83ce357a41dc62d263a146469445858b0a4f92417c7230dee0572416c63b2461209e84e9042904b18441ee48178f2212e2252c3ab094908c6118818690230aa4142480f87123d02397c6af0e5d203629791c48feb4b6432942cd8c660b323f9c5ed1b85182e30583d48fcf17b43bf47db827a395a3ccc64109aa13cc3db8f468f1f176c99d473d8bda4eea274c14109d11cee0a081d48e7302ac82882f28e1f17ec2f047098bce1784199c3330c0d1bee089826e8df30b6414246eb8df22d3c85b86fb16de19242c786eb26a91be637c864926aa163a068c34d01a11be637d8b6f0dd61be237dc649167a1a9437d870921364cec3348ac726960d5c6b4836b1f8218bc7c484fb0a9a41da384c5db16d61924a3f8135158e4d2c387875f0ee61c241d783bf22522d3a384cac713a61a947e08709216e2d3c9e3822d046608f452c8b690e5f14c42c0470f958e171c4e986a50c920d9c3138621078e409468685f10e1242dc5a7835722c60d344b58385278e0a5c8fb87748e131924333916307011bee1c5906f030a192498846f987160f44563835727f91bae95b8b690716192409a818516c62d949ec83808dd33cec76d81751aed1b7e31988d08dab0ef41fdc3fb26391afe35483a31dc105f6032806302f91aee31a94468d6f18d479146378ce643fa307c22b0d36183c31b84b7037e158a35ac0191f7e1f6c49b469989361fd2343c207048518de1d381fc8c1f14b429889608c0b04ec09f8a7e87fb192c2a886050d390fee35483fd07f639fc34f45e981f600ec9cf91908b73029c16f8f848b6f48f422245a781b644ca278c9b109e204f40a089f089e3288c09d8bd089d71abc94544a5870e4c5a235c4a325a9117e0fe805503f507fe02d805703fd11661d282d521ae4cfc7f84443825208640e3444180aa02f221fd23d0891104e29c93070a150fc67fc8bd8861b179c18684b126d10f8622e8fda8783011c07b81cd25a606ca1dbc2d5074a0c321bcc63520bd0dd62ea8873069a45221b9c1691da10a8e31e8c8b245a0a8c31b86a7078e1a7a1a8c2c90bc50ce61d681fa85470a8c9164329a87a1862191c5eb225d0c564178398859b04f446842a38c7a18ec2fd8c8c8543)) (q (ReplayFast.packedGroup 6 0x145633a820317ee187432988030ef6108c2f8869f075e0f541a4928d16cd108e30e867504062fdc33b87f5069a2c0a101c0190c3a19dc33a86a907460ef48829347084615342a9855104063144326869f0be217ec3018c4f01e217243fa826519f9108e9a384230d2a34a413e85e0884719d4131820318a24d1c1de83a30d52187433b869f0be217ec25b8c4f0b921fd419d907307fd098e9a383a30d521a0428a929482cb0b240b2420380320ef4882880e8337162c2c4868100be14b4295851309f24a1c061842b19d632fc838847f19862eb46168141150d057e7e0867518a2172462740ff8bf64d32074c2870ff21e9c6ea40e78cea0e945b3406d84121fd4192849f020a45fa030ca090a9a283a024c67520ad011607f815e804f01141708277015a44e46a140258552518a00dd49d02d9006601380610712009400c801b108900960138061004a223c29a8049077a3f02035c405084501867df806b124600640b7802709fe249482187f90f4e4cdc436806d04be0182036c16f01d101ae9cd806b004e098c0368989284e0eec101406d870e009a035c02700da01ac9cd885309f2006482189230ff213543d384e5026a069412b93b081cb356c2b38da281af19d432a40719d1634541588e8680df135427a402589ee35fa00dc16f12460064492802701ae01c4036806b004a006c0a888dd00c22624752813f04be46fc6e840279b021614013914100c24e4ca4b806b00de4f4c7dd406f81ca224ca4b85851b020094037817302ea24040cd8e9d1e9e472c47e838e80df01bc03689811dcd039644994971f76039c06b806d00d60d5445d834512d603947a7419ba92e01bc7c582b11f4d039607280d70b0a099c1d38d810b0a52041c74027804e006c0cd949700de01ac06b80e706aa0a546b4419b80de01aca4b80e701ae0d7444985851b023eec036834d071e24c46b993b7033524c62c280e501ae09bc47e8266912716149cd46b5893610ea2e7c50508f1169609f90208b4717ac4c245859b020e2c038806f00da168c8ab85c70b4a193c2e285f10b0a0ebc7c145858b0a1ad22d2cd810716168c2ee91568b47360446e838b1f7e0064449801b004e325ca6a89310b9e376431d87f90ffe1d7c3e683650c4e162c14a8df70b4637cc2d24df78be24a326f9c019271624c42cf86b51bdf0ebc9434c978b8e3eec6c088dd07163efc00c88930bba0d343278c9706ca1d9c401946d0ca5325e037806d0c42325a6f3c6a728491b2636490989bb7082c1214d7f80da01ac6bf81aa9ba3398475184ed1d4d36066c08989026a4eb47df88dd1e4a248a6c0c06d00de0df41d7822d1f764eb47df8019253e24926bfc2591ba133ce27f8ea4931301b403581a327724e6a2c2c07100de17ec79c45838b0616124b7c2bb1b0123be16c839e8dab0e8c1de93770da915e647785791b81205e7c386671f151e362fd8cf28f1325bc1b386250c523bd23c0c27f0b151bbe23f87de89972204297848c89534e0c6f78bde882f390c0e88f5a847f41f42f041a785ba38420d0c40d2361060e028906b01ba060c37791e90b11060e047805120d6060c06d93030b5a09fc8918d1f052a0684997867d05aa0c2a0d0c05120d6036c98181830b5a1624327923b082e01ac028827f20d6035406d93030306023c2d685892246193c11f829505b6376c68f8427006e379c9608f7b24f604c40d381a109520fb452385d51525069e1c081a7195a13e483a852f0bbe15f433e830a882f105c035805104fe41ac06a80db2606060c2d685892246193c11f829505b6376c68f819703424b0c317923b026249ec1f684a90bae174c52844a99e0e3ddc72d92651d85105e13f805120d6036c98181830b5a162403580d50c9e08fc20b8ddb09523d6c22a8f528953014414a82db1a3e12a422a8ef124ca390a254ceeb24ca38ea20bc05120d6036c98181830b5a448c20b819909523aa220bc05120d6036c98181830b5a105c80c44a988aa3a8a20bc455201908fe7bd95128307448c2548183032e066480641838952347c89181831c9e068471d41838952060c20b805120d6036c981806b2246035413f864f02de03cc6ed8097047e39ec7b98119093e43f41068213042a3c3c7b088171edd08fe254818300ca014468f912320d6036c98188e30b0e105c0b780f3040e08fc75f8eaf093e12040238f1b030d08fe1038097023208fc87e849f1fe112a6028906b01b64c0c47185870306105c028906b01b64c0c891859301e6023c6ed8d1f0952132c3c084b90f1a42143c48197033238fa3c4c00302ba184470547818996347c8918e49034238e2265c27f00a2448c6ed906b01e6036c9818593082e060c24d806b01aa193c0b780970f02132c0cc81a10f1239e408c90fd041a084c10a8f0d1ebe3da440bc3971ef61d241c992908f13126c10390fd02323a82265c49b02de3d9c10390fd02323ac40cb90068953132c0cc8ffb1e9e38dc7f78207012e113c25444cb82de132c0018e011c62205c0ae44cb8936025c3c08f4b1d32081c9c7418380a241ac06d93032246238c2c9808f1bb6347c0c184cb13123b346f98ee70332397c2c381d11dc635343c484b89313014483580db2606238c0c184cb0b26347c2c386111bee3be43c0c481008e113c20284b90f021092265d123011e0dc40c794668307) (q (ReplayFast.packedGroup 6 0x10ac0c1896b1c020e1c960947f0d62134c82e9495045a09b42db88e3118217c447b88271be641e46204e338b8e1622718c5c70b1638462c4805f0c9e0a54866878125c9382e2ac8ea51f1a405a700c1670706060ca3f81a89be71efc1f987f925123ada6ecca590bde2a1a6eac5ef16792a6e53285ef1535374656d8d81948e424c57f430ba11e0c2a502ca051cc6280a6bfd12326e216426b9c5c71a934aa4960426d81ba03b413648f7895230e447b90931881350e32683cf0aa61a8269ec135197d34a60a086de997f32fc4794d058a521a0213ac2750c5d33f606c93ee99d74ac440d4ce9879a03c2672d0771a7a3e3266ec3c3078a03c266ac40d25c5333e2b082250a49331642582f2997f457c9d04c97a68e12dc6574c5d87763cdc85447398bde1ce214cc3bb0531313e2f58e90989b23141c24c45855252e2419c53b217a1e9c41943fb877e0fea621c53b0c6220cc30987d69873252429c854318891cbe05c853303f9097e12f872e8bff17f42ff80f0986f17f49b584ad0bc103fe07f85e083af075c28743fb8c9a0e1c1fd464b8c961b52616c64b0bf61a8a547c0dd01da099a546c6a126ca1a7a4d8c3a7078e516c9f98d98931311cc38749818a9e4492166c4d50599209e54788271515006600c8d0492d700647bd493980323d4236ac0190da9247e00c891e926300647a043fb80320fea14ec019053924ae00c92c29083006442042d180320b421a9c01906a524a600c8e7e924b00644d8424980320922372c0190dc9248e00c9344923700648d1490180324bba46ec019259122ee00c92de912700646a4488f803249ba442c01925391fae00c921081e300640784037803200da349c0b302291a3e1d292948b8b08e49e345559b564df22a7c141027a2792289c3a50a25146611983dc8a2b14dc413451385aa4a42101c14115b503fe83e85c481d30ebc8ef406d84b249ea030d02f2056141c7974027803219cc013867518a624e403084730bce0b6484f8429084e3d4401b81c511090186339802700da006433980270cea314c29480e90a9e152c2758bff00c211cc2f393ff02c61c246828b6f0b2641d484f83490166106c2138cdd088a03fc66d40618ce6009c6258c410c4a018462e8bbb256e080a030c673004e19d462980e918820184311861d0a261464954889d0b8e2eec28a8a948a2719cc013867518a603a4620854b00c2188c30e88f3152a144c9a085c7177614560a093148a27009c960870881d3006433980270cea314c49c80e908e64a4c2f3862d1202427a074c673004e19d4629852909d62ffc8278c41186e03a4355893d25422a544a08b6f177605041a480ab1982000c211d4b322a903a63398027188218943118c5d08464aa42e38bbb0cb203a47894423804e19cc62e867518a63104312861d2546147c54a93410b8e108c8608bba884719cc013814117750186211822b00c219cc013867518a6144c0cd93fe8a2719cc013806100db01b462c442380c219cc33a802718a60e5462c8673004e01b62638c3680c3108c03680270ce6310433a8c53189615945dd8513256e0182289c62521d1108e3398675004e314c294806d0d5618946208bbb0aee312c27b8203a1d2283a036c673004e31043398027177601b462e867518a63c9409a8141152a24f49d083e90d61066e25b856080db009c3398c5d177631043398675004e314c7928135028204fc54a8a0f04b24e82013c0270c8a1a940368203033614d42a684231a1a17c42fd893d250e14542ab82030aaa144c2638bf08a271a3c28984c718591a3e2638a868aaf006498d8923213d1556312862318763f149924515976e14542e68ada8a2b2e745da8a6d167a53143f58cee8a27188c0a08514872b14ac2398155072e148a0cdd251004d03fe33a8409123612848d2402780da009c32585fb0bc2223c28b862e804f03fc036868f08460e5434880270cfe17740cd439580da17849ff8892804f0064036868f11764c6c348869525421a049e78923003201b42aa85572636180c07880f3074e108c674909727124a140618cc3197e0e5428d85df1082331466a8ccf039e009a1cac3a70bce33ac1ca847f198a073c54344238d261a6c2f085e30a26108a347c68f0cf64092347c06d0d1e4ffc46e468f803201b49e7931b204a1a3c46e892382aa240621482d91ef52376036904f279e4c6c942885b00be0c1245dc4f901ff01b42a686a70a5203fc1e3894f0c5a4a4c28f88938bba4d02447c64b0bf60f1c351485b80323d4442d803690db0e9c9564853810e1b443cb484586922b1a407c5fb2519145627290af2989108e1c8868081cf42cca62406d81ce01b40afc3c71a1901b633a8c5102be187432988030ef619d41018bf7125624a433b867316060d341ea806d07b9057e33a80e7251a2d9c30680e70cea080c5fb82db06920d5c67240e78cea057c62883c701cd057e33a85fb189e17c42e4842281cf19d42fd8c4f01ce173458140e782be19d430185f10a2a31341018bf7101e036410f822501ce0b545b3835b28b60d2466382391519039e33a839d074e039c54682390b09203e28a8d9882bf19d42fd85f102be3f042118c508a2b193428a45858e5650b467745158cea145462886750c4a4adc6218c39140e43a45d945158d4e19d428a85c70b92313c2fd823f1da9) (ReplayFast.packedGroup 6 0x310e3208c429f0719d4a094915877e245242dcf4110b50a860e482a0878308141e04f818cea2d127bdc3470e713de62fd8de69eef18843f1875f25e53d0605080a50a453cde7188f370b1e193c7a0923a9ee70e9c9484f379c62163c327806d1e6e17ec1e386a325813cde32c87f90f4e106496084d31e6d01be0ab806e904f1b944134f6fa1160062626cc4d0735051e1c7835728cd04ce1d381bb028e059c82681329ed703ec7e64dd1871e406230fc6311ba21fe4329861d0c3d37463d38dd09ed30a844d646a38bc23fe435141ad82a606b27b3d0cf0b1d3d8ea3f89409ec318c4923426584ca32ba47bc6af077e32bc64b8d4311ee0d7a7afcdc315d5363e0a093491b1e194a6eacdd517593d46088830e9e9f17ac2f68b74967f17ac2f68b3e9e9b2eec2618bc89d9b14d485d4c5f8986317a1e7c62309c63b32130c4b70bc1093e1278261079d09961298265079d3d2e2398162861b0e9416a830c9e8f42947a0c059076d38c6718858a9e7f17b452e4cf58c3a33d279cc47327fe3b746f04f3789c63c3c6e18f349ba337443eb4f3598be130c6204f23a61e500a153d30f1f260a9c1364d058d5e34120b5c64d02d53c267848f22879f4c6c1af416b879e05ac1c24ed1a1b244447684f2f94b6297c9f68a589e130d347844f2988de03c2176c2ed28a24eca78dc5ed1e0518060ff93d486bf180c30080f080af015c1af4f0f8bda17ac5b84f0da8b20bca784c34716b93c1e23185e695433c1c55084d915451a46239852b0a461a449ff4f0789ae13545564f03868e1fd277fc5ed0bd62dda4eac5ed0bd62752564c5ed0bd62b2277ec5f31df317b4a0a4ef59dd2163a779c4290b1d1a86326838122c61a82593cb27081e179a775d47f006d0f8e01f83e29dd345442604a63847a298a773c06d1b0d3b9625b870883ab08cc0ea4a638466298a4adc95b1a493b8e11985849d5b19f42be4d41a3be27fa689cd131a8234926d7cdaf1ec605dc7564edf837e14b426e84770a493b7606d80dd0c0d1b2e33986ca9dab17b45c14ecd8ce619d463f4c57a072315a761c6ab0cd93b062e98d869d7f17cc8634eb5842a3ca2758cd2f03f93abe9c285209ccf0664875447188e2179a6e3c0ab290d35762838dc69a2735740bb81751ccd344668882af1a253a9e26484c31621372e74c8b049b6b36d422d845d1b95315e61a84c718ad35069808d40942b13242618a149d4b41f497485e09d3314ec5854e639cc635da745d0c917353a0e74185970b32404a741cfaf0b2a3ee273fd0090902390a73cd00d08ae3682731c4571f5d398683e85ab0bc136d681684611b6925be4b793c31ade0ad47c5496f9f4e25bc7c04e5f80ba052a72dc4571f21395e2c388049c9f3df470c82e11f4137b67ee8fdb08a6363262cc5af0b6d30e68c28268929330e44a48ded18b1392e01e803b00051b8607e82448af31b842bc4e49a9363922402c8051e7d39266d28457202138fe90292e92159359e6b390069c73176c99e4805a77e20126b3cda108a640326b1cd671dba358a71bc88508bd38ce68f8d769c6319442ee4c09a8be30225acc23516b126961a38b548c0b269430289f88a9f153c4c08a6c9b5343446d441c180560702681c6411a050f9e07a83e68d3303f434c486d8a5a21b26a1c6a71a8537f604c8dfc83df06540f7814e9c2318d4929430d861a178a0f2c38903c9382e339917a9c03048491945b9867616e22f4c47f0bd1040e08194f6802b082c00a402d842200b2168d11d05a136a66d48a749bf7402422790109bbb18b46ee4df389fe406245dc8030ef61ffc36383491dbe33ba1e5c3cb079222ea604cf9d18110d7e180835e9bd72b2c1a48aee835706b409381aa859f070c6fd852283830e941cc839b059e0704078430b8f7e306a183c30b060d1d263a4857c8dc31b8422a845b1b611a2631c86889ba3188c2714d7381d64c82672d1df15852ce6547857e966b109c2c44b278bc6179c3008478936b426456643f5a4da4334260406d80da0fd248ac64d06fe37ac9a348f786a609941d483fe840304bc1c0405b80ae016c100406d80da171c47b93410e1d23de98d806d10d238cc02f85c70c9a238c1548295084e4b0401b8eff026223dc29980b9244523de2ea89b491c7170c20692e491ab14c435790a0904f24e428f426d8026178a036c5d500da24544348287104e238c2e385890832195c3fc875f0f4e0d9431484e280db171c6a4806d0ca223541c7826d09d714bc27548d58b8e162403688d510d2448c327865122a24c6c32785c7258204ac47b81bd025e33ca47bc64f25c901b6434864f2636171c2c4805f00da425c215840d037a170a036c5c704da21a447b93e90b12017c98d8427006e3bfc03689b58ba6374247bc5c71c2104ae095948491ab174c4de426d8baa09b446a48e38b922b9a46ac9150b922ce459a8b270ce6310a413c5c916390fd62e988d487e70d5c08a426d8b8e162432791510ca213e42e38e3104da35fc2c5829326f616249f4864f263600dc21592c1022e51fc4b5812f02621564705838f07a20ea441383f520ba1a0484384850b6e178446085f111ee0fcc76089b51881209e2ac8ce51eea3cd47608f051b92072c8a2426d8b8e162413684271ae509b632884f90b8e38c42c484190b160a4c143937b27d2193c98d92e5006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6480592a714ee41049604b0189aa20b2493c64903ca1ab41c48ff5216d19ae323866a861b4cfc16a858f061a05547a3468ba1624e943454193827e064c1b3c75f0f4e0d9a416cbb1160220b45fa83bf0c9a249c36a838707462a52580c927188e312c2f98635004e2c042e6904316ca20b4a378bf486cf0d9c31491ae905b2c044168635124e311c01385cd185e410c5b24c2f985e144c625482d985e312c31a8927188e009c2f8928d16ca20b462480e91a1920b62f6882c985f249c62385f3124e311c61783af115a2c02617c635004e4a1c5b28ef9124e311c2e68b00952b3c8c62649278c9e2a542f88bb1124e171c2d685db02ae2c046248a8b16ca17ec6258def20952a2e2f68f1b1eee505a493ca950bf6249c5458b650b1616241498cc9185e2cd483892c102624a9a664c47b197b193c91d4a8b98962c0416d85ed176218d454a85f1004e0d1c14494cd18921e3c5fa8875185e3dec5458bf9874e2c1e8ef92b920a521d63278b350b1210a497288750b152a565d8928d16ca08fc62485e30592193c03680ff16020a5c14483470e7a52843a08752847f08fc764498188ae1f4a429c10f249921266ec8dc3152920a61498291006d207e08c8848903b19241c747d39c9602023e7c7cf0fa6370415b8d7c8fa70b0415a8fc68f9f3fdc6c882b91f491ed607e8086884b101421246af8ce63d8234ec52b1e963ce2338d04302ca414a325c6a712790b3e1d3852d08e639bc1678fcc8b57135419144f389aa18fc29d8cbd19d6515c40d881d103e1e9c3da87d5217a13cc2b4804b02ba10dc7e745158a76135465e94571036207c3d387d5283642f2157c2b1055e36749278fdc899f41f4867848c898b17b482990691df10e5631a88288533120483184b882af16ac97440f981f2379205cc299161602e40ab85dd0c96203c42942998172055c2ee85c7161244b43fc87a705322c141ca84cf0b0e427c581851516010e5658486391e6e163c57f8419244e138c29a853909a64a4c58142998c9e0e543578298872b214c101c3a5267e0b540b1862f254e29dc769415781722c240368f5a81730e5484d84c5160a02e45238b0b15fe2c0429d85690fa21e9c10190bc81732bfc2628b05072a3d6c05c909b16162c0429d864109aa15a43e887d30f9e1e9c3da904509ca13d42798cbd026a055c2ca93ab160e005c99840b9898a0e5433886ad099e214c23d82db24f602e49a58e031ab63bbc3ef44c5a0ce0e5634e83950b1e131456d8f5709ee235432d8aff1cbe260473b44c5872a176c2e384c517f2214e4298aec97f341bc34e84f711fa26f457f814f199113165838b0b0be63d745fc889f0989133e2678b0490a70d5c56383491e910e567ab865b16020e5458284f715fe26f44298cc99cee04fc56d4853a8fe44ea34ecb05072a2c02267c4c715f90e567ab865b0cc20e5434e85351eba3324665860925990e562b28395096a12c425b8f531eaa3d6427685371d9e13ec0b7818f098e133c6ad885319510e561ca85651b3215840758e998bb6181a6ccc4c7072a196c2b2869b1d323664114901e9d33155c57e43959eb214ec8398b0b1f82131c1ca8afc8d3b3d6434e8e98a183126423e8812a17f04242474e938de61e1c27684a71d260a32859c347069a274210ec21d043e3f02578c34d14ad1e662a18798934b2694566834915e126961a689a485db0d1417650af8bf603fa856c0ef23292ce69028b3908954296049810f11d5428637d80eb227d427685584789ea347247a880928b3b1674049432b865634325fccaed0b0a2b1a53eca7d046a08cc5fc4ec38c923b0a848d20525d21a72847c64d077e0dfa757c52d1d5d3bb63168eeca10f3a842278ea2a10b29ec2f984f08cd7176c3355079936e0d244dd50778bfa178a83ad1d729163432839cb010a6e2c0a838d3e9006e0a4c2c54d858ce651843048d8484030804317506d88e65262834c5c722ad419e32486ab0cd5419686a8ed8a0af202477c87b10be24f7c9eb40498a6e012244bc5ed1695135e2f68ad48093135c8d480490832225a82ac5f127fe1a8a254c4a91db13b362f686331df2202c2f887b71d9940f62f685cd0be640f2821c5ed207b4c4ca0b50398c6618d45d75037a19e162213fc27f1f2540d67c9949ea05f17b45a0502d831e0e0a410d39905590f6616a928707b20ebc410868aa057321c0a08abe9d2b453474a9432a0472e040a08a668827135c209502183a20bca80fc64904e91a8601886a083cb0eec0f290a8992f325c2ad934688df03742378de0a0074cb46774ff587763fd414c4ceb99d632f2766d0ad09aa3b327f7c64d1fdd3e661ad90691f313fc668f84949d7f19cc75f4fef878e0dfa7f5c3bb06fd3f3683a85e10bce02cc00c4ee59dca1782777d14f14fd066e34883a703351a4629983a70d0206fc3484ec788de4ed275aceef1d6a3b1a777c20d04223bba794c5030bc60b6401b41498292512a728c5e30bc20b5c794419b8a6611cc9ff8e6f059e066a1e5cfcd12490ede70f859f1ca102d61d282d5076e02d404f83991ffe0f2c1af846f0bc93f3616c83989f8b2e0c8498a689f7f0b242f34ce98d4e350c326835f0d3a4d8c2a88ce899eb18c43b9877519ea1f5a7ddd287217e13127d4c63d17413e76339877e9f1717c407f4555827e155248fd31b123d) (ReplayFast.packedGroup 6 0x3cec10581111aee127422d80f301ba17d42fb82991f5a10ec3cf87c709a2151c23d850526cd10ee22d80d922121b4467689171db605bc6cc40679e76025c22d80d9002a1b34737401180163ebc7da810d1f46004403383e38c223ee2033cfb1021235dc7da83e300ce3eb21f1d0c10f3a06863ca8c8c80cf179c7d8810b1e7604347d181091aee019c06682fb0b0e5262066cd77270e0f8c7be4067881202741058069093a116c07980d90d9a1b4c3c3806702061c948c8843b1f56164c27683431dba3b6c122869702de006a058c6110e3101962ef8fb88023042c79d820b021a3e8c034849d01e6019430b86111f6e3ee42ef8fa1062637940089109016100460868fa300d203cc00884050dce3eb48878eee8163116c0868fa30c223ee424e80f309a211ec0858f3b041604246bb80dd0fd2164c2ef8edd1f421a0c65d87c90a8e1414a558abe80cb042c79d81091aee01a424e845b01e61e6c058810d1bb1002e7da800b03423ec40668e19021a01947d140cd9f6a002c0d08fb1019a35dc0888dd99f460c6418987199d9e3ee2066c1a11f62033422d80f300ca3e8c0898f3b0e323a340bb81d12406245a38cc49d08b603cc06e85b10dae1e8c38c45b180e6116c06c8f1f122d068624e845b01b216c43cf879d0da21e5436d81a11f46043408981111c323cec6bb847f1a62376448b4f1f82de43e437441a1862e0c4c7d58fa11e3e06847d64f1f90a2141c713c3971e3132e665c8a7e8b63116c07984d108fe11f470c8fad021a3e8c18c8f4680173ed40058e19021204340858d771f4616c4308861700ca3ee47db8fb100ea43047d645b19aee018c79d849d08b603cc3cd80b18002389c0b786e90107231478c400180c61e7c3cd86d1002a000404040658c22185c7dc85b11f6d002e7da849d08b603cc06e809700163b6c03282150f263c7a005c0971f6a127422d80f301ba036c06a800b1e76043ca8a8d771f46018c01d80831c4e033c78c8fab0162360c2408fad0c223d1e30b8fb900ea3eda058cd7700763e8c22d80f319723d2448b86cf0db602c43088f469e9305bc46240838076116c07986cd0f36020c268861119723d1e2408fb900ea3eb279ccd770076018c7d18097093a116c079847f1ed6134416f879b1f42389c0678f19072e3eaa005c0971f6a127479c877d002a002c83e8fb108fe119a79cc45b01e6037478fc79b0e3313442408f3888b7116c7d946c19d1a1b047d8445b81ba1c6478f8fb708b63ce278fc71902ae1c6406e8fb91e3e3ce68f48fac9e3f11746bb81111a5718447d1471981e6398c7d781110212043c034849b089e11547d18e191e763eb47db80970e321b6c3a38fb906321b9c10282071e3234ac76d474782223e8c034849b021e3cec0848e190e321b643be87470db63c7c79c82ff1f613ce60888fa3021e3cec0848e19012e03cc2ef8fa106263ce43738f7d040e448c7a2c18f1db53ce63a392be9e3f11fc7d88eef8bbe3e842c392bf1ef91c660298ee908f611fc38c8fb09dd335646988f7d1d1a06648914ed38b0e3df2360c1c9039a3c6409486c09d9f177c7d04e9982de1ba40bb91651d1939be6bb8f3b1cbf245c701c16f0dd236660bb8d98816302c416f83971f4137660b786e91b3343e47464ca79a623a324d4ca21047226a2652c5f1047d213e2398ee50a46213c3404c87a19a49b42704c6f8c9a3f041c2849322c525962ed896497db199c7f944938c9251ea10ec21d04dd02de05b84290925216e827909f02aa0b64214885a85a7427c0aa82d3255610a449c49658c923bdc214862f12d61e044b24b998c8e19a22a7c54f14062a2409d8bae91bb292c56f813b1381006646e80191e892afe326862e94ef4cfc53b404997da2e642898b9900922afc2f58a7718dd2afe6538673009240ac55f8c29190d327e1d781af26e90c1ea5983069733012455f8b99190e2fb48158961192b17b4614c7891e3e39aa4b0c6230c4a4c92325c3af073101266438bed0c6a4cfc5cc85ed0c9632944b08c6f033601224b0c64b1bb117964b0855f0bc9012664f80491929192e5f6864b0bda380a325c64b075e0e9c7258ca7073606bc6148c9f0cea18d440490a7246e36642854e4b8a620e9c8e24c29875e23ca325ce4b193e30a4339864b194d392e33a8c298c6a005c61491df1c074cfc5cc4dd9898e32923c4c6330f1136662a18c949b230a2439e4d7d8a7653126adc0fd21c933ae76e8092999743342c74cc998ba1aac2bb85310afe4adc85b8649151e169c74c866898bb1aac8124c4b8b5a0cdc9814b6596262f1c1448b769143146c42e485583325212252cba506922d1a017c09b2431007600e802f08550eee450860e84b7408c5a5425784b603c200bc017124e0c1495a82d9002e51bc493829500be4f3a02dc05b0529070e7798b64802f4ad4a3790a90776193c0e18c4b070e3fac62e84a50376215412b800f002e3ba48a9858e9897312ca37864f07760e8c2f094990b5a3132625d0a90c9e18bc09890ab038613820e2c34720a5070e85481c30a3a4b020e1c64f215207140e191db28de17842d6949898934f3479b48e78c62465c47343ab87561aa482c4c4784562372617c64725f92fd62f6941697630e9c1e392911de60b645b2d3cd124914462f886850bc2118c2884a77874a3d2c16a928d02c6)) (q (ReplayFast.packedGroup 6 0x33619684b10ed902b6005816f008e3eb411d8d77015a11847318fb7081a11247769082815b03340e48e19001605bc0238fad047635dc01d8fa3015a3df49c391b5229e531a056c0cd03923864005816f008e3eb411d8d7700763e8c07d805f0b0e32e436786db07ce084c05643538b0e35d2109cfa105b645620f7cfa300ea0f8a066c00b02de011c7d6823b1aee3e8c70c86110c2e3ee47db80751f5e398c0f78edb02e63a34a69847b0b0e03320f7c16f22ba153c74640cf918a3b6a041c03b298e1b3c36d80fb015e360c0e4856504d1011e0b7800b008e11740498d76808f38640898f3b030e011c04180e1243a441489f408382263cec1138d7700c612040b7921d019e0b6c92486e30f46204c2b290a107ee0fbc04190fb04363b6c7d981731d1a07bc340408382263cec1f783f705b6492436c8fab044e092c1a98083064a3ee4340927d125212c40f08e8d1f6a3ec465a8f1881073eac07d809702de1e4c109820f01063b6a067c1131e7648747d582271aee018c07d809700160eec0e48d4d0db21df41ac918706220c9c3c980cf0426083c7da8c8d1db63c647d8812d20510eee0b781131e7648747d582271aee018c24080fb012e002c1dd879d0f361e541ac83110f26033c109820f1f6a323476d8f190a7e3ec21ddc8130aca30e2023c1871aee38647d183bb0f0a061c6bb8fa31c32011c1ddc4810dba1e5c3ef861105be3ee47d085df2a223ec2023cfa31aee120402386d1197210947d7861102ae3ee219ec18d1db50a6637f817e844f127c24e8fb912523ed20e6c00b21d5044e0898d77030f05bc0a6c00b0125044e039822d1f661ba40b78113044e0dfc32484fe822701cc1168e02820741f47d840f980c6082c2b3849d1976379439286d1048a0d343da40b180263eca033c481289e3532009c1992695004624c8fb080173ecc00580111f5e044c70c801300ce3eb40888fa307c601a424d848101f23eac0588cac81f3043c79d81111f46025c08186d91dd102c60238481080a126c034845b0a0a02c478c851b1f6234cc42840b1808e12040878f3b02223e8c40c83c1062e045c08d8fab1d1a0eec027814c80cf004c0888fa300223ebc3088fb90c2e1d1c7db4013822638640088faf0016037406d80d51aee03e479d89011f46004c05880cd00ce3cec01d845b080a061c48b816f039a049609286dc839b035406e80db120215bc01d80f3015e072413586bf0edd061e01d93da819b3e8c7be80cd229e3562009c00b0226035406e80db00223ebc07c8f3b12023e8c23d81131c32002c23f8fb11ff2036c30b86111f6e3ee42ef85a90c5e1a5400940f99c3235dc01d849b08b603cc669822d053203e436e870b0e461e5c3cf806b1f5a061c26888d108f611fc0dacf1912be3ec20c3c565211614140c3847f1f62146c78c81cd040a06d20c3c0f301b234c40578ca90d8101ae48b86cf0f061b343c3803b090249243ae8d3100d617b44a1411380223ebc005845b021204340858d771f4603e40898fad030e03344cb83138b0e3eda0c3c6cd0f0e002c0088109021603e40898fad1e7604347d18d771f5e126c034845b0c223ee40c38fab23fa164c8c8887d1f61061e1d783d302060fe4481411382163cec0868fa3021235dc7d7849b00d2116c079804124b602042c986cd0da21df43088fb923fa3eac10494f5191a15147d040f99e763a646bb4011801603740088fb701f2386408686171f4503e606e800b00223edc9008fad090203e47d18113022235dc189860d1f72061ca18869520c1061e7d68481014e002c22d80f3247e16d40c38fb1093213442b28cfd0d360dfa189cf3b0f3e1e7436886db0b62329a0c3c5171ff209c484540f980160374058801198b24812005c0dd1f6a002c2b38f3b02263e8c0088faf0162055c2258ddd210502c630b8fb680233ed426380111f62036406d80dd0ace3cec4478e1902263e8c07c82df016103e606c80db01ba159c79d888f1c32043c6bb803b00c6044c7d1849d08b603cc3ef86dd22121b4465c8a7f019a0d040c3853d0eba019e2c38fac8023159c79d81131f46036406d80dd111e38640878d77093a116c204847f00221bbc36e86d922121df42a4853708c9004623f845b08ce1e5c368834714fd002e7da849d08b6002c7d780111c3210ec79d810f022635dc7d1803b00ce3ec423f8f391ed60cf46c14067821e35dc0898fa300ce127422d80f301f213443ce86db0fbe0b7c76740f982263e8c0878d77012e01a424e845b01e6036424085df1f5a3e8418980f90e96443c3a686d10dce4d6448b82111db605bca768f1881f30b7c189806905964afc1398f7d108217dc07c8211042a3c640968eda8bef1b442c38cb888d7060476d443b80ce025c034849d08b603cc105843b002a4434373879b0532443c2688d7708fe12040888fb11f5a3e8c30b8eef1f6d10ee033849d087635dc0888fa3062e0c4c7d58fa10bee1e743ca85df1f62102423f846b1c4d17de22d80f309a211fc2a2c5df1f6110ee10580670be2127422d80f301ba334466982990f3e1f1c268847b08fe120c2408fb11f5a4d9c2ef85051a5a151ca2e8544853301cc116845b01b210ea033c49d08b603cc0338fb1081211fc26889750f39019e7dc86111f46044408980690532019a21dc6d11cbd0a663088fa30226) (q (ReplayFast.packedGroup 6 0xb624d80fb008611fc016415d80ba471c79d9371031e3b6c10380071d1a00ac9008fb520fa159c7d8847f109501760038e8d014e00ac7d68d451a9a35dc36e86f700ba113c7d78fb320fa123c0208a15033a063c79d815d1db501767d68d4d0db21df40158d451aee12040038e8d0086029c7d981811f5e010483e84fb105a3ec4247819d10a230c4543853703ee01747da41819a9a1b743c284810849044e28281131e3105b66bb8f7d00563e8c9c3946882a3001c74681d10ace00ea089c0071d1a073c08d86cd0d9e1c1c36d81b3000e3a340e7800b0422083c7da8fab095e248c4498186819f13b407c80ce820f3b6c081c119051903e62768f451f650106020840d20fa1114076800b123d03d623d847f0856016470c40b1800e3a340158229043e089476d8f3b1e32072c34340419f663eb42b2800b008201546bb8057833a024a02ac02b00a901067d98fad0aca00ac79d80411aee01560098102808341f40208edb031e0532020cfad1f6211f40828565000e3a3401582071096386426581c90d0e068439040139f7a460c8604011895e21749b4847b1c3203ec26840079f66004c003801100823eb420694cb0a5e24da020c0070016322c6bb80410932040a008c01300160044220852f000e015483e848c80ab0154008800702a24e2202ac01300160044220852f2486322c6bb802b22260bec02b91ed1f463e847da8575020e127479d804101f23eb42308312800f002c0098c8b1aee15940158faf1cc6126c08080411f5a015423d84d10f3e1b4400389931da5015e2b5856d23d901560208fad0202004400985650056002c93494cb1c32103c48b8fb10dae11fc39b40418022004c2b2802b00823ef48c188128023004c2b2802b039203d470c805503d6078c79d8f19040a00447d6810504861c8c3688fbd1aee3ecc0cc81cc802303d470c81eb1e76078c78c82050132072400985650056041412187230e4e1b443d181131f5e01a424d90e5016235dc73187b5132600441a08f7d00ae3e8a089c00b022649346bb411381ea38640f58f3b03c63c6410280130aca00ac0e4810504861c9c3d187230da201cc08987b513263df4008805706a5004623d848700221342089c40d01ea38640f58f3b03c63c6410280130aca00ac0e4810504861c940fa84611f6e532c2c3872f02d903d600985310392159405381131f5a02c46bb81811e7600ec731840d126e532a01dc0f50056245c01d86d31f6a1c946ed41879f420f9c7d14181816207240ee8f1908d604a46bb80f500561b6436692d7122e3ec483e8e62825300ac8c4411380163ecc64581c9005635146bb4087a3de02ba035c91701ea489201dc105005600ec48b86cf0da61b6c39280af25ae234423d81b48003082c082802b0f3e1e8400086d10e4a245c04389930dc2386419f8f7d22263e8a02ec4b304fa08949208fb0800f3edc2168d770056442436889170102021c70c80071aea37143f48e83065a44c2020c00b08f612042208e1880273ecc009918b1e75004e7d98041029e061476d82070016322c6bb80131f5a00ac0898fbd0d9a1bcc02e938d022e446a02ec02b1f5a3ef436786db0d9a1df46698e1900d63ebc83e8c8d1f6101060058fb3191635dc0098fad005607240208d451c31010608981c9001601540f18f190132081473381050056002c6bb806300823ef449a86cd0da60f443928243097e1e4c188834306ba3e8a009cfb300ba11ec27d81951e76061476d80131aee04a47d78e630d3213b47da8faf093603f427c802b0302161c7be89930d9a1b3c3be86db05fe3ec443e827d1c32243c78c405d802635dc27d81951e76061476d84f902523ebc02e869909da3ed40c0865b247506067db909b0c2e18347d18fb9065a12dc4cc8647196504a60949389219e51fc323907a82534cfc094926d02a31034a3f858b0b5e1122094c05d02a23ecc99f81c902523c64015800b2402322c0c281951f6a3ad46bb8edb1e7603f4700816d0b0e433c27c864711c505b636980fd00c60264015800b1efa162c03f80751f463ee41ac849f06221cc2094c12912820174206842b0a66078c49b4113801611746458d76815b00ac2ac8f8d1f6900b6057840907d500ae0b7802b005a47246bb402d82da02b40898f3b02de002c01682690ae63eca016c02b02263cec0b7821b005a3b6a0b6c16f001602b40898f3b030205b41334181805605bc8e481131e76086c76d80ad02de35dc0b9814f1d1905b60c080ad0056044c79d816f0016094c0c38d7703e241fc8c98e8d003e05cc0b68eda83e3002c0b781131e7602b40c0825303f1061e0fc86c2830300ac0b791c902263cec005816f015a09a410d8edb005635dc016c173005902b601581131e7605bc00581eb1d1a061c6bb81731db63ecc10d80ad04de0604a4184fc830307cc0f883e90d0102b601581131e760d3c7d940838962011e2fa8fb8805b4704746402b805602b40898f3b243a0df2015c1131e7605bc7d9802b09fe086c0b6865b293d00ae05680831aee00b47318faf02263cec0c08e8d1c3205bc4628f19039e086c0b6802b044e002c7db80471f6203343068fb8810705bc0898f3b043605b400f81cc808f11fc2f485cd010500b60898f3b03023a3470c816f118a3c640e7821b02da045c0238fad240241f47da802d1f61) (ReplayFast.packedGroup 6 0x128c105809d000e3a34015804d1bfe005488686e721ca1c7c37b910f0392072c1228f1900aa3ebc0238e631db6012c9ce4055802238640098fad0016016405d8cd119a6103402e8edb00aa3ee430886091f46417c20d83030c95017600580111c32004c7d6805901760b6c04f812d1e6200dc168839704e60b2c7d0404d80263eb40268edb00ca011c66a8fb9063201747d14047802238647d780831cc6011c8e4408380023ec420486d1221204140038e8d00561ad402594a31aed01960088e1900263eb402c809f0086159c082820b0a6a001c746802b00161c8c12182450392072c1a180bb1dc23c647d182f9060204b47988285104d013618880430ace0414105802b001601347d1805d1f72015437b872321c501560038e8d0232004c7d680430056015202ec311002238640098fad00b2002c192831f1f563e8497a82f909160f7c1ad404d8c2201347dc4055851a33547d7404d800e3a3408c80131f5a010c2b38105041600ac30b83431f6e091403a87231f5e1bdc146401380223864021856700023ec401580131c65012e0418042808f063c7d940439f663ed402180470022398c68f8e18808f00ac0038e8d1f6a01346bb803d01fa020436686f3008e3b6c08c82072235011e7da804b0022386402c809f105a010c7d780011f621284204802b000e3a340268d77007a03f404086cd0f0e10f43218069013a002c6688cd30452011c10282091e323eac09687eb06f63ee48a8859b006e09cc359811d023e18ac26d4047813e00047d884a108121e1c21e8069013a002c3c9831101e212dc023404d828a012e0008fb100863ebc2508fad08fa001c746804b000234e47d84043808248149008ef709f100ee66785588003000470c80431e7600460038e8d03a20022000c05d000e3a340218f3b00aa3c64102809900020134008847b00763eb4052800b010e0c44078822b1f560c940328d2c810f113c24d840500d20414025881480ab000400884891f6601540f386810ada09f202ac04d00160294000822501e2146c69a801f017607041e485628003004401d8fad089e126c0218f3b020a11ec0038e8d00563ed4043820b0ace090c26881c903961e7c0008f19221235dc067875c809b004401d8fad089e126c0218f3b020a11ec0038e8d005612bc2368fb5010e082c2b3824309a207240e5879b1e323a4c7988eda8023010c79d803b1f5a001c746802b0016041400880ed092e12b425784b11f5e3ed40438fb90416159c12181c90396220405e8f191aee007c7de925b038e1b3428287c50be6151a008c05d00aa3ecc0588d77110234bc1d6882b016235dc69788810392013424d806900aa010c79d8105000e3a3413e8f190672046c296855b04563eac6bd8fa10bbe4bd400840b180763eb402a80431e76001c746802b1f7a1b3438380b10aca09f48e18f18816300ac01d8fad1f7a1b4c392849b00d201540218f3b020a02940038e8d001602c4078831101823c6428d88a10ac6008c1af928d017d030604c82050396356a02ac0431e76041401d8fad0056002c6688cd31f6a12741058567010e090c0e48881017a03046bb802308ba3ef4000847909a21b342828ddf0f0e1f142a3904500aa3ebc25c8def1c11015601d80551f59021e02e802b00763eb439186d11f7a35dc8848fb50eba020e07c814c80870174015803b1f5a010c6bb8fbd0d9a1e1c368810100c63ecc00584b9010e3b6c016821b1e3202640418211041e3ed47d584af053a0f343b7408389360294005910d0622020c078408789363ecc035802b00763eb40218d771f7a1b3437986d10202018c005828d1f6a15bc13e829d1e320c4404c820d221901ae0038e8d022e046419e4043808638647d9819d2391010e0038e8d00863c640e7800880873ecc0168edb03123ed40038e8d023200ec7d6802b0086017683e8fae8087113c24d828d09da1bf43c8920e80773ecc0038e8d005621f470c907d1f5e002407d81d1039e3cec78c91c71aee398c3e986cd005a3b6c74981891f6900b6096818c80230f8c7d1400980560174016805f022635dc0048fa3002235d441182db0075004602e858700590026089805d010e0b6c0048e63081a466c22240098226021c16d8d7700ba00b402f80071d1a004408d8f190142046476d8009022e03ec021802b001601ac48b847b08fe1b447d8840f0dca22841408fb51f4212740a88f3b019a48d47dc8fab042e00ba089c05d005a017c089402d80ba00b40a2c0530227002c835402d82da00b4043cd77000e3a3400881191db6046c78c8221022e017401588071cc6103422484450c9e476c856401180223eca01dc2df22b23e82016c2db014e002c0b692e71c9d004602e80071d1a010c015802d1aee00447d8847f00d6398c230840d1f6e010422485db09f100460168d7700ba03ec0038e8d0086029c015907d1f5e398c4c0806b0d9a1b3c37987070de2051401d8f3b098e00447da828d1db6062c4628f19042206c2008c007005603ec053907d1f5e260436b87a30936103c052856f002209f4089403b8056001c746804300d6120c02e841902a200ec7da856504fa46a42a08f18805b01740038e8d0056014c8e393711e76063c76d815d1f5e00b47d8840f010e081c277884a810f03ec2b285671f6a09f478c84c7000e3a34021802b010d)))) (q (q (ReplayFast.packedGroup 6 0x34d494a41f980da2d1c2f6858f0832187c00541eb80da07ac6c341f588322fac005883117b107ce2fd850283e310cc5ec41ef915a2b920f5c6730cea2fac9678bde83c7175c57241dd8cfa19ec7cc41cf8c6a17b440541cd80aa0c320e0c15520da161c8ad8d54836b0d1c1a48afa8367344c1b68dae836342cc83c41a1908a2bb20c6cb3520e106268e493710929061e874862521fd060626a8efa82db10642c841619b1a199c6cb415d869a0b1a0a8c141001505362aa800a828f17cc2e492f0825f115473d4101876e397207dc54d0d4e4092033c0fb00cd03366d584e681831814535404b9c22076a015c9e50202004c275811a8027011c08d89e3009627cc4f29305019a1fdc40187b10ef627a401589f100260f741168da90a5e1a9c4f584ff0af64f5a009c01313c500ae023811b13c6012c4f980cd13d2279498288030ef61fe43dd87a713461c3c4c4846313da49c442681cb0055012e023811b13ca012c40681008097012c2f683a5139d012e4f28101008e046c4f189e513720d3402589f113d232ac06086a50a5e27ac71f8433254204bc0a2c35719b504be08d804713d614bc35286452542415c4e7412da3d60f1c280812f18dd047e3549350808f011c08dc9e709862792060c9e50bae26e2023c9f513d6190408f89f30182194c3fc87a713d2426420c8cab0ff619cc3f389cf09fe279408d852f13723fc4844838f008e359c094ce610bb9033606689b8823f046c4f286ab0a5e012c4f8811d13d627d44f6948f20ca524208ec84f0d39046e4f784c913c9045e86692e280971e344fa92c10bb627a408b92a90bb6210c2c4841912ca012a08bc5db0d0617b49548a77139d044e2ed8b98820f19e43bd83dd045a23aa080c4c913dd03e633a87d681eb0e246578eab0d4a0efc076d08f0d42522a067c52f25410336328933f139e03044f284c913de19643ff86c717ea17c427f825f028d03062e989e4817f0fd42c540bd96962e0412d8788817705043c440b18a9e13c421989aa815b153c6b540a5a196027ea56858a8117007c8354087856633e2041ce151c3e0ac46844081a61e0e8203ac5ef0efd01ae66e83a080cb08e45a9405d8c8214ec26a86730c6640144a1880b0d96412410481050f6e127c192938f09e9015e28e904080ab058c148829321ae11dc01b404d8b425312025d1a913d9011e2ec8df280574f1c4dc4013869a26e2007c06d0cb1002e0078c810026303458d800b075e0f1c4568c848017002c9438b7c801f002c5be83a5002600ac4a892c11dee23a4208800f10520bd4098908c80874cbc27d4041a2463d42017d371005b448c2c7400f981a00b4007878d0055003e58d800f005a321458d834d0056191c0058b7d12a2176c148829312d6156475b8ffc805b00b4640802b0d4a321458d86ad181a002c5be8def115900b6009802f005a00ac3248c0d1902010464283c71899010658d802b0c9222b41d78c4c805f00ac3248c8116360e2c3368c75187610cc0168001070610fc0c7937e805b4c3c8fc93028057320c0058b7d0a264a1c6428015875e37dc8234013801651bc5be400b8016005c606400b96360d2400583d105b60d5c00780130ce619d466c8c8518f60e2c1e38d0d259e28842f88ee31549004e1a4800f179e00462f68635051219c2007c5d71875002e2f68c8300da370c642864d078e0d24317800b0cea187463d90550fe9002e641806d179e18c432a86790c421d9c9798b1a800f0d241a38ad8800300047d880071f5a101c0058d770056040422e847d27b9001e7d98013081a005422284b31f6a4b8c867800b1aee004479d80011f6200ac003818b118a3bb478c90830a4e141c7db8461140d001e00984b31f6a3ee424b85931db6001c0078d2a800f08540058d7702023ee403180011f6202740038e8d00563e84017831f0da24d6437394a30f961e542fc8543098611a2007c01309663ed476d8fb9000e3a34015800f0d9a1bcc40f400f802612cc7da8edb042a002c6bb8101000e3a3401e806300223cec01594a3005a3eac19284c32336003c16d88791c3100b6077922e802b00b4009801500ea3ee4206800b1aee004479d80011f6200ac22284b31f6a3ecc03584fb03163b6c10a92cb03de0c9485683e51f5500b60208012802b3edc0058d7708c220b2005cfb300223cec005805680273ecc00980111e7600240008fb1000e3a34015800b031a062c016812f237e3c647da85270a0e3da2009c0111e76002410d80011f62001c746802b0392004c6bb803d1f6606340c5806b005a04bc78c80150ade3ed473182110a0e040435e401580223cec005826f211e3abc056401380223cec04580099f5e004479d800b1db6005400984ed1f6a3ecc0ce91bf039247240048e188027004c0008fb11f5e102425080431db6001c746802b02c1010e4ba86f4802b35dc0098e63000e3a3401e80011f623ebc20484a100560404197808080273b6c23d80011f62004479d847f08fa38647d680590e5a3c6400981011aee471c7d94013800e3a340088f3b00563ecc8e38d771cc600f404081290d9900460038e8d0056002c021820b002204142b38e1900263eb400a847b24d2072412187230dee012c7d78047020d012e0098fad002a00047d8840d01e900560088e19002a018c71940158086159c08280011f62) (ReplayFast.packedGroup 6 0x193c07f42b58c9a253a112c64d074a4a541e39291204a08947b7869e80e301c468882bb056a3a12159c32d06550a7605c8347283d0a4614889a113a208e44ed429194c62d6452b428d935227e2032c00b00ca2972142c13f0f1109ce3398c431b0909be2f1826d1dba0c1a12fc2870b4507be015825f141a07bc2f689d3267e28144d342698a2629da0f7c25f03de2832133d0a30ff60d94310887284bf249c12f40818cfa0e9c81283c723d604b468d808084bf097c13389d30bda00ac01383a7023a269c1448e6b1405097e4fb826713a60d242f686490056009c1378a0f023a47ac134802b0c6a211c01385db11d23bdc61b809f293249b40de91591a16481ca558399140e17c465b83af04be2822137c9f704ce274c1a4802b004e1e3408e82699416173400842678a26211c1868a7700a9097e29c868c84b701f46b8809101264dc401180dd1f2e113c2228f9a84a7237409e813f148509166f783d6847714c482d411d848a04744e58631138602e411d87fb04b603ec35389c50cea313c4df852f2542094a12dc25b048a00ac08e89cb0172174c46a899f1b1e270212dc9cd023a26ec33989cb0172174c12d83af106a411c6fb81b084b74a1c129c1a1136d047612d89bf048a04744e680fb138a19d4129425b823a273412d878d1391096e122811d139a03ec4e280b90a5e27044e185cb0cea1aac94589bb1d9a4a844db411d84b626fc122852f0172270c33986ab1382135408e85db1392133c219802b04be26dc2f68d2926be267a12fc24511fa053c8f88eb90cce3a8a08ec2450d56162c143811d1dee1064122802b10ea36ec47e899e823b270c05c82450a5e1a0c4e484330be604743cc89c484b719cc129c9c3138216ac05c4245817213244e3403b896e00ea0e6d31b039902de29980b6848714bc237423b8ba633c2115c2cf033500162fe8004845319cc4a142278c8220ca111c62d0d4508867a08826843f17b494d421b85c60b9493942138bb616320d0c5ed1d810656880858e817302e410583a72902084c4168dcb032a26f405c820b124e0e2c10d8afd0336156410f81a106ae3f8a10fd33f0171086e2638b04842706544de80b904164adc4d84195905a082c4938aed04260ebc1e38b0b032a1a2c5824215874e5202109c20b124e2bb405c88f3113a2c0c0d7882d032a5104582419581720e9ca40820a817302e431a8ada8173084c582819515da291c11c80b9161620b46e58641004e08542f683d9158d085633c86cb0ef62092109c20b04264adc4de421395fe20b4523813d032a2bb41198027266e0b343d7877b0e3a0f741eb81d503b60ebc0d782e704290656493820a817302e410586450daa02e41c4820a8173084c57680b9160a082c352864515fe064c56d40b9937a02e41c5820a8173084c5828a4715da08e4105802720de02e413587fd032a2bfc4168adb09aa34a40a086151d2d084e1098a470416009c07d8b030436533c4de8aff196218cc3d48c4f0fce2bf405a8ac68437082c1c48adb15da291c10580fb16061a940138635043626f409d8233078e409468685350be2362c0d7868f07422b1c0d082c90989086e95b820a842b4dd45634213948e2b6c1438aff02820da43b287ad1602139202ac05508b1082e5848adb04164cfc6c0420b84162c22108c5ed1b0d082e56381f18bda07be0138ee683d72ff41a48b6c83c717b499f8b6c82c718d43f382891d750516047946f03d605145f38bc30bd6023c40783a5251a058c16a8ed717d617c40f186af17d2191c8f58d0b295507ae0f5814517ce203c04741eb94ee023a0a2c14517d62e940f781e39bde023a0a2c513011f2ed40478ba503c62f9c0f58be9168e172c0f8814517d618fc2f9900319de0ebc3f284930fb20a5c1118bd8828b078c5f38bd9086607ac5f486a50c8a42442e584a5174a2d1c00581451d9907c604784a503c62f9c0f58be909f607c432286a517b2424421983571fe507c60478ba503c62f9c2e58b4717d618fc2f9900319de16141d787e11b52411447984a8811f2b945da81eb17d20e240f181eb17d2023c9878f93054e19242f3862f268e145c9fd408f8002023c10581e30b1e433c5f381f1055d023e0f181eb17d24334224827f0426023c1088e572675084e0f58be90712078c8668449168e0d1c0f58be90c924cec85b85871bda40b4891420b8416078c108858f219e493c107421183d60e245f4420f9cb635b2105cb47068e07ac5f483891f0d078e0f181eb0f1a2fa20f1cbb503c62d1c1058ba5069207ac5f485db17d619cc32388f115ca30dc2c5858906ae49b48668ce3037a17042f89042841707ac5f4838903d638e45f441f58c86174474741eb83ea29d40f58be70c7618c45a385ed0b92194c3fc87fb0ea2082c1078bc31e6e02ac143938105e5083e84f841917b21b24005420b97be19d43f341f5968e17b40fa42058ca61fe43ff87510d8e07e681d816519dd07d60f58be70b9207d431d86550cea2f7c3488f3703d62f9c31d85c90ca61fec0fa863111e23a445ef852d1dbe06fc21c83a70c0242540ff8eea83eb07ac5f3863b168e2fac2f985c91e362b920f5cb470bda07ac5f581f50c7201b4327858f050e2b941a3914b1e060a5c7c541eb8bf61c3c5a385ed00da3aac5d28ae519ea44a41d78c2d26c619f40f581f924da)) (q (ReplayFast.packedGroup 6 0x1ea446d890b1d12244203ac08500ea22d404280751112000c0428075011e233c940871b0ef21712047c0750006021404c8097018a20fc119813b03a61c6c3bc93c7111101d6001808500ea025c04d8349043e1d5c3aa871b0eee4a041ee8233020205c4065808e82e3021403a8289011d040645192b71079032e31a8349012e026c080408f811e4adc0154003810a000c18080970136218c43588710c66219c065885f051204060b886250659032e001830110d60214431834510bd03263528224810b144c042408380060c0404c809710d6020c46d40c5a56e01d2042c3030006026404e8097018a260c443895d24e21f0c38e8084818b031406580c90606002c4bb8099013a025c93887c30e3a4a640a240cb81920c0c68081730202252c0b98099013a18cc93887c3214e1c741d28ddf019505ce03a86ab0606026404b894d254214bc49f85eb03b223b2080c0991bee44aa065c0750132025c65b80cb25322382065c075196e24ea064c003018a21ec03a8303074a32dc22c40c5860601d400183010132027404d8565018a21ac4438877074a143429c87c30ef60b5494385e5075e0d0c8588836818b0c041818099013a025c0628983124208e40eb84d912e1031606292810e361de411c8244818b0c0c1808099013a025c46d89130a1a1f0c38e8082810b4a6447f4083a532242a03ac075060224740018883012e026c04188d70bda087c3ab87550e364a044c580fb133a2564339897881070c0c03ac97b12b2000c4418099012e0c7c04c809d0e26429c18340038006027404c80830e9e429c03a830712f501d6041875500064cfc46b807501f6267433985ed12f22562041c003267e235c180832f123901d60018075267e235a03ac00311f2000c03a897b0cea0c0448e8635065901d600188f90c6a0c0448e819b259e23cc4a2899d075e17bc33991f5115d000e180821500050036317839b215604c4270400381061924042800321564782001c003018a0e5c03a933f074e027404b800d1c7a39140648e0703c21a043328e548193027404b80c8801b000c0628397001a0b5c03a933f074e02740f481df0d02077406590011eaa0f4c7ef40cb8cc65262062c00d000603140658099013a22740808e6d1bfa3c9c1c5836b06da456c8e48f1d1d963c5ca328d4e8203021432490ab01064782042c00d00060b5c3248083267e0e9c04a8099013a025c00f803303760f2c94a83c5010a0e2c7938df90bbe3cac21186111e4102162ac81bb012a026404e93430cf614cc042909d01e239b46fe8f330212042c7c68d4f02ee3c42042c1bb003e037412a936103ed0116324838b1529003699f800301060034022838b0c9201d404e8097010a37f41cb84431c8a381c064c3d306ae38d2042d47f2489011604c809d012e3c9c71e81b9010900363248083215647aca3f84e08007192404183a7012e026c1cf8fff073207141b58003010a38a471586650cce4d7c84e855d26d60402001c3a707324cfc04181c5012a025c04d8003219a178c2f382b909624d7c66e8665016638aa001c3a70732020c0e2836b073e06ec32480950df2000c01b90ab0bcd000e1d38399010607141b6838b1ffe192400680c9012e026c19380031be2383c19c86fb1162388c67d817300890ce6714944b213a12c42f141c5874e0e7c7b9809d012e026c7e98e250abe077c0e28fd6864f01642c741c5813639a44c7833912ed021e09f800a81070e9c19e81bf267e08ac03a83a70c9223cc1a9839f075e0f141b5838b05b226343ee80870106222444688a3107a22644598635047a17bc7054083812e020c3319390810735a41938082810f14b41d388b1010d01d699f88b70c9201d41a981c512250d4e1d380950132027404b852d11e606fc1e283c31e4e37e41cf8475111e0b6422f896a838b236c04c809d0cea242c93887c1039d01d699f88b701360e2c46d88910c6a0a2403a89130cea17b40e240758c6a4b3c115898d1242241409a86731d7601d2193c32722a90d3e04d8751043d0d0e1c58fd6867f0a24448433d8d4a4e4219cc54312c50cbe04b809b043d0cb604b809b043e17b4828432b8512226a180c92706010c6609e802a860323e41d1831911060c0404c809d012e34144bd895924e21ee494c431fa53223e218cc8d506010c1e938895886030254493831910ae0e8c1fd8927133a25b41838301124e0c7c04e809912f6256493887bb0fa21f0c38e831907a2031406480970c823c54a1987bd11f24a64417431f86020c1c493897b0a6e25b218cc301124e25ec47c8959027e2462189c4fb216d0c1e493898a8603249c18041018c36025c04d81010626385c70d85df0b2a3882080c61b060e025c04d8e2d0bbe0402189c0970b2e166472985df1bc50c1e04e80971c9a3872180c30128a6220a180c8f9060226743398099012e0c0c18381d912b10c1e2f688d686073d2c0e64301924e1aa41d183bd107625b41808883037e51ac21c839d0bbe1a7a180c8f90132025c4ac81411fda4a6217fc5ad29150afe8b0830e8573178c6e985e6846b05140098da9046a29aa056c0ad0171021e11581bf1d61020e041808719ee0ae47064087857e021a17dc52f03110be646090cf1b690b9e339903c85cb49b489d42b19f3e0ac46e642dfa8162fd2167c4c709e50b2e2f6818681ff) (q (ReplayFast.packedGroup 6 0x2be414485d71fca17742c981c50636254c13c8732838b335c66c905282e7335c66c80e882e305c4092cbb916da17b4327801701720d5c14e82891f0e05cc09285db17fa07142f88351051217b481d82ed0ea60ebc3a0837f052e52820e2c3291fce0ebc625837e82e7005c14e85c70b12193c8a8931b0b8e02e41ab82891f0e49b40de92e482e301b40b8806d002e009c05c8125053a05cc5b782890bda239a0b9c0170f7e1fe43ff88030ea21d0c3bd8173075e44a48238b4f0be2032e06585e282e701b4327837f04020a5c2d682c329420a1c45e8f370b1e10a47944171804e2eec59e8639278905861358f74824b0d5c14e8fe48033154400c41059712000c2f6834906f218d433c877b0e5608243f78755039e1f044b4882d024a3be42618105097a17c41928c630dce178c2f093ff0db60b242318c8f20760bbc487927118ed049641685d71651046633985aa8203118ca4c40f58cce2012076c667214a19fc02040c5a56e01ec3c680ed00f6027471f80c501ea27ec5148a31086604042898356820302744e285d7069a040207ac0ed00f6027407a8be1183e2cbc1a685d700fa144c1ab8b8d01360a24891881704b5040e08081ed01e503d6062809d00f638fc07685cb01ea2c8c219851306ae0224080cbed1fed03d604e85cb018a01ec71f80ed00fa03d460a834d0a260d5c017809a81eb027403e85cb086600bc079cdbd0cce3702062c07b078e0312076c07b0c8a255407a807a813b01ec289809c81970b246c8409d80f62d9c5d9809d18a217b4013820b0512239a04ec09d1766009c35280b9069a032c99785c70022144c5b340cb8f1a02061e380c501020112062c6a50c8a1a8483a837e813b1a943228bf7013a25543c783bf195e0e24076409d97ee42dc49684fb071a24c2044d419280e2d5a03dcc530112328c03d809d1c6101ee5998be5050e0274650801718460d340018b330112328c2ec86590ffe1d0c161829b058e01ec31d87f70f621f344bf8f131ee21b14313862904120ee48b58c910e6207d425590ba813b164c00b8c2317ca2ccc1a680891946176432c88030ef61ffc3a187f90ebe4f1c8948209013a0a245c88c7f267e363c55b409d858609ec19083b908020a92044c09d17ca022451a8c7f027e324426a88e9050e3bdc20c80cc81571aac089409d924e308c599834d011228d403e8ca10ba2132464e86ab098631a417d852f0d02026c1ab889f05ee178a04dc1611b29022626492b7193901a609f836680cf17b411c9444809f3e142dc82e11f0d00e60448123009e043c7ad81111fca03cc68f8e43202201a424d80890122448c9a5937100723e5475490091cfe37ec171841703de02e403383410461022680c804f0112043c7ad81111a3e390c0c781991de23aa49328fe51c860b6c1718fd922b23e52027c0031a3e390c049906b220205bc0278f951d52027480e809b2022129c05586dd0e4640640c7819d1de237a47ad8417023213b407b83db1a8e09043c58fe505b60f44188835481374064835804f1d52493401180931a3e067420b809b088902760498d1f20d6013c04e8ea9018a105a04ed06b0046032c04e84452021032e259809d202103160ce9018815705bc37b9019031e040c778409da49a4024202906b0072347c72184811a9a113c092409b892e402472184ad202a39fc20383eb1a9902663249404812f08f4005407580ea005c4ff407580ea28cc33a802b07a218d404b8a190bd619e43ac80990b160a1c22c89df0692350481d8739075e0b246a889b28133171c4e58075012e00ac31a8a330cea28642f587d70fc60d3400886191bee277a04bc097074e01d4519802b144a026404d933f13bd026e33a863523be073c1d787c1073a06bc7839270813301d45198097074e19d4015863510b20b2416a89df0bda0d2482991df050e0ebc2c78ef3084e0f2a04bca25136600ac0a08075146619d41348c9513bd025693a86291a5101d65128075147e03ec51c83d1005613f404a8075259e28fa04ac9b304d6053c6cf4075a6ae025434180750ce600ac31a925711e5025601589b30ce61a0c03a8a251af230a2047c3470ce101d62f685eb13be29dc50c4015978e29e40558b4a8007000c00a87f9001d005600a80750006144c3df80990cad00563a88015012e026c04e808f11860cac472408f850e000c79b808f0129027610f80750ebe000c81f88b4813318f44b84085839a116203ac08500ea031449d8f4b018a021403a88030ef6253447287bb0ebe026404e80cb050e0d94314850e818b021406240cb9f760052062c09d01321eec938807504d2073449f407580ea0a1c065808f0189032e3a88015012e026c46182eb068a226a062c8bf012b22d404e80990f7649c44658715012e4a64115886280eb1eec38a80030132027404b8f3700ea023e04b834f00290216401877b000611ec04780951e6e027404c87bb24e21d7c3a88715002a025c1438085119622d494c83691a7a218a04ac47b012a3cdc001409588f6025402a408f88f61d4400180951e6e0a1c04280551185021604b809b2669020e16a826904dd01d645a88c3253249c4431822b1195005600b88db002a22dc2f68097013601d43fc8751067e0bc200ac0030a264a1c00a892080eb000c03686530c7a2442001c07501060c0403a80030e2e) (ReplayFast.packedGroup 6 0x193c03282db0c5e028c0458c491312138409880d50cfa4a52051c64f00ca04942c78429014620440aa852b275225aa0aac5ed03ed028e092858f0832019400787f90f4e01b405183cf0421028e05181f5024b019416d80ff8c9e022a06ac64f078e40ca032d31b00ca03fc297864f03c2005c006862f09a6003c3fc87a700da03545a98d8f09c646bc52b841913a20e9c115858f04b24e6402d40d580ca03fc29781e110ea193c00b862f09a6003c3fb90450ff21e9c3288125273205541d3926301aa0e3c12c904d00b63bd20aac06501fe0784327862f09a6003c3fc87a70346003c3fc87a70fee4114006864f0c5e134c0f080ff024a200c3bd87b10ebe2de45658b6314ba50245bd863d22524f1c09b8519075e082411b8f791706150c68183b109ea10c40e641258a5e03ec9598b8310b64f849ff40ff83c2003432780170c5e003c401877b0ff21e9c3af806d1e6e0a1c07f8369026a26147878d8f219a49b42708cbf1e5d03fe5a88b5316aa4fb45a740658c9e078400b800d0c5e003c401877b00da194403281550d62049495480ff0bce41dc73083af034252ac825893d1f89049679b82810ca24aa42c38e61219a49b48ac915b0fba1384028886d03822d3c05c88490b8a2da207fc3a10bce41dc28e94aa80cb193c0f080170c5e134c00788030ef61fe43d380ff024a022c2c7841909c606945a98065278d0496327808b176103fe31784d301fe07ca06ac651024a03520f9c7a709c62de40058273170507863278202838313e445341a5936a2b2a0d1c4e301ff10642c7808ba19a49b40e084c0808f18e4102400d8346011c0a2800f10061dec40087d5001a08b42b484c90a6a02e49a393c71739003607f81a3008e051432884f9001e20043ea81e1001a4d1c1d583870a6a00ac86284c914d9003602380ff0ca213e40d181e10c9e0e3c0f9870f215e11cc1b58371001a30b49608f632116138404581a483c3003c3fd8ce70c621dfc2fd8609203506a69b8858e8347011c036814507e213246c28bba81ff03fc0aac5fb078e088c96040ff808e051400787f90f4e01b41008d85098e2efa023c64f001e1ffc363806d0ca207a40aa83af0346398402380ff03430dac0924047808e3cdc98d8054808f07a40aa81a3075e193c00788030ef614bc02381a1211239848258aeb22522eaa0d0c1e902aa0ebc0d180470c9e003c3ff86c700da398407fc0ff209617c45758bf51699011e0aa836b03d2068c328864f024a0dac1bb852f0ca24cfc8448f63008e060c68f88c9074a0c3a023c1a119e6011a0d0c1a10351068e0aa864f00da19442c58d490a5e21d459a933f25ca3d8c1bb836b0306406427f81a1834615d4950415583d2003c3fc87a702aa08040aa81a1167e36220d0c1e1034108065ee8bd517924fb45dd41f7801e1fe403686310fae370c33a807a83c30784327820082ab07a400787f7208a1fe43d3852f0342055498d847305a607da100d18d05a200d44b541558342055498d81c103eb163c21492c105b224e20d0c1e903ea4a1c1008673043e150c5a281a11765087e3398b43034220b2100cbbb00f62d3433a81a083ef2f745ea9099083224cc2c741f583d2003c3fb87b10ff21e9c0fa8bdd17aa2eec31e888b089e42620fac06d10de17c4946800f00da21bc2f885e108c619cc3fc87bb0ff618c4960877f09a617b42848b44801b0e9c00641e987fa03ec3278f0b1ef207a41c8880c83d317ec84e85e083c30a4c7238f3682531cd409441df850e17b44c240cb80da2a2c13385f10ea6032a0eec5ed0c6207740a2800f0ff2132401387d683bb001c036864d0bda18c435381dd117633d432b83d50c3a0ebc9938ef883bb03ec3188ba30cea4cac7d486568007000c9f2405d800601720ecc00321c9075e001858283a7000c87341cd800643f20e2c0030d6506d6001873082e3000c3c9412980061bb208bc0030d71035632780d50b16170c08b85be81ab05c4327801706fe0ebca4f81291e6e31242c780d5036a47a48ff907d1dea037468382471abd06d61ab904b02e64f9a06ac1d301aa4932094c1710c9e005c1ab837f075e161c094904b02e63f742278fda82e706d45af834d15ad04962d681d902e205cc98d81251e6e163c21484191892193c31784d30b5a07640b886310b660aa42e3803712d604c4100947f038a347c42981f7133619643fc87a7079e1e9c3eb84e31e7d071679b81d9002e0d5c2f185e1000a0e44243848519ba1a0473c947d022905ce2d9864f24da4c7c0c181bd1009049609280171e120d5c0e680170b663f7414b85c7038a0ebc0eb817317520f543ba84570e820b120ebc3af002e335c66c91df15f107162d685b30c9e0804154931b0bc207148558f870b1e00dc21484c316c907361ab8f090b8e075c2d681cd03b33d0c1e38de726c619f42f0827d0735075e5ae8ad50b8e193c1ab8f0906fe0ebc1ea87750e82075c143858707c20b1a0ebc64f06ae527c46c8ad5270e163c0e9c64f22a2014c01b82d91021073646c8b9b1fca193c66b82a90b6616b47f385e1215607147c3858f09862d9421493ff006e3a2c5c482010c12190488341c5a4da060c0de8dec82e73c241ab8173051216cc7c38587030637b20b9cf0906ae07140b985930b9617747f241738092193c0b9837e838b17b40008f0906ae))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c0f78389004e053c135854f14fa052c47485db050e3a043098394829702b401e814511be131c4b28bac815b00f401d838b03de02e41c4800318aa2edc61e8bfb047a01a49e4403b807a249c01e80ad1dee23a42ed866b00be19ec0718965250a45dc84b92a926823b2401d8220815b40e40018c5b18aa2edc61e8bfb017202b4548814b027e066c0018c330bd60174416414b80062edc0138163267e2daa056c003004e019c040c08316d501be95b80808007000c037859301074cfc038c3a5010501be01e806f07a201c41a480ad01720d5c2e682e719ae338c3338cde815b01bc03883490006009c05c85cd00222eea038c06f07a2000c2c98b6f0be6075c05c829d06ae22b41d788bd015a2cf401e8649017207bc01782a706fe052c0ee86eb00e204fc5b141dd807a199c2c3915b1ff600f419985df096e123c6648b61098e2da20a5c03d23d609b42f383a1073203ac1d38056815b00f4324815f1afe027c15381a1029602b20ebc0b9007a2dbc2f983d10b260d344568357075e19241c5837f1fce0636987833704d904e62f9940080df40e409c8b3d000601bc5dd4139827202e42e6818d16c6075c0f2803c83af00f40018b6f0be642dc27b882d059e2da209ccb9d169e000c5ff863500df0b9c05c4003804e005c05c85cd00062e74289829d00222d3a001c51300061ecc3b981dd007a02e41a685cd002e009c1ab9129278e40e41d7822d038a3f0445e853500de07bc017851925c229645b4869319d101be01e838b16c620b480f864300dd000e0ee847b007a02e41a685cd002e164c013875f0f4e144c1ab9039038a2cf445c81f107162d8c4168e3f1fba42f432184d5086e138c0a1813903ae000c1b087f083e32cf40f78b630b4a04fc20c8f2d06d1077605c834d0b9a40e428981dc83d7498482f41dd804e00f40e28b61167a17ac9308378838b477ca118ef8831b009c0b8c347002103f607e817703b100f60ee81f1007905965fa81650e79032e14480ca807b077401e8287038100f60ee818d03d607cc5b78639017222e400788030ef61ffc3a187f90ebe01b41b2836906c20d8c00b8b4f06ae0a741ba9129278e0b1c14b8321076601cc07e8177294600f43668065105a3a940e281710bba10d43e741f382d607720c6c1dd02d6019471885dd0b12063453b9096831b4c6c0c6805483d72cf40ee8631001e1fec0f1c02704d24abc5d641dd97720774549933f002e07ac5b681f303ba2a4c0f1801717fa18d40138bf883e70a2410541dd83e607742c78419017630fa0f9c02703ba0a1c7358c3e83bb07742f68b6c83bb17ac1348c348347256c22a81a282d700343268e31050e05ac4c2862f03ba144c7878557190d077600787f90ebe0034718828702d607cc1b481410c9a0d943178629130a19dc3d38513219a49b427084e30832427c2f68a9b112a296a0b5c00f10061dec0f9816b01be05140ee851315862cec2e28a548117194471885dd011502860dc80a100be430c1af8e5083e73dcc16b92cf0a26193431781f3190e3cda0f9cf7305b20e9c94a81bb28b644dc3268bb112563b1c86180f082d7144c0b586a701f6003c3fc87a70f760f1c81283a7252a14d40d781f30c9a1a9c34f85f1035e003c3ff86c70ff21eec03680fb01be17b445d86191812142ca0c41f38d0607cc04e8b7b170a4fb482c8b7283e74764285416b8c9a1a9c06f8513078e1a7c2f8800f0ffe1b1c3fc806d01f618c40b581f301aa03e46778b7a83e705ac3538513204a14d4006800f0fee1ec43fc806d01f618c434181f303ea363c07c809d155a4f5c55941f582d6003c3fc806d01be1a9c07d86310c9a1f5c45d8675174507ce31881f31f021f5a0b5c6a70a26409429a800d001e1fdc3d8806d0bda05ac0f98b3d16924f5c5a141f39b1e299452f93d714b105ae2f686a70a26409429a800d001e1fdc3d887fb01f618c45bd8b7f16f2476485d816a83c313fc6e841cd84d202120b5c0270fce2d8a08fc16b023d06b6264809c81eb03d42bc41a79d4e02e2027cf85009e069c717416b995e09940b5824f062505ae1328c5701bf06b406f931b11ed037e0d683a91d56037c79b86a9077e19341318651151a0ffc17a8b27279d037e9a383bf0c9a1aa40d683a904c619440f08c97151a35cc06f83ff10420c1417a816b08e220a20d6c6511d5632bc301830524da4c0c48a41ab835606b201cc0391c91046e08d8a6f027a2ef20e0c58b0ca200342ee41a5998a0e520d1cd1d08c23af20afd0cd0b15035e163873f0e8a1d443f681f881ab035c06a81e1181d049614388e881af035460780d7001a304206bc0d5181e176c486864f0b16162461b926d037a47a4a5c40d581aa17c42f98c1301ae057c60840d7824a2d4c2f680d5173e17c4036863b03be3cdc9ff80d71815049606a85f30a26304a06ac0d5182604945a98aef1aae0b9a0a3c3a71efd04960928c110c92080a092c0d51826241c82383af024a4a1c5a941259bea085c2f68147062e0d2c24e81290769035606a85ed0349035606a8c110c7603540928c1081ab2bbc2e680d5034606962898b5283472e7c5fa828905be1f8c30287511b220b247b9412580da1fd4289812483430e9c1e54125a8422d4a06ad2b7001613245f940a38ec218a436f408b813e4562006c00d00ca022c0ef8f368117) (ReplayFast.packedGroup 6 0xb5c0dc80f0811f00a4214897d084e06841d7808f01560122047c08f00524cfc07f408f814200a499f8b8f266631f431985ed0ce621a40478b30815731f43198029267e2e3c2f680cd0143028404e84c91935028603d86a726be00a203cc4c3000500a603c80a1191e2ad401480ab18fa46ec0a08d29217a18949914029805201e406492b717c502ae064802901564adc03c85ed171d02ae03c80c901561aac2f5826918cd02ae03c80c9019e02842f58c66814300a495b80c8805300a405589d9014217ac1348a12814300a450f8029002e004c064807900ea02ac4ec80030d5626b405d841f014102ae0148079019201d42f689ad143e0a8451489430ce60312050c0cf142501e603c80ab001e05ac03d810314c237bc0504103819201b40b5807b0ce6159415193c480f3003c3fd816b00f619cc3188079039a1f9c5bd4079a12601e2055c00f0ff21e9c03c8017150603547448c14814319cc31887f90fee200c3eb90450ef6182c344407982d607dc2f685eb168a09a45e040298052000a03bc23322f6327c935402980f200a40b780c90aca005c150807717462f8c5e6823305461f6c32b87f910021c5438181d502f2083409094c1036d01de0b780790542005c050841900ee05ac03d87bf0ff21e9c27480d5046605ac03d87bf10061dec1eb83af0ff21c5470981d503b60ba40d7937516f501de050841902de01e4150814f0052005c6108c7d046645cc03484e906c61bfc3d781790e3a075410681b70e161bdc9ad84ff1cfa2a3c03b40a182de01e41508029002e02846108c7d046601a437f8d92814305bc03c82a1019215941518f2d1fd101e60148a73156a02847928aa2805301e40558ab3002e2a0c014816f01922ab459c8433201a172c526807d069a040a055c0290156032203bc0690dfe04ec0bf807702f205f499b90e902b2056c3d783610e3a1cec0db870b022e100c21784451d7101e60b7814f029604ec01480791632330c6b285ed0bd62b3c1348b0e80f305bc0a7814b027600a406486ab00fa018e69091c90122024c394859d07da007c06c8d3e8053052c06486ab002e02840148063046603546048af3235e1ebc3b383690512130c5ab80cf1805018e0648aa11546018c0628a990ce60c8a031ca4d00fa052c06480a102de053c17d8d170bae199c6924029829602840148c7300d21bfc0bf807d164500a60a5802900c601f403b8079014203242b2801715e6293458c937d21d201a49a484d50f4a1ebc313836106c61bfc3b987b30e3a05e40ea815b036e1c2c388870d022e1dc4217841d0816222c2518547036a0ec41eb4029802e05bc0a7814b014200a432f8667025e343c54785b7034504be3948123025e3a02014ce77151e054468b91c7011a00a4843415180e64bac8f4875a82972f5c00b8ba314e608cc571807d179a052c4309336829705bc150817e828f1a941c5866a819303240528ab0819b18fc75f40c981920334094c0a5039a2e2a066c07b0ce6005c06681451746019c3198bcc819b19cc2f68635019a019c04a800a819b005c04a80d481931a0c04e83c70192033464d8145156234342f88b2d0bae04a42898b8a82530a240a882de819b1a0c0d640c98192144c0648683013a005c066812589922e2a066c683013a0334071c4c91839033604e800f10061dec3ff86c700da33bc39593290992127c266832504120ee44b981288193073403d8155171609cc5c240b9850e003418240ad89920512052c4c90005028609d813f1545020668b812326e2421a021c5ed0bd62dca01ec3c71ee62ec444e80a122b100ee00589af0289009e0cc819d1a3e266a001c03d124e009c0f780031059009e01e92b70075000e0218003010202940138554814b00ec01e82151511010e0408003007600f4013804306d204ec95b81ee8087010c85180a50d06020431a8f9d0bda17ac5a78a7717e1010e0408003007a00ec95b81ef017204ec119802727960da2013c1250079000e040803d0076000c5fd8c3d015a0ebc95b81ef027e08545488233004e4a1c5b54027800600f401d8215152202940408683004e38440ed8043247102b60018bfb007600f495b81ef015a085454840ad814a02043418635004e08cc021917a814b00f401d8003014a01bc62d40a5905a00f401d92b703de02044748ef7050e10643c68c41027e1354066408181022e7401e80030f1e2eda040cbaf207200f401d92b703de0204297853114da20b40139337059a1ea40f18dd4810302e41a6882d175e00f401d92b703de0204536933726a61462040c03d028e00ea021c0030bda020201dc003008630f45db9039004e02e401d8b6b0bda0a241a390531cd60b2454883a723f24a44136403b807a00ec0648083008700f401d86490f1e3bdc47485db008602e4052816f0716026494188e3129202fc1558183203a0b6c6d182c11fc646cc17a8e412632179c23d9340814b00f405284fb185d02960f7803d0086176c4748ef70f1e00ec324912309f6238c4a48559017e0dc47828dc9267e05d40b040438bb61a940218d22807700ec289803d124e00f401d86a52072000c01380ad07164cbc33580a4815b40e401d84fb007a1a9400180271a46044c052c5c717f607145b5403b8076052c056803d0a5a038c77b88e90bb62594052414ba67e00ee056803d0076)) (q (ReplayFast.packedGroup 6 0x2fe0068ae8815b003457c408b801a2aba038c00d163d01b60068aa8808f5044009400f8476002a006c16b001e0e9c006933f011647e4136400f801e00340b58070801f05ac00785d5001a48a43ff86c70ff21d7c3a88e31050e05940238a69169a0da40a08b82808f003c2ea800d24521fe43a887ff0d8e38c414381650ebe36242f58047167e296c1b481411e1d011e006869d0ca20034718926d0bba022ca4c85e304da402c0758314807b0d1c1a68b5a807336d4001400f8006132401c800f0ff618c40b5803d008e294c7ce85ed14ee2902023c03914863cdc12f8a48807b05ac03680471e6e4c6c02a8ac9007a3d7a023c16b002e01b453b81c1050e011c01ec00f0ff21d7c14381df06d205045654039807a235499f8038808f2b645758047158500e601c8ac91e6e00f4298800f0ff618c405681bf017d02b61d381ff23b900e6006803d0ca217740af800304560e9c298806d206e078412c81330292162c27091590c5e0e641b78038807b19444528017267e02b401e9396815b4cfc56881451e6e2c4414380ac817f3a44009406f8a3e004a035c41f0005012e119813b009500b60168e1124e500b61748f010e2e1c6c851877906d2086c1ee401da742004a00dc6351011006627b80030012006420f841d08422c546328a1b0bae01f409f894721d201a41b183610dfe1cfc3b98927022e05fc0bd8c070ed6081c1a683d507720c84162401989ee000c00480190986286a00cc0030012006c3128019165616ac58a4019827e000c004807d10ca00642618233124e301a00dc01b0006002462f401b801250bc7a64019800600242618215153d002662e8019001201bc001851301ea48148ff803500460a54109401980de13dc0168009842a01bc27b8c5d0012425c8b194d1240215bc28980fb0032036c00e806b26e2433400d406b81864dc41f9401d81b6030ca68842b241a014c08a8357003719143c7882101890066004801d18ba15442a980f118ba002484b80fb0aa6071c32280190aa2038403540098012036c99c8ce88013085406b80090a2603ec32280be801301bc62e920109ee053c2b780fb0c8a176c2c3801b005e208400440d780de3174001851304e23bdc361920501e901be355811300dd03360cb934a8197352c2838db28193094c8f840c7914e000a00dc4f70c8a350c00d40c58b16002600180f50cce1d6c1078009018e47c405882ae803303ec2a980188173176c77b809f1979023e5d080b9011e2a0205cc0b9000608542648c16811f031404780d4818b050406a40b9974202e45408c192126035205ccc190c6202e43fd80c5183619cc99f87e716a903160b58c18817330640b5830a815b17bc4c2409d81f6004a047c003011e17ac2f68c0104d22d52047c7890146106420f86751802022684f801281032b7c0ae8b9e80f7398475240438a56004a014c8050005004e02189270026000c0718081015a02240478013183e010c00189fb01aa2bcc5d1807b0be604fc35580290a6201f42e88c15013a10cc07992e908923e24693408180262bcc00180ad13f601f40448c1f1746035460a813f086602047c4934b08923672056c01300864adc0528c1c8113004c00180430bb62bcc2eb8089256e051c1c58099183a01ec94192f720390226021801301aa000c57985d70bb62e8c32489fb00fa04fc0178d2528fe44eca42821280270224001804300264adc05640138112000c1e88029002602e42c78589050e171c571834d00fa0b1c39f87450ea21fb40fc933f168902e605c85c726e20f44044801300062b8c03e834d0086026c0e683568173010c324862f0b1600a499f8c868157172c001409d81261ca43a4408987a2010c04e80ab256e000c05c808913b20d5c567807d0bae130c04d82fb16e502e6055804311fa00a2055c129013b0274055807b0ce618d407480b90086192401483a726ba22741cc85890b1606ec16c892a817301ec02185c70bb6000c05c83af0086176c3248029054e22741c28493118902e62f68349065213242f98c988157010c95b80290a62027403d867305b618d41e88357000602e42e385db018a02ac77e8b2e818b17b41a48029023a28c414485f30272161416f87e3045a04d43a883a71e1902e602180030d564adc01480b91452287c08c935f142502e602192b70bda0d2405c8b230c6e2c6205cc0030512175c03e8f8f2246026a04ec09d00861a9416d86490c6a0f441ab808f165a02e408e8193163102e61a486a5265e0e2c2e380c8813b010c3418349013a0b6c31a83d10bae0d5c04780b9018a0e2c064ccd903890316341809d099228ba05cc5d701570a241a4807d01ad023e34180c50085019614483450c6a2c1a021c029267e023c00788030ef61ffc3a187f90ebe01b4055808901722d5c5a28acf278e0f541d7804301920a1c0328304819300a41168acf168a4c6c1b482c702ee27641d3839905b2052414a81c28087023c00788030ef602ac5ab83d5278e082446387ff0d8e1d0c3fc875f00da00a40e48f3716e6010c14384c70c320da416384bb064a03f205cc08f017202ac0478ba301962bca05cc00f0ffe1b1c3fc875100da02e40fc40ab805223540558003024a023c06f800300f6174c3f940aba67e00a2047c08f00f2319a047c02912fa023c76390c301430e9c66e8399113a) (q (ReplayFast.packedGroup 6 0x82a023c2890295005635b801501160174071401582820052001c0a50022000c13480850007000c2f6817b09d60462001c5ed039a0464023800303d2040a001c5ed039a04640bd8243032605f4090867700b6135402384e50f5e1d9c6df8369025e04dc3bd815f022e193c7b180c502f2065c1ab83dd088a0f5474d822f046e0a2c1d88002808f17b40e68119009217b40bd8243032605f433b805b008e040c3268f6301563a940f885dd1d79011e32186830be61c2423181df1f86150c7b240038006081c0e9402d8c4a083c1b240258a2601e40ad815901c2009433a8625013a4bcc00881510ebe05243b985c5002e0552012c07902b600b400b8155074e03840ac802500c900b603c81590c6a056c070819b013e00940a4801702aa00b4023905300ce0ebc02482c902a20ad49608d1b0741027e19d811f02f1011e2e68170804b144c0bd401b8716011c6d2802500364042012d32f0cf60e2c324907d03ee00948044047a65e19ec1c58649003607d46ce907d24f2366c012d1e9081a433c25a8025008e124402c90810b1618bc098915b211a49b2023d20d11d1006e10181ff1b49004e10c892e80230e9c008839f05920e6c1d790a90026011c31986750036477c33a85ed0fde1d5406f4011835e004c0238675267e084c00d8011002e04cc02d80d30a8603c409380fc8023004499f80c480234cfc00b8179035e004c02386330cea006c04f8129015a17b40088f3d0b8e040204fd33f2636027c00b8179035e004c023801b0142049c0d640a18c6619d479e905f08c60ebc05b81a0813f06ec0d78013008e18cc33a931b00360284099809f0b8e1fbc79e86c708c617842f88cef08c6179c16480130cea011c319801702661fbc3aa801b01bf04a46c880ac81a30d2458340a1806e0b642f185e70962173a02dc105011d006e009933f0036056c1d3817701a241642ba801706ae14c407f805b000a4b04050904d0166430c22888550229034602d80d1267e006c0ad8177074e001429880ff07864b047028885014241342bf80b30c1e05aa068c3a7073606ec02d92c1267e006c0ad81e5018b43349e6405ba67e006c0ad83a702ee005c4068103022e031402485f3115a0ebc1cd81af2256037a00dc5eb267e005c08b80c5069a034402481770a620e9c06b86352582134c72581030ce6004c00d867906f2429c3bd83af07ba0e6c1cc822d035e0b64288805b10d251ca068c47b267e031400b811702ee05ec06b80d11c96040a068c6350b9a03420bbc01704261ac499f935f02ed04ce99f817a824f0e9c00986330cea073c1a491df0f820ebc1cd8399035e0b2493884630bc217c4262407586920e7c1cd82c9075e4b12023c07103de4cfc0908347002619d40088124802706fc91083a703821a0402381d511de071c00981c307360e7c01b83311c6d004e1d381c1038e23bc99f801303c215b42b881df03fa07ec22f8d2f124a00dc093813322fa064403a41d583aa07741084047874e0704340821303ae011c0ee82610421075e1d382d720620e72023c1c1038e0e9c47781d708be249401b839f008e33f462341d78d62092c12b41c7838e075c0f04105820a0572109d33f074e19343179295037606fc0f29151199508460df81c103c5083e88b8dc68163421422590611b4e404c03e80b081f30494090828900e102fe6e78d5d1aa5003602a80d700fe06d48ef805501ae0d240c980f9001a01fc0da82ef05920ebc05f822d073219f433f857c836b19cc33a809d01e102fe02a80bf01ad03e603f852f00aa035c0c981b50d4e027407c8773289a15f20dac05501ae06d40d7807f0a5e064c07886730cf21dec33991df0e560ebc1168ead073506d603f805501ae064c0da809d01e219cc7ce87a9041e3be493c815d21320492107c5f103be17820dac12500fe14bc107822d042203c40c981b501a50846353857c841f01540c980f9041b1dcc39580d68417010c0ef81e2817f064c3eb8773017d000e2178002840f10c40014205889e000a101c45500050806229800283ff115c00141f788ba000a0fac461000501f603e800283e7174400141f18866000a0f7c5d70005079628284e08027148400941e38a46004a0f0c5250025077e239801283bb11d400941db8a2e004a0ebc477002507562a58012837f06fc00941c789ba004a0e1c4df002507062968012837314a4009403f857600fa0dbc009043905ae98d8f2880ab09a40b58055061906d62a1815c8327064c2f5826902b102fe8a380be835b4cfc0c9407f814a051201fc03f00fe0b7413b828e81e703cc6ce41a39ea6199c7b6419d85f2000a016d05f02a9005611c802c801b003400a4105801a041203ac00d00e902f600680bc80930034024419b801a2d920cbc00d09ad064e006889682fb0034811417b801a3bfa0bcc00d1e1105de006829e82eb00349f1416b801a23ea0b0c00d10fd057e00688d282bb00345ed415b801a2dda0acc00d178d05560068c0482a30034635414b801a29420a4c00d1539051e0068aba825f00345334129801a2ea2092c00d17a504860068b80823300345ca4117801a2d72081c00d173503fe00688d881fb003461540fb801a31c207ac00d191103c60068bee81d3003454240e3801a2b02070c00d1625037e0068b8881af00345a540c5801a2b52061c00d14f1) (ReplayFast.packedGroup 6 0xd406e8445021e042c0638031250a00d403b862f00bb0794021805c80ab00b45534017802e01520d1c01727ed030600b80c08007068c00141cb9ac6000a00dc01b00050026004800283930acc00140b98172000a0e3c01727f100f600b803c838b005c57840198032000a0e1c1c50005070610a8002837707ac001409b8136000a04cc099000501160228002836f005c4d240ed81da000a0dac0171bd5044e08980028363005c11a4173802e05ca0d6c0170361069600b8290800f005c003412d825a000a083c1070005068665b8002833b000c00b81b6833733240014197802e20720c9c23f0005064600b90ac82fb005c859417b802e450a0bccc2f000505de83a800282eb005c59c4171a0ce000a0b0c66b0005057e00b860482bb005c547415b802e169a0acc0171199055600b8af482a3005c527414b802e39920a4c017113d051e4748002828723ac0014137a0de000a099d1eb000504c677b8002825f3f040014129802e44fa093d09b00050496691800282473434001412189ee000a08fc669000504663318002822f1a9400141058d56000a081c65d00050406323800281ff005c61240d5802e035207ec01714d503ee00b8a4481f3005c52b40f7802e0d7207ac01704d503ce00b8a0081e3005c5d340eb802e2b62074c0171755039e00b89fc81c7176c00140e1802e0d5a06fc01715ed035e333800281a719bc00140cb8cda000a062c0171675030e00b8ac4817f005c5af40bd802e274205dc661000502de3328002816b0e2c00140ad91fa000a054c02d1495025600b8def1bd5023e00b808e811b005ca7c4085a36e1f8a040c02d14e101de324800280df5214001865b28fd01b6761800280d7000c47e814e8097012c0528b3680b7000c35581130bc23b94664404b809601e458a404b95d6012c08e8b21165601341658ad6809b000c35580ce80974adc00140058006012c0e4814500160134002841927a201ac99f8b971dee01b433a81bf00b501b600b8c27069218d433c91df0ef61cac796806c800b012c026800b028a1e24142813528f228ec4c8853300de19d41d381bf03f6075c02d8005049101be00b8c27267e2e5c1a4847b009a072431a867923be1dec395921700d901362f6933f172d012e0a28abd005a050402685ed0bd62e5c1348c6c804701e45e24013a3d241f42228023082a0234009806e805b025400b8081010a053c025800b04d600b403b813b014313ec73e4077802e035408e85c50ef21f5400b80d5014235f4513404b8102012c08e8079142201dc2f6826913ad01de00b800301aa18d40048a270ce601e40f79473194a02a2025c017000600240a780810c6a0354119813b015e2c8405686730bd648e403b804b159502b60568b0c81030254015808100f22ef204ac003256e0252040cadf03de021400b800301aa2b7c1a685190ef21f543ba874102de01f4050808117aa0a1c92a88e9279a002c5e8844905f607c407940af80fa1c049e340ad802e000c09d86ab05f602ac06783571bd63a5c74e8d150cce07d474f40ab800601f40198d170cce3482042c085162d02a60018cab144e288c50882e7196e0e944eb40a18006002404a408580062f2c052800b0d56002495b8c79143a19cc09d816316f2033c042409f9a2e021c04ed0cf03ee3a8204bc5ed01450256052800a806701f4019408b8006199c091820524f23af2044c1f11d45021e68b81ff1d4501860438144806707bc6924013a0fa11140308033002501c603881f524f2080c6d8407180e236e41028dc080c3018404481f524f2032a044c1f524f236da030c0bf03ee0182038c1f703fe409a033c1bf113901561d283a70521012609f80690531011e00186470bb6238c77b4025804a28b451d40258a860092016c0d5012e0a32012c5391455005600186690c8e0672008c19d0b0e031a006c0eb2171000e00b8015001a00440ba80e901aa000c01280fd0ce60252012c0250176106404789430cea022200ac1cd008e0154024800d0022000c00a80e3020602ec7358349083219d4016808901f5005600880470006003402a80490c6a19cc33c8e6b072a1dec3ac8161025e04fc39580150692477c10482f30762069405484bb03b1011e0018011001a012414381cd0b1e106405d80470179015601280490022003402a80670cea188c312807106ca1d943d68987011101c60128287016a011c097406780220154006802508f61a0c0248635000619e43bd8067025e0d248ef872b008e01b631a808a80cf01540088025074a2034052814680ab0034024800302820136051814112c1012602481cd01f10126024800d002201b431a8003009a03d40e68673024219e41ca837900ce1ce43bd875902760ecc0d283dc809b18d400185130242013433c83950ef61d6481083dc809b19d4312809d06ca002c3af8239288501261a68070801b049400880c3025218cc008800300aa003406b853506920284024815d09aa027c05591b7036a01340a240ab80aa0832024c63300aa035c1a4800d0a6a000c0788673236e1dcc40d8ed90092193c39581cb03a2034c177862f03b63efa050c6330022003429a800302ba02840738144814306d44a1409f847205140e58f830139022e10487ef0eaa0e5482982f302860c7407b80af07721da436c405d83be124202dc1df1dca)))) (q (q (ReplayFast.packedGroup 6 0x17fc0c94013800200ec0cf80b701ea05740ad856f0ae609440098c450006162c02f92a1052900ee0008101023e041405a80f5267e00ea01fc1af082606fa01ed40f01a900ee0008101023e041405a80f5029604042c48147002249b4495403580fa3482018c12d00020dac03b803b024a048c17f862f025e0a0c01a803103ca076c2f3403b8002002405a84fa8073000405a80f5029e006c0d28b411d0239d401c82bd1ce100e67408d611cea060c15b8e72804f000405a811d028a2c940c3800a803f0d241a68ac28037053c16d801b003e00840708349004e00a603e802f1a29009e16d80e1069233040548027012e290a013c5ed046646dca21402180560b6c00d811d003e0d140a780e11982058a00fc01b01aa007c015811d05120604047401f81aa006c0a7801f00420a241b487650f5a4df40474021804203d40a7801b02a20282010c14f0036035400f8009004203ec02586730bda3592010c14f0036035400f828906d21d943d680d5217a023a00fc00105b603ac07e801f020a07bc03e806301ae349404593711d65007e00080eb01ea06c473e80d7011e42f43d7870502fe03840398d60803700e400d80c9068a0b6c01d84f1003e038481785cd0042002407a8061037608f46634021819213c401d82e714f5007e064802b05120d1416d803b01c240bc2e682e714f606ec666801b09e2032401d827f05ce04b453d401b828e000441c82db032e49b40718131293224ac83e8c448007000406380d700e10006001811700ee00040b08027003e05dc01a862f250a006c68f805c80370004001811702c2007c0bb928500ee18bc01a802703ca010c950801b02de000c08b8161024e007c9878001219e161c070803f00060384000811702c2433c6ce8d8d006e07c40db401f9fde000a000c003078e000400d8003024e01dc09181570052063c13a401b8006002401e400380060004090801b2246051c00f401b8006041403b8161087e000c08281610042006c0b88001024200a42c3804f0476011c0c880b0808f011c00d404f800605c40148587003604140b080e1008f0a9c9c34027806201dc81a401b800605c42e3800102420474025801b003e008406480ad01c2011c09f8b1d01aa2b2c0da85f3004d011e57380eb158617cc1a48027a91a1612010c0030002048400d801f02e20084013806f23f61f742c7402781c2345c74b809d006e02240db40218006000409081050476053c04f401b820a0582001c03d0042000c071801a8043000c0a38183008d000e03d8f6700a2396402880dd01de00f4000804f030a009c04380290316059c00d80bb00f601dc0c8802108f64f34001862f10fa122c0f281e30d02079c17e8de080434a1401081a680a300f4000804f030a009c0438029031605a403b856100a248ec02c8079000501460138001007a00a402781690ac20614043818b08f6000c43e8708807f07fc7c88fd1007e3f72001c01b000605bc02881ff1b4603947e48cfe80a3403c71d85671f91013e03b813307060cd4987826c804f01ec000803d00ee01cc0c78d371a3e06641b9813307060e042698335052e4af498791d7075e4d3c018803502220794184804f003a014402180570832162c43480bb01661a0427183930f56009c3a18a41038a0b1202bd0bf2372015c1cf40518612014203dc001007a01dc03d818f010218ba03dc03d003601ec01e801b0b0e00a2040c335260622aa010c2ad270d007e03b80930122036c010801f055a459a036c0690ee64f1c02540678c2a4b82029c89d00ce06bc74a405180f2013c0528b74807b13ec000403982be030418c80d4806f00f4569834901bd0036880931f219a49b40288039006d00060368179026e000480b8cfd001a020407b9466800300040c8844b201a0814029924f200d0006a33813702923f8404c80d3019600040db853b0345000600082db1da20b547ea40cb826e026476e81490195034e09b80991dba052402580cba95244046eb4099826e0632040c00d12cd014e6d081f703fe401c223900c802f02642c7801700a6020204cc0b52245005e08c80991afd00562bf8015021e214c0ca401580da00540818105022610fc00a81050aee06e429780c7212e005a00ac1050029005e081862f22a20792008c03500ee005c3c092e5006a11240084017806a004407184488023005c01c802120d6032c2c594b90021032e00b8021007241ac06385870df1005e00b878101c60a9a00bc039004241ac06392850062045c0048137024a044c2c380cb26be054c05a812d033a005c79140cb839203da059c0d5005a2aac55388ad0151020603b80b3019500e601c811100ee008404080b30196042433e82bf006a0374222806d026e042408880dd01b215847f0813702e606dc8069017040a14ec80381c70b0e52c2040c08100720084059c0b50121020603b80d28073072c01c80dd006a1134063403b8c6618d404040398072161c942810d01ba00d40e5844d021600c4010811501664e34245814302d6046434080b5002f000c0d8801702aa0a241a380a500763a1a0b5c1ab010e029401d410d8072037401a81cb089a0434063858701c20e94904403980724a1401880210396049406e80db0c0e05aa059d33f0166038408a41cb81c6073a001c5c7039607fc00141cf81ba00d42228c448217) (ReplayFast.packedGroup 6 0x3401a82e51add005600381f3002a004c9af40158be61a0c2c9807901aa2dc402b800f068a28440238002802701440074001800e0004007805101c601fc0118057019e070400d8b48800701f4001814903da3732001cffb19d6026a000c0a5028a00242c982a700020d340018057005600bc03840038006003c02380a5028a00242c981491f96178c0bd8191001e011c48d808d02220ac2001c00f008e00041a680a5028a002408285930be2016c2f188f5261e004ca59815901ee04a4001890912ae1602009cfa70b3e3fca000c013001e011c0708057005600040134013806203a4075800f01c603c42f980470026015c015802f00fa01c40a48dcc802703a407580d5001e011c02880e301e217cc0098057075a00ac0a7808f01fa01f428a813d00c60512009c0310b26015c01580130be60d1c1a680c50676003c023807d00820a9c4b78dcd0b0e4ba40014013869a03a2006c00f008e003402b81a8800f004c3418011000e005456140078022003c16d80e1000d005e02b801a800f001c0758d3b008e171c00b804b19c2070a00bc0e315ce17b40758adf0b8e19cc04281388023003c028801700224d7c0544011801e038c0088057006200740258673023a0a1c0278047027e00642f6806901862b4c2c78773103617cc9aa80671db23b1456885350335005e00e8ac900ae047400b80791619007604880108033015c08e8017827e005a008c031009619cc008800f0b8e006406a8acb0bda34ec3eb86790fc61d640fc4019809619cc008863300ae047400e801915921aec5618057009619cc00d83a701a1007607580c3027e17b41ca4019801e00440258057023a00645618555159900663198673008e171c00d85ed23be0d2477c85330fae1a1408387d1216a1aec0a24011802200c400ac04b1a76003c0718ae70c7e17cc00c80470d9614d40528015028900662f5826915b9004e018804a8023003c0718011015a015c0548047023a032402f814f1b5a348410081751d71004699f800f008e015c0648155029e03d473e400f80ae003c00881cd023a06b407081ef22ae3e3c936913b00323a7a008c031001e004400981cd005627842f6811d00360a241d3806500ea19d40df4013839a003c08e80e1007206b400880130bda02944ed401380b219cc0158379075e0e9c9108045189a0e6444e94990b12162c0de85bb26f100460e6800f017a17b401880f30ce632ac01587ef101219e43aa90a70ece0474144817d05ce058c6c892f300360bcc0738135059218a405383a700260e7c00e925d035e0094285400f802205bc00f800f00330704014400f803e04140088019027e04ec06781050aca01e40078a96803f07340088019027e0354030823d003e19cc31a816f01c200a401e80430bda3c3c5658533031201c200fc019002204fc06a80310c6a2c841a6801f00c208f497087730ebe162c1438365039a189476a8042803f004400c813f01aa00c4590834d02de29ec03982fb267e01b200cc019075e00440b7801f250e00a200fc0310032007c0a283af0066014c01f80d480a700c400c801f028a00cc03b805301d214ec28a86410be217cc07885bd085a49dc68c40538062006400f814500660ebc01fc23d00a500ce1d78bdd011e2f2c11e803f1139007e008816f003e07bc0e080c8803f05bc6bf8019075e00440b78033002601e400f805c80db0384038405d820a00a4067811a806700641d78011026a05bc68988c5113a4dd4014401f874e011200cc1cd0062006400f804a8053006c5a0401f8ce6006469d8ce501d50066070816f00fa07bc6bf8027003e365a008c011003200c404140118062004400c802903de00ca014c04b005200ce6f7816f002616249608d7f02560172014cadf074a02e457081a1044e051200cc01102de038400c80c501d6009c1a3806f005100660708011006202240258ac315be00645704027818a03ac1a38070803317b41144011802203542c4858b08320a1c6d64011803201ec0b782690b12162ca4c926d108213ec008401980f600cc03680190ce6009c040808701160534048c2870619022e2f58c60810f1aec3c4828702d902065c38f4f030d009e2f6802705121aea03dc033039a01ec07080891592005a03dc08702de053c0e68033003601ec0408acc811305bc1a6807b269601c2043c10526bd02068ab855480f705bc1a681ef015607b474f404984660122038c07d03de026a019c06d001605bc03883a5038201040a78033015101c60e0801b005901b600c806d003219cc034877300cd01b611e863500da1d7c1b482870ce608f403687d70bda01c429d899525b60d3404a4071861a2de2036c7730fa215a429d93c7162d019e03386b6803301c400c806d00e700c479a406d80622c84036800b047a02ba036c03116420d340b7810500e50066038803100da04140b7803100b2012c08f834d003201ce17d81ef00fa05bc6cb803301c241740a7406d80e6324c11e806c80e701a43b9818700ce0012038c031011e073406a82cb017d005e4b080a28003005c000406f819a0002022c0450001017e076800080bb06cc0004059832e000202bc0b50001014608c8000809f040c000404781ae0002016c02d14b9004e07180128087035401e928e8077031409f80bc8027000401d819f09f6004c126825d2636)) (q (ReplayFast.packedGroup 3 0x3e40a08057006200342f980be8027000c00981c500ae003c02380e1029e00a474e4013800600b4007804701c200040a08057029e0d3474e400780fa0122001c03100ae000c0038001001e03840b9804700262e0c4f0813f002b3a7403780708027000400382890bda004c000876306ca18944544013801e171c3aa86c702c9000e0008011002617cc34186730b26000431a8015001e171c0238057069a000c9af89d528e5005600785c7002a17cc33980010c6a015c006904300750036007804701c2164c0008019050e0a2405e807d001a00d46e6896f23f6522a00cc00f0b8e000400c82df01790066007804700fa) (q (ReplayFast.packedGroup 2 0x3406a8007006e002a006c0010022001400780e300060d3400581c100a9002e00780470002004409f800701c20052003c001027e0014007801100be01ac0554005801e038c00080110006015c01880a501fe002c0028a37027e19cc003816315724cfc5c94003839a00040088003002e000c000802d0026) (ReplayFast.packedGroup 1 0x2b8005001e038c0018007000201e40268a168003000c0048a3d0ce6000400880e7069a003c023863513ba17b40108531020d001e00780e30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35118 : (runProg 6 (evenMask 217) (s35118,get4 s35118 0) p35118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h56 h64 h84 h90 h91 h93 h100 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u104 := (R u40 Z2030 40)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35118 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7735 u28 28),(R u1 Z4 1)⟩,⟨Z704,Z4837,Z704,Z704⟩,⟨Z1657,(R Z5599 u107 107),Z1657,Z1657⟩,⟨(R u117 Z2865 117),Z6935,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z163,Z4114,Z163,Z163⟩,⟨(R u65 Z843 65),(R Z4982 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1937 40),(R Z5769 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7080,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4422 u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1114,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1114,Z1114⟩,⟨(R (R Z2293 u100 100) u107 107),Z6723,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3434,Z7276,Z3434,Z3434⟩⟩,⟨⟨Z573,Z4646,Z573,Z573⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5275 u106 106),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2506 u104 104),(R Z6814 u44 44),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3632,(R Z7497 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3886,Z7780,(R u65 Z22 65)⟩,⟨(R u71 Z742 71),(R Z4861 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1727,Z5630,Z1727,Z1727⟩,⟨(R u57 Z2941 57),Z6970,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z941 u27 27),(R (R Z5012 u106 106) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1990 7),Z5831,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3260 u125 125),(R Z7129 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4467,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R (R Z5156 u84 84) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2344 u125 125),(R Z6744 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3470,(R Z7343 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z592,Z4734,Z592,Z592⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5343 u90 90) u107 107),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2633,(R (R Z6844 u28 28) u44 44),Z2633,Z2633⟩,⟨Z3692,(R Z7568 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3986 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z779,(R Z4904 u84 84),Z779,Z779⟩,⟨Z1790,(R (R Z5671 u100 100) u106 106),Z1790,Z1790⟩,⟨(R u57 Z3030 57),(R Z6998 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z297,(R Z4214 u106 106),Z297,Z297⟩,⟨Z989,Z5056,Z989,Z989⟩,⟨(R u40 Z2041 40),Z6127,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3327,(R Z7167 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z459,Z4526,Z459,Z459⟩,⟨(R u56 Z1189 56),(R (R Z5198 u90 90) u106 106),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2411,Z6762,Z2411,Z2411⟩,⟨Z3510,Z7420,Z3510,Z3510⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4758 u84 84) u106 106),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1588,(R Z5365 u90 90),Z1588,Z1588⟩,⟨(R Z2662 u113 113),Z6867,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3739,Z7612,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,⟨Z801,Z4929,Z801,Z801⟩,⟨(R u40 Z1837 40),(R Z5718 u107 107),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z3114,(R Z7043 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z325 71),(R Z4271 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1082,Z1082⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6519 u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3378,Z7224,Z3378,Z3378⟩⟩,⟨⟨(R Z517 u27 27),(R Z4594 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u57 Z1244 57),(R Z5247 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2452 u107 107),Z6787,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3566,Z7454,Z3566,Z3566⟩⟩,⟨⟨Z682,Z4783,Z682,Z682⟩,⟨Z1637,(R Z5392 u90 90),Z1637,Z1637⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6892,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3826,(R (R Z7693 u28 28) u44 44),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R Z7746 u28 28),(R u1 Z9 1)⟩,⟨(R u7 Z713 7),(R Z4842 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R (R Z5608 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6942 u44 44),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨Z178,(R Z4123 u84 84),Z178,Z178⟩,⟨Z875,(R (R Z4992 u100 100) u106 106),Z875,Z875⟩,⟨Z1959,(R Z5788 u106 106),Z1959,Z1959⟩,⟨(R Z3233 u64 64),Z7088,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4430 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1125 u118 118),(R (R Z5136 u84 84) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2316 u46 46),Z6729,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,(R Z7289 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z578,Z4666,Z578,Z578⟩,⟨(R u91 Z1427 91),(R Z5283 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6819 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3644,Z7515,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3923,Z7802,(R u65 Z27 65)⟩,⟨(R u71 Z749 71),(R Z4868 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1757 114),Z5645,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z263,(R Z4171 u84 84),Z263,Z263⟩,⟨(R u91 Z958 91),(R Z5019 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1996 7),Z5957,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3294 126),(R Z7135 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4481 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2377 126),Z6748,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,(R Z7359 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z596,(R Z4741 u106 106),Z596,Z596⟩,⟨(R u126 Z1541 126),(R Z5350 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2644,Z6848,Z2644,Z2644⟩,⟨Z3710,Z7586,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z785,(R Z4910 u84 84),Z785,Z785⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5678 u100 100) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7012 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4222,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,(R Z5062 u84 84),Z1023,Z1023⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6309 u28 28),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3337,Z7181,Z3337,Z3337⟩⟩,⟨⟨Z477,(R (R Z4554 u106 106) u107 107),Z477,Z477⟩,⟨(R u56 Z1197 56),(R Z5203 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2426,(R Z6769 u28 28),Z2426,Z2426⟩,⟨Z3519,(R Z7434 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z652,(R Z4763 u84 84),Z652,Z652⟩,⟨(R u93 Z1594 93),(R Z5372 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u56 Z2671 56),(R Z6878 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3754,(R Z7627 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z806,Z4936,Z806,Z806⟩,⟨(R Z1895 u53 53),Z5731,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z3118 u122 122),(R Z7058 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4278 u90 90) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1095,(R (R Z5086 u84 84) u90 90),Z1095,Z1095⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6587 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3385,Z7247,Z3385,Z3385⟩⟩,⟨⟨(R u91 Z525 91),(R Z4613 u107 107),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5251 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6793,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3606,Z7465,Z3606,Z3606⟩⟩,⟨⟨Z687,(R (R Z4789 u90 90) u106 106),Z687,Z687⟩,⟨Z1642,(R Z5401 u90 90),Z1642,Z1642⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z6897 u44 44),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨Z3830,Z7698,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R Z7752 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),(R Z4849 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5615 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6949 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4139 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u114 Z897 114),(R Z4997 u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5795 u107 107),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3245,Z7104,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z366 71),(R Z4435 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R Z5141 u84 84),Z1129,Z1129⟩,⟨Z2321,Z6734,Z2321,Z2321⟩,⟨Z3449,Z7301,Z3449,Z3449⟩⟩,⟨⟨Z582,Z4672,Z582,Z582⟩,⟨(R u93 Z1475 93),Z5291,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6832,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3651,(R Z7524 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3967,(R Z7827 u44 44),(R u65 Z31 65)⟩,⟨Z765,Z4878,Z765,Z765⟩,⟨Z1770,(R Z5656 u100 100),Z1770,Z1770⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6984,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z270,(R Z4186 u84 84),Z270,Z270⟩,⟨Z973,Z5029,Z973,Z973⟩,⟨(R u71 Z2019 71),Z5971,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3315 u120 120),(R Z7148 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5170 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2390 126),Z6752,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,Z7377,Z3498,Z3498⟩⟩,⟨⟨(R Z620 u29 29),Z4746,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1562,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1562,Z1562⟩,⟨Z2648,Z6856,Z2648,Z2648⟩,⟨Z3716,(R Z7591 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z791,(R Z4919 u84 84),Z791,Z791⟩,⟨Z1821,(R Z5685 u100 100),Z1821,Z1821⟩,⟨Z3071,Z7020,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4235,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1054 93),(R Z5066 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u40 Z2052 40),(R Z6409 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3353,Z7195,Z3353,Z3353⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4564 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1210,Z5236,Z1210,Z1210⟩,⟨Z2435,(R Z6775 u44 44),Z2435,Z2435⟩,⟨Z3528,Z7442,Z3528,Z3528⟩⟩,⟨⟨Z663,Z4771,Z663,Z663⟩,⟨Z1606,(R (R Z5377 u90 90) u106 106),Z1606,Z1606⟩,⟨Z2676,Z6884,Z2676,Z2676⟩,⟨Z3759,(R Z7645 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4083 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z810,(R (R Z4942 u90 90) u106 106),Z810,Z810⟩,⟨(R u117 Z1903 117),Z5752,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z3123 u122 122),Z7068,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4288 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1101 u30 30),(R (R Z5118 u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2209,Z6714,Z2209,Z2209⟩,⟨Z3413,(R Z7255 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z4619 u107 107),Z547,Z547⟩,⟨(R u91 Z1375 91),(R Z5258 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2490,Z6804,Z2490,Z2490⟩,⟨Z3613,Z7472,Z3613,Z3613⟩⟩,⟨⟨Z692,(R Z4794 u90 90),Z692,Z692⟩,⟨Z1649,(R Z5587 u100 100),Z1649,Z1649⟩,⟨Z2825,Z6905,Z2825,Z2825⟩,⟨Z3835,Z7712,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R (R Z7764 u28 28) u44 44),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z4857,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z5623 u107 107),Z1712,Z1712⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6961 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z921,Z5004,Z921,Z921⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5818,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3256,Z7120,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z389 1),Z4451,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R (R Z5149 u84 84) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2334,Z6739,Z2334,Z2334⟩,⟨Z3455,(R Z7322 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z587,Z4707,Z587,Z587⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z5305,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2623,(R Z6839 u28 28),Z2623,Z2623⟩,⟨Z3670,(R Z7548 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,Z3976,Z35,Z35⟩,⟨Z774,Z4887,Z774,Z774⟩,⟨Z1782,(R (R Z5664 u100 100) u106 106),Z1782,Z1782⟩,⟨(R u57 Z3019 57),(R Z6993 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z293,(R Z4205 u100 100),Z293,Z293⟩,⟨Z980,Z5037,Z980,Z980⟩,⟨(R u40 Z2031 40),(R Z6015 u44 44),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3321,(R Z7154 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z450,(R Z4512 u100 100),Z450,Z450⟩,⟨(R u71 Z1175 71),(R Z5186 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2404,Z6757,Z2404,Z2404⟩,⟨Z3505,Z7412,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4752 u84 84) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R Z5361 u90 90) u100 100),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2658,Z6861,Z2658,Z2658⟩,⟨Z3733,(R Z7596 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z797,(R Z4925 u100 100),Z797,Z797⟩,⟨Z1828,(R Z5692 u100 100),Z1828,Z1828⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7031 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R (R Z5075 u84 84) u90 90),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R u57 Z2095 57),(R Z6495 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z7208,Z3372,Z3372⟩⟩,⟨⟨Z497,(R Z4583 u106 106),Z497,Z497⟩,⟨(R (R Z1231 u84 84) u120 120),Z5240,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2448 u107 107),Z6782,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3534,(R Z7450 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4776,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5383 u90 90) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2686,Z6888,Z2686,Z2686⟩,⟨Z3787,(R Z7650 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,⟨(R u1 Z823 1),(R Z4950 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R (R Z5760 u106 106) u107 107),Z1919,Z1919⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7074,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4307 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5125 u84 84),Z1105,Z1105⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6718,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3427,Z7271,Z3427,Z3427⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4631,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u91 Z1385 91),(R (R Z5268 u106 106) u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2502 u104 104),Z6809,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3618,(R Z7485 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z700,(R Z4828 u106 106),Z700,Z700⟩,⟨Z1653,(R Z5591 u100 100),Z1653,Z1653⟩,⟨(R Z2851 u53 53),(R Z6922 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3859,(R Z7727 u44 44),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R (R Z7737 u28 28) u44 44),(R u1 Z5 1)⟩,⟨Z705,(R (R Z4839 u100 100) u106 106),Z705,Z705⟩,⟨Z1659,Z5600,Z1659,Z1659⟩,⟨(R u117 Z2866 117),(R Z6936 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z164,Z4115,Z164,Z164⟩,⟨(R u65 Z849 65),Z4983,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1940 40),(R Z5772 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z3211,Z7081,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z342 7),(R Z4423 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1116,(R (R Z5130 u84 84) u100 100),Z1116,Z1116⟩,⟨(R (R Z2294 u100 100) u106 106),Z6724,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3437,Z7277,Z3437,Z3437⟩⟩,⟨⟨Z574,Z4647,Z574,Z574⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5276 u106 106),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u57 Z2521 57),Z6815,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3633,Z7499,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3895,(R Z7793 u44 44),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),(R Z4863 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5631,Z1734,Z1734⟩,⟨(R u57 Z2943 57),Z6971,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u27 27),(R Z5013 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1992 7),Z5837,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3263 u125 125),(R Z7130 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4474 u100 100) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2345 u125 125),Z6745,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3471,Z7346,Z3471,Z3471⟩⟩,⟨⟨Z593,(R Z4735 u90 90),Z593,Z593⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5344 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2634,(R Z6845 u28 28),Z2634,Z2634⟩,⟨Z3696,(R Z7578 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3988 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z780,(R (R Z4905 u84 84) u90 90),Z780,Z780⟩,⟨Z1791,(R (R Z5672 u100 100) u107 107),Z1791,Z1791⟩,⟨(R u57 Z3032 57),(R Z6999 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z298,(R Z4215 u106 106),Z298,Z298⟩,⟨(R Z992 u28 28),(R (R Z5057 u84 84) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z6155 u44 44),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3328,(R Z7168 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z460,Z4535,Z460,Z460⟩,⟨(R u56 Z1191 56),(R (R Z5199 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2413,Z6764,Z2413,Z2413⟩,⟨Z3512,Z7421,Z3512,Z3512⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4759 u84 84) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5366 u90 90),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2663 u113 113),(R Z6870 u44 44),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3741,(R Z7614 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z803,Z4930,Z803,Z803⟩,⟨Z1871,(R Z5723 u107 107),Z1871,Z1871⟩,⟨Z3115,Z7046,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4274 u90 90) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R (R Z5080 u84 84) u90 90),Z1088,Z1088⟩,⟨(R (R Z2157 u44 44) u46 46),Z6525,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3380,Z7240,Z3380,Z3380⟩⟩,⟨⟨(R Z518 u27 27),(R Z4595 u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u57 Z1245 57),(R (R Z5248 u100 100) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2453 u107 107),(R Z6789 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3568,Z7459,Z3568,Z3568⟩⟩,⟨⟨Z683,(R Z4786 u90 90),Z683,Z683⟩,⟨Z1638,(R Z5395 u90 90),Z1638,Z1638⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6893,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3827,(R Z7694 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R Z7748 u28 28),(R u1 Z11 1)⟩,⟨(R u7 Z714 7),(R Z4844 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1680,(R Z5609 u106 106),Z1680,Z1680⟩,⟨(R u56 Z2882 56),Z6945,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4126 u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z878,(R (R Z4993 u100 100) u107 107),Z878,Z878⟩,⟨Z1968,(R Z5789 u107 107),Z1968,Z1968⟩,⟨(R Z3234 u64 64),Z7096,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4431 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1126 u118 118),(R (R Z5137 u84 84) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2318 u46 46),Z6731,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3445,(R Z7297 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z579,Z4667,Z579,Z579⟩,⟨(R u91 Z1430 91),Z5285,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6821,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3645,(R Z7518 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3931,Z7806,(R u65 Z28 65)⟩,⟨(R u71 Z751 71),(R Z4869 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5652,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2948 57),(R Z6978 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z267,(R Z4172 u84 84),Z267,Z267⟩,⟨(R u91 Z961 91),(R Z5020 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1997 7),Z5959,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),Z7138,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4483 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5164 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2382 126),Z6749,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R Z7361 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z597,(R Z4742 u107 107),Z597,Z597⟩,⟨(R u126 Z1542 126),(R Z5351 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2645,Z6849,Z2645,Z2645⟩,⟨Z3712,(R Z7588 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z787,(R (R Z4911 u84 84) u106 106),Z787,Z787⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5679 u100 100) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z3055 121),Z7015,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4223,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1044 u29 29),(R (R Z5063 u84 84) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u40 Z2048 40),(R Z6311 u28 28),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3341,Z7182,Z3341,Z3341⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4555 u106 106) u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u56 Z1198 56),(R Z5206 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2429,Z6771,Z2429,Z2429⟩,⟨Z3521,Z7436,Z3521,Z3521⟩⟩,⟨⟨Z653,(R Z4766 u84 84),Z653,Z653⟩,⟨(R u93 Z1595 93),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u56 Z2672 56),(R Z6879 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3756,(R Z7629 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z807,(R Z4939 u90 90),Z807,Z807⟩,⟨(R Z1897 u53 53),Z5736,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z3119 u122 122),Z7061,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4282 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R (R Z5087 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2204,(R Z6659 u44 44),Z2204,Z2204⟩,⟨Z3386,(R Z7250 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z531 91),(R Z4614 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1372 91),(R Z5253 u100 100),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2481,Z6795,Z2481,Z2481⟩,⟨Z3609,Z7467,Z3609,Z3609⟩⟩,⟨⟨Z689,(R (R Z4790 u90 90) u107 107),Z689,Z689⟩,⟨Z1643,(R Z5402 u90 90),Z1643,Z1643⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6898,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3831,(R Z7701 u44 44),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R Z7753 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z4851,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5616 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6952,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4142 u84 84) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u114 Z909 114),(R Z5000 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1975 u118 118),(R Z5801 u107 107),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3247,Z7105,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z368 71),Z4439,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R Z5146 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2323,Z6735,Z2323,Z2323⟩,⟨Z3451,(R Z7303 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z584,Z4702,Z584,Z584⟩,⟨(R u93 Z1476 93),Z5293,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2613,Z6833,Z2613,Z2613⟩,⟨Z3661,(R (R Z7527 u28 28) u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3971,(R Z7828 u44 44),(R u65 Z32 65)⟩,⟨Z770,Z4881,Z770,Z770⟩,⟨Z1773,(R Z5658 u100 100),Z1773,Z1773⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6985,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z288,(R Z4187 u84 84),Z288,Z288⟩,⟨Z974,Z5031,Z974,Z974⟩,⟨(R u71 Z2021 71),(R Z5991 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,Z7150,Z3317,Z3317⟩⟩,⟨⟨(R Z436 u89 89),(R Z4495 u100 100),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1171 71),(R Z5171 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2394 126),Z6753,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7385,Z3500,Z3500⟩⟩,⟨⟨Z621,Z4749,Z621,Z621⟩,⟨Z1563,(R (R Z5355 u90 90) u100 100),Z1563,Z1563⟩,⟨Z2649,Z6857,Z2649,Z2649⟩,⟨Z3718,(R (R Z7593 u28 28) u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z794,(R Z4920 u84 84),Z794,Z794⟩,⟨Z1822,(R Z5686 u100 100),Z1822,Z1822⟩,⟨(R (R Z3092 u44 44) u64 64),Z7021,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4245,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),(R Z5068 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,(R Z6411 u28 28),Z2083,Z2083⟩,⟨Z3355,(R Z7198 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4570 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1222,(R Z5237 u106 106),Z1222,Z1222⟩,⟨Z2437,Z6777,Z2437,Z2437⟩,⟨Z3530,(R Z7446 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z673 u30 30),(R Z4772 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1614,(R (R Z5380 u90 90) u106 106),Z1614,Z1614⟩,⟨(R u56 Z2683 56),Z6885,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3760,(R Z7646 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,(R Z4084 u106 106),Z141,Z141⟩,⟨Z811,(R Z4944 u90 90),Z811,Z811⟩,⟨(R u117 Z1905 117),(R (R Z5753 u106 106) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7069,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z334,(R Z4294 u90 90),Z334,Z334⟩,⟨(R Z1102 u30 30),(R Z5119 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2210 u44 44),Z6715,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3422,(R Z7256 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z548,Z4621,Z548,Z548⟩,⟨(R u91 Z1376 91),Z5260,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2493,Z6806,Z2493,Z2493⟩,⟨Z3615,Z7473,Z3615,Z3615⟩⟩,⟨⟨Z693,(R Z4797 u90 90),Z693,Z693⟩,⟨Z1650,(R (R Z5588 u100 100) u106 106),Z1650,Z1650⟩,⟨(R u56 Z2830 56),Z6906,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3840,(R Z7714 u44 44),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R (R Z7765 u28 28) u44 44),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z4858,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1713,(R Z5624 u107 107),Z1713,Z1713⟩,⟨(R u57 Z2936 57),Z6964,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4151 u84 84) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z924,Z5007,Z924,Z924⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5821,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3257,Z7121,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z392 1),Z4462,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5150 u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,Z6740,Z2336,Z2336⟩,⟨Z3456,Z7325,Z3456,Z3456⟩⟩,⟨⟨Z588,Z4730,Z588,Z588⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z5312,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2625,(R Z6840 u28 28),Z2625,Z2625⟩,⟨Z3689,Z7550,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3978 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,Z4888,Z775,Z775⟩,⟨Z1787,(R (R Z5665 u100 100) u106 106),Z1787,Z1787⟩,⟨(R u57 Z3020 57),(R Z6994 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R Z4206 u100 100),Z294,Z294⟩,⟨Z982,Z5040,Z982,Z982⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6029,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3322,Z7155,Z3322,Z3322⟩⟩,⟨⟨Z452,(R Z4515 u106 106),Z452,Z452⟩,⟨Z1182,(R Z5195 u90 90),Z1182,Z1182⟩,⟨Z2407,Z6758,Z2407,Z2407⟩,⟨Z3506,(R Z7413 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z631 93),(R Z4755 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5362 u90 90) u100 100),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2659,Z6863,Z2659,Z2659⟩,⟨Z3735,Z7598,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z798,Z4926,Z798,Z798⟩,⟨(R u40 Z1830 40),(R Z5701 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z3105,(R Z7032 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z321 71),(R Z4263 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1076,Z1076⟩,⟨(R u57 Z2099 57),Z6507,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3373,(R Z7217 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z500,(R Z4586 u106 106),Z500,Z500⟩,⟨(R Z1232 u120 120),Z5242,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2449 u107 107),(R Z6783 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3546,(R Z7451 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4777,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5388 u90 90) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u114 Z2694 114),Z6889,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3789,(R Z7689 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z160,Z4095,Z160,Z160⟩,⟨(R u1 Z825 1),(R Z4951 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,(R Z5761 u106 106),Z1924,Z1924⟩,⟨(R u126 Z3202 126),Z7075,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4308 u90 90),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1108,(R Z5126 u84 84),Z1108,Z1108⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z6719,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3428,Z7272,Z3428,Z3428⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4643,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u91 Z1386 91),(R Z5269 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2503,Z6810,Z2503,Z2503⟩,⟨Z3619,Z7490,Z3619,Z3619⟩⟩,⟨⟨Z701,Z4830,Z701,Z701⟩,⟨Z1654,(R Z5593 u100 100),Z1654,Z1654⟩,⟨(R u117 Z2862 117),Z6925,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3860,(R Z7729 u44 44),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7741 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z707 7),(R (R Z4840 u100 100) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5606,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2868,Z6939,Z2868,Z2868⟩⟩,⟨⟨Z165,Z4118,Z165,Z165⟩,⟨(R (R Z859 u89 89) u113 113),Z4989,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1955,(R Z5773 u106 106),Z1955,Z1955⟩,⟨Z3231,Z7082,Z3231,Z3231⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4427,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1119,(R (R Z5131 u84 84) u100 100),Z1119,Z1119⟩,⟨Z2295,(R Z6727 u44 44),Z2295,Z2295⟩,⟨Z3439,(R Z7287 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z576,Z4654,Z576,Z576⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5277 u107 107),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u57 Z2522 57),Z6816,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3635,(R Z7502 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3899,(R Z7799 u44 44),(R u65 Z25 65)⟩,⟨(R u71 Z746 71),(R Z4866 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u50 50),Z5633,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z2944 57),(R Z6972 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4164 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z943 u27 27),(R Z5014 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),Z5845,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3291 126),(R (R Z7133 u28 28) u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4478 u100 100) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2346 u125 125),Z6746,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,(R Z7355 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z594,Z4738,Z594,Z594⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5345 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2635,(R Z6846 u28 28),Z2635,Z2635⟩,⟨Z3707,Z7581,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4002 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z783,(R Z4908 u84 84),Z783,Z783⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5673 u100 100) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z3045 121),Z7003,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4218 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z995 u28 28),(R Z5060 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u40 Z2043 40),(R Z6279 u44 44),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3333,(R Z7169 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z462,Z4547,Z462,Z462⟩,⟨Z1193,(R Z5200 u90 90),Z1193,Z1193⟩,⟨Z2423,Z6766,Z2423,Z2423⟩,⟨Z3515,(R Z7424 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u93 Z644 93),(R Z4760 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5368 u90 90),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2665 u113 113),Z6871,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3750,Z7615,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z804,Z4932,Z804,Z804⟩,⟨Z1893,(R Z5724 u107 107),Z1893,Z1893⟩,⟨Z3116,(R Z7049 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4275 u90 90) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1089,(R (R Z5081 u84 84) u90 90),Z1089,Z1089⟩,⟨(R (R Z2159 u44 44) u46 46),Z6531,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3382,Z7241,Z3382,Z3382⟩⟩,⟨⟨(R Z519 u27 27),(R Z4602 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5249 u100 100) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2454,Z6790,Z2454,Z2454⟩,⟨Z3569,Z7461,Z3569,Z3569⟩⟩,⟨⟨Z684,(R (R Z4787 u90 90) u100 100),Z684,Z684⟩,⟨Z1640,(R Z5396 u90 90),Z1640,Z1640⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6894,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3828,(R Z7695 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R (R Z7750 u28 28) u44 44),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R Z4847 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5610 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6946,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4127 u84 84) u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z885,(R Z4994 u100 100),Z885,Z885⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5791 u107 107),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3235 u64 64),(R Z7097 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4432 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u118 118),(R (R Z5138 u84 84) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2319 u46 46),Z6732,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,Z7299,Z3446,Z3446⟩⟩,⟨⟨Z580,Z4670,Z580,Z580⟩,⟨Z1439,Z5287,Z1439,Z1439⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6829 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3647,Z7519,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3939 u107 107),(R Z7813 u44 44),(R u65 Z29 65)⟩,⟨Z758,(R Z4875 u107 107),Z758,Z758⟩,⟨Z1765,(R (R Z5653 u100 100) u106 106),Z1765,Z1765⟩,⟨(R u121 Z2956 121),Z6980,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,(R Z4182 u84 84),Z268,Z268⟩,⟨(R Z966 u84 84),(R Z5021 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),Z5961,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3303 126),Z7143,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4484 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5165 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2384 126),Z6750,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,Z7370,Z3491,Z3491⟩⟩,⟨⟨Z598,Z4743,Z598,Z598⟩,⟨(R u126 Z1546 126),(R (R Z5352 u90 90) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2646,(R Z6852 u44 44),Z2646,Z2646⟩,⟨Z3713,(R Z7589 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4012 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z788,(R Z4913 u84 84),Z788,Z788⟩,⟨(R Z1817 u107 107),(R Z5680 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7016,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4226,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5064 u84 84) u107 107),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6359,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩,⟨⟨(R Z488 u106 106),(R Z4559 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u56 Z1200 56),(R Z5207 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2430,Z6772,Z2430,Z2430⟩,⟨Z3524,Z7437,Z3524,Z3524⟩⟩,⟨⟨Z654,(R Z4767 u84 84),Z654,Z654⟩,⟨(R u91 Z1597 91),(R (R Z5374 u90 90) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2673 56),(R Z6880 u44 44),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3757,(R Z7633 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4074 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z808,(R (R Z4940 u90 90) u100 100),Z808,Z808⟩,⟨Z1899,Z5737,Z1899,Z1899⟩,⟨(R Z3120 u122 122),Z7062,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1098 u30 30),(R (R Z5115 u84 84) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2207,(R Z6689 u44 44),Z2207,Z2207⟩,⟨Z3388,(R (R Z7253 u28 28) u44 44),Z3388,Z3388⟩⟩,⟨⟨(R Z541 u107 107),(R Z4615 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1373 91),(R Z5256 u100 100),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2486,(R Z6796 u28 28),Z2486,Z2486⟩,⟨Z3610,(R Z7470 u44 44),Z3610,Z3610⟩⟩,⟨⟨Z690,(R Z4791 u90 90),Z690,Z690⟩,⟨Z1644,(R Z5410 u90 90),Z1644,Z1644⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6899,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3832,Z7705,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R Z7757 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z4852,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5617 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6957,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨Z194,(R (R Z4143 u84 84) u100 100),Z194,Z194⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5001 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5809 u107 107),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3254,Z7111,Z3254,Z3254⟩⟩,⟨⟨(R Z386 u104 104),Z4442,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1135 7),(R Z5147 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2325,Z6737,Z2325,Z2325⟩,⟨Z3452,Z7313,Z3452,Z3452⟩⟩,⟨⟨Z585,Z4703,Z585,Z585⟩,⟨(R u93 Z1481 93),Z5296,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2619,(R Z6835 u44 44),Z2619,Z2619⟩,⟨Z3663,(R Z7529 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3974,(R Z7829 u44 44),(R u65 Z33 65)⟩,⟨Z771,Z4882,Z771,Z771⟩,⟨Z1776,(R Z5661 u100 100),Z1776,Z1776⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6986,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z289,(R Z4191 u90 90),Z289,Z289⟩,⟨Z976,Z5034,Z976,Z976⟩,⟨(R u71 Z2022 71),Z6001,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z7151,Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z4506 u100 100),Z440,Z440⟩,⟨(R u71 Z1172 71),(R Z5173 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R Z6754 u28 28),Z2401,Z2401⟩,⟨Z3501,(R Z7392 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R Z623 u29 29),Z4750,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R Z5356 u90 90) u100 100),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2656,(R Z6859 u44 44),Z2656,Z2656⟩,⟨Z3719,(R Z7594 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z795,(R Z4921 u90 90),Z795,Z795⟩,⟨(R u40 Z1824 40),(R Z5688 u100 100),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7023 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4246,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5071 u84 84),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u57 Z2086 57),(R Z6479 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z7199,Z3357,Z3357⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4571 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1229 u84 84),(R Z5238 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2441,Z6779,Z2441,Z2441⟩,⟨Z3531,(R Z7447 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4773,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5381 u90 90) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2684 56),Z6886,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3762,(R (R Z7648 u28 28) u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z155,(R Z4086 u107 107),Z155,Z155⟩,⟨(R u1 Z814 1),(R Z4945 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),(R (R Z5754 u106 106) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7071,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4295 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R Z5120 u84 84),Z1103,Z1103⟩,⟨(R Z2212 u44 44),Z6716,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3424,Z7258,Z3424,Z3424⟩⟩,⟨⟨Z551,Z4622,Z551,Z551⟩,⟨(R u91 Z1377 91),Z5261,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2499,Z6807,Z2499,Z2499⟩,⟨Z3616,(R Z7483 u44 44),Z3616,Z3616⟩⟩,⟨⟨Z695,(R Z4798 u90 90),Z695,Z695⟩,⟨Z1651,(R (R Z5589 u100 100) u107 107),Z1651,Z1651⟩,⟨(R u56 Z2832 56),Z6910,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3854,Z7715,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7766 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),(R (R Z4859 u106 106) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,Z5625,Z1714,Z1714⟩,⟨(R u57 Z2938 57),Z6965,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u27 27),Z5010,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5822,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z3258 u125 125),(R Z7124 u44 44),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z395 1),Z4463,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1143 7),(R (R Z5152 u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2339,Z6741,Z2339,Z2339⟩,⟨Z3458,Z7326,Z3458,Z3458⟩⟩,⟨⟨Z590,Z4731,Z590,Z590⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5340 u90 90) u100 100),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2629,(R Z6841 u28 28),Z2629,Z2629⟩,⟨Z3690,(R Z7561 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3979 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z4897,Z777,Z777⟩,⟨Z1788,(R (R Z5667 u100 100) u106 106),Z1788,Z1788⟩,⟨(R u57 Z3021 57),(R Z6995 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R Z4208 u100 100),Z295,Z295⟩,⟨Z983,Z5041,Z983,Z983⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6031,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3323,Z7156,Z3323,Z3323⟩⟩,⟨⟨Z453,(R Z4518 u107 107),Z453,Z453⟩,⟨Z1183,(R (R Z5196 u90 90) u100 100),Z1183,Z1183⟩,⟨Z2408,(R Z6760 u44 44),Z2408,Z2408⟩,⟨Z3508,Z7416,Z3508,Z3508⟩⟩,⟨⟨Z632,(R (R Z4756 u84 84) u100 100),Z632,Z632⟩,⟨(R u93 Z1583 93),(R (R Z5363 u90 90) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2660 u113 113),(R Z6865 u44 44),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3737,Z7602,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z799,(R Z4927 u106 106),Z799,Z799⟩,⟨(R u40 Z1831 40),(R Z5707 u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z3106,Z7036,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4266 u90 90) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R (R Z5077 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6511,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩,⟨⟨(R Z514 u27 27),(R Z4587 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5245,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2450 u107 107),Z6785,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3550,(R Z7452 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z679,Z4779,Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5389 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6890,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3823,(R Z7690 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z161,Z4103,Z161,Z161⟩,⟨(R u1 Z827 1),(R Z4979 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1925 40),(R Z5766 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3203 126),(R Z7078 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4310 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1110,(R (R Z5127 u84 84) u100 100),Z1110,Z1110⟩,⟨(R (R Z2291 u106 106) u107 107),Z6720,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3430,(R Z7274 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4644,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5270 u106 106),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2504 u104 104),Z6811,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3620,(R Z7491 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z702,Z4833,Z702,Z702⟩,⟨Z1655,(R Z5596 u100 100),Z1655,Z1655⟩,⟨(R u117 Z2863 117),Z6926,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3861,Z7730,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R (R Z7744 u28 28) u44 44),(R u1 Z7 1)⟩,⟨(R u7 Z710 7),(R Z4841 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5607,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2876 u120 120),Z6940,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z166,Z4119,Z166,Z166⟩,⟨Z864,(R Z4991 u100 100),Z864,Z864⟩,⟨Z1957,(R Z5781 u106 106),Z1957,Z1957⟩,⟨(R Z3232 u64 64),Z7084,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4429 u106 106),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1124 u118 118),(R (R Z5133 u84 84) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2310,Z6728,Z2310,Z2310⟩,⟨Z3441,(R Z7288 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z577,Z4655,Z577,Z577⟩,⟨(R u91 Z1426 91),(R Z5278 u107 107),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u114 Z2602 114),Z6817,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3642,(R Z7512 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3903 u84 84),Z7801,(R u65 Z26 65)⟩,⟨(R u71 Z748 71),(R Z4867 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1744 114),Z5637,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u57 Z2946 57),Z6975,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z4170 u84 84),Z247,Z247⟩,⟨(R u91 Z954 91),(R Z5016 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1995 7),Z5868,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3293 126),(R Z7134 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4480 u100 100) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),Z6747,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3475,(R Z7356 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z595,(R Z4739 u100 100),Z595,Z595⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5347 u90 90),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2638,(R Z6847 u28 28),Z2638,Z2638⟩,⟨Z3708,(R Z7584 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4004 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z784,(R (R Z4909 u84 84) u100 100),Z784,Z784⟩,⟨(R Z1814 u100 100),(R (R Z5675 u100 100) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z3046 121),Z7009,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4221,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z996 u28 28),(R (R Z5061 u84 84) u100 100),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6307,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3335,(R Z7178 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z467,Z4549,Z467,Z467⟩,⟨(R u56 Z1195 56),(R Z5201 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2425,Z6768,Z2425,Z2425⟩,⟨Z3517,Z7427,Z3517,Z3517⟩⟩,⟨⟨Z647,(R Z4761 u84 84),Z647,Z647⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5371 u90 90),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2666,Z6872,Z2666,Z2666⟩,⟨Z3753,Z7616,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z805,Z4935,Z805,Z805⟩,⟨(R Z1894 u53 53),Z5730,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3117,Z7051,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4276 u90 90) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1092,(R (R Z5083 u84 84) u90 90),Z1092,Z1092⟩,⟨(R Z2161 u46 46),(R (R Z6555 u28 28) u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3384,(R Z7244 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z522 91),(R Z4603 u107 107),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5250 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u40 Z2463 40),Z6791,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3570,(R Z7464 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z686,(R Z4788 u90 90),Z686,Z686⟩,⟨Z1641,(R Z5398 u90 90),Z1641,Z1641⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6895,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3829,(R Z7696 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R Z7751 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),(R Z4848 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5612 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2885 56),Z6947,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4138 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z887 u50 50),(R Z4995 u100 100),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5794 u107 107),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3242,Z7100,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z365 71),(R Z4434 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1128 u118 118),(R Z5140 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2320 u46 46),Z6733,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3447,Z7300,Z3447,Z3447⟩⟩,⟨⟨Z581,Z4671,Z581,Z581⟩,⟨(R (R Z1446 u84 84) u90 90),Z5290,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6831,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3649,Z7520,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3947,Z7815,(R u65 Z30 65)⟩,⟨Z761,Z4876,Z761,Z761⟩,⟨Z1767,(R (R Z5654 u100 100) u107 107),Z1767,Z1767⟩,⟨(R (R (R u121 (R (R Z2964 u89 89) u113 113) 121) u122 122) u125 125),(R Z6982 u28 28),(R (R (R u121 (R (R Z2964 u89 89) u113 113) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2964 u89 89) u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z269,(R Z4183 u84 84),Z269,Z269⟩,⟨Z971,(R Z5027 u107 107),Z971,Z971⟩,⟨(R u71 Z2018 71),Z5963,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3306 126),Z7145,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4486 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5167 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2388 126),Z6751,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3495,Z7375,Z3495,Z3495⟩⟩,⟨⟨Z599,Z4744,Z599,Z599⟩,⟨Z1553,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1553,Z1553⟩,⟨Z2647,Z6854,Z2647,Z2647⟩,⟨Z3715,(R Z7590 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4014 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z790,(R Z4914 u84 84),Z790,Z790⟩,⟨(R u40 Z1819 40),(R Z5682 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7018 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1051 93),(R Z5065 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z6387 u44 44),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z3352,(R Z7192 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4562 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1203,(R Z5235 u100 100),Z1203,Z1203⟩,⟨Z2431,Z6773,Z2431,Z2431⟩,⟨Z3527,(R Z7440 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z657,(R Z4768 u90 90),Z657,Z657⟩,⟨(R u91 Z1598 91),(R (R Z5375 u90 90) u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,Z6881,Z2675,Z2675⟩,⟨Z3758,Z7636,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4082 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z809,(R Z4941 u90 90),Z809,Z809⟩,⟨(R u117 Z1900 117),Z5745,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z3121 u122 122),(R Z7064 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4286 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1100 u30 30),(R (R Z5117 u84 84) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2208,Z6713,Z2208,Z2208⟩,⟨Z3390,(R Z7254 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z546,(R Z4618 u107 107),Z546,Z546⟩,⟨(R u91 Z1374 91),(R Z5257 u100 100),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2487,(R Z6802 u44 44),Z2487,Z2487⟩,⟨Z3611,Z7471,Z3611,Z3611⟩⟩,⟨⟨Z691,(R Z4792 u90 90),Z691,Z691⟩,⟨Z1646,(R Z5417 u90 90),Z1646,Z1646⟩,⟨(R u62 Z2792 62),Z6900,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3833,(R Z7708 u44 44),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R (R Z7763 u28 28) u44 44),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z4854,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5618 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6959,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z5002 u106 106),Z917,Z917⟩,⟨Z1977,(R Z5810 u107 107),Z1977,Z1977⟩,⟨Z3255,(R Z7118 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z387,Z4450,Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2332,(R Z6738 u28 28),Z2332,Z2332⟩,⟨Z3454,Z7314,Z3454,Z3454⟩⟩,⟨⟨Z586,Z4706,Z586,Z586⟩,⟨(R u93 Z1487 93),Z5297,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2620,Z6837,Z2620,Z2620⟩,⟨Z3665,Z7544,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3975,Z7830,(R u65 Z34 65)⟩,⟨Z772,Z4884,Z772,Z772⟩,⟨Z1779,(R Z5662 u100 100),Z1779,Z1779⟩,⟨Z3018,(R Z6988 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z291,Z4203,Z291,Z291⟩,⟨Z977,Z5035,Z977,Z977⟩,⟨(R u71 Z2023 71),Z6003,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩,⟨⟨Z446,(R Z4510 u100 100),Z446,Z446⟩,⟨(R u71 Z1174 71),(R Z5177 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2402,Z6756,Z2402,Z2402⟩,⟨Z3503,Z7404,Z3503,Z3503⟩⟩,⟨⟨(R Z625 u29 29),(R Z4751 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1578 u27 27),(R (R Z5358 u90 90) u100 100),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2657,Z6860,Z2657,Z2657⟩,⟨Z3722,(R Z7595 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z796,Z4924,Z796,Z796⟩,⟨(R u40 Z1825 40),(R Z5691 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7025,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4247,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z5072 u84 84),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R u57 Z2089 57),(R Z6493 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩,⟨⟨Z493,(R Z4582 u106 106),Z493,Z493⟩,⟨(R (R Z1230 u84 84) u120 120),Z5239,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2443,Z6780,Z2443,Z2443⟩,⟨Z3533,(R (R Z7449 u28 28) u44 44),Z3533,Z3533⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4774 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5382 u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2685 56),Z6887,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3763,(R Z7649 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z156,Z4091,Z156,Z156⟩,⟨(R u1 Z817 1),(R Z4947 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1914 117),(R (R Z5759 u106 106) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z3181 62),(R Z7072 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4306 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,(R Z5122 u84 84),Z1104,Z1104⟩,⟨Z2287,Z6717,Z2287,Z2287⟩,⟨Z3425,Z7265,Z3425,Z3425⟩⟩,⟨⟨Z557,Z4623,Z557,Z557⟩,⟨(R u91 Z1384 91),Z5266,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2501 u104 104),(R Z6808 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3617,(R Z7484 u44 44),Z3617,Z3617⟩⟩,⟨⟨Z699,(R Z4826 u100 100),Z699,Z699⟩,⟨Z1652,(R Z5590 u100 100),Z1652,Z1652⟩,⟨(R u56 Z2834 56),Z6916,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3858,Z7716,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R Z7778 u44 44),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),(R Z4860 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z5627,Z1723,Z1723⟩,⟨(R u57 Z2940 57),Z6969,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4158 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,Z5011,Z940,Z940⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5830,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z3259 u125 125),Z7126,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z4466,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R (R Z5155 u84 84) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2342 u125 125),Z6742,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3469,Z7336,Z3469,Z3469⟩⟩,⟨⟨Z591,(R Z4733 u84 84),Z591,Z591⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z5342 u90 90) u106 106),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨Z2632,(R Z6842 u28 28),Z2632,Z2632⟩,⟨Z3691,(R Z7563 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z778,Z4903,Z778,Z778⟩,⟨Z1789,(R (R Z5670 u100 100) u106 106),Z1789,Z1789⟩,⟨(R u57 Z3029 57),(R (R Z6997 u28 28) u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z296,Z4211,Z296,Z296⟩,⟨Z986,Z5049,Z986,Z986⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z6087 u44 44),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3326,Z7157,Z3326,Z3326⟩⟩,⟨⟨Z456,Z4523,Z456,Z456⟩,⟨Z1187,(R Z5197 u90 90),Z1187,Z1187⟩,⟨Z2409,Z6761,Z2409,Z2409⟩,⟨Z3509,(R Z7419 u44 44),Z3509,Z3509⟩⟩,⟨⟨(R u93 Z635 93),(R Z4757 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u91 Z1586 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2661 u113 113),Z6866,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3738,Z7605,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z800,(R Z4928 u107 107),Z800,Z800⟩,⟨Z1834,(R Z5716 u106 106),Z1834,Z1834⟩,⟨Z3107,Z7042,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4268 u90 90) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R (R (R Z5078 u84 84) u90 90) u106 106),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z6517 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,(R Z7223 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z515,(R Z4590 u107 107),Z515,Z515⟩,⟨(R (R Z1234 u84 84) u120 120),Z5246,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2451,Z6786,Z2451,Z2451⟩,⟨Z3564,Z7453,Z3564,Z3564⟩⟩,⟨⟨Z680,Z4782,Z680,Z680⟩,⟨Z1634,(R Z5390 u90 90),Z1634,Z1634⟩,⟨(R u117 Z2761 117),(R Z6891 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3824,(R Z7691 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z162,Z4113,Z162,Z162⟩,⟨(R u65 Z840 65),(R Z4981 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1928 40),(R Z5767 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3209 126),Z7079,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4311 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1113,(R (R (R Z5128 u84 84) u100 100) u106 106),Z1113,Z1113⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z6721 u28 28),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3433,Z7275,Z3433,Z3433⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4645,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5272 u106 106),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2505 u104 104),Z6812,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3621,Z7494,Z3621,Z3621⟩⟩,⟨⟨Z703,Z4836,Z703,Z703⟩,⟨Z1656,(R Z5597 u100 100),Z1656,Z1656⟩,⟨(R u117 Z2864 117),(R Z6928 u44 44),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3862,(R Z7734 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35118 ok35118)
