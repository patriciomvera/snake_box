import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s35698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 8191327260602071187536) (lf 57349)) (node (lf 15100813457) (lf 1035913683047874588) (lf 15100813457) (lf 15100813457)) (node (lf 106115557105825) (lf 9150639008433912496192) (lf 106115557105825) (lf 106115557105825)) (node (lf 202317522141232) (lf 7453277316283856453644) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 253969) (lf 837764092583575563) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 136347495497768) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 101164466003980) (lf 7449862223) (lf 7449862223)) (node (lf 135255903944894) (lf 6272586621870053474326) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1243008891726479364) (lf 102260353220619) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362477615) (lf 981884780365135924) (lf 4362477615) (lf 4362477615)) (node (lf 52232909840411) (lf 8191029983444245594120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 972878684917268506) (lf 3309863) (lf 3309863))) (node (node (lf 51129505521691) (lf 1053962168901124186) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576050203) (lf 981884780365398070) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219110) (lf 7674755336560062316552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 7305703377987562766374) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 8634058096983858167836) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 136354475212872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 111830139851395718072385586) (lf 7969903243938975268876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 1302663) (lf 1302663)) (node (lf 1351106279510458380) (lf 864785690750517292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448785) (lf 101166479269930) (lf 5436448785) (lf 5436448785)) (node (lf 3260681) (lf 6494001593950499291158) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 105558888153099) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 1116998268757737524) (lf 3691421747) (lf 3691421747)) (node (lf 6241869853) (lf 7969714090555602108424) (lf 6241869853) (lf 6241869853)) (node (lf 3178801) (lf 8191102054232423186464) (lf 3178801) (lf 3178801))) (node (node (lf 103914654638221) (lf 1117021358502264843) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844155546) (lf 864793388808405050) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407143297191) (lf 7010429357724455305228) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178845) (lf 7969885243834116915238) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1368199) (lf 1053928084040663068) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 105557411659816) (lf 30239724199971) (lf 30239724199971)) (node (lf 50033081294923) (lf 1035947767908483158) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986667575) (lf 7674539170375017906196) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 15033524276) (lf 5436088337) (lf 5436088337)) (node (lf 103915460010125) (lf 8633913990591875072044) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 127557845344344) (lf 1728659) (lf 1728659)) (node (lf 3227925) (lf 7969930271034297679894) (lf 3227925) (lf 3227925))) (node (node (lf 14564139157) (lf 119856096297032) (lf 14564139157) (lf 14564139157)) (node (lf 30239992635415) (lf 128649974693940) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025179297) (lf 7674593206973476683784) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473723) (lf 6272640672762163413028) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 8633850931400998748188) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 1008926175781404730) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407546245291) (lf 828747003226963980) (lf 131407546245291) (lf 131407546245291)) (node (lf 3359083) (lf 127555698294832) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1400971) (lf 9060401192) (lf 1400971) (lf 1400971)) (node (lf 1333091880732508196) (lf 981886979388424232) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921869) (lf 1117019166458445926) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708208312) (lf 891813891221798932) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3422724115) (lf 981884780365135883) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 1116987273641558060) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 828743704423596040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391773) (lf 828753601236353050) (lf 3391773) (lf 3391773))) (node (node (lf 85232590831888008332066826) (lf 136347495530503) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 9150422830154240180278) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 855785093397463048) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7453277329477995986980) (lf 3211591) (lf 3211591))) (node (node (lf 1297071879269629980) (lf 9150404801462079504412) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12819292319) (lf 105558888251456) (lf 12819292319) (lf 12819292319)) (node (lf 7449960551) (lf 828753600296828940) (lf 7449960551) (lf 7449960551)) (node (lf 3359091) (lf 999907981276201030) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548869) (lf 3506557) (lf 1044957173836922968) (lf 548869)) (node (lf 1335331) (lf 981870486714155036) (lf 1335331) (lf 1335331)) (node (lf 869299194305052832) (lf 136347495530568) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 958563) (lf 936849886958714892) (lf 958563) (lf 958563))) (node (node (lf 385055) (lf 94562832187403) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 119852807929896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 765696606900404250) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 7305604289999667413014) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 123157785034763) (lf 10537312403) (lf 10537312403)) (node (lf 4362477609) (lf 102259413696564) (lf 4362477609) (lf 4362477609)) (node (lf 104576584825608357357895706) (lf 6272586614173472079880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522857) (lf 7674737332057157451802) (lf 3522857) (lf 3522857))) (node (node (lf 51129505521685) (lf 126458870685798) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104751532957843482) (lf 1116992771199778870) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108608643271) (lf 1044949471886704648) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342673) (lf 8191147093527231856678) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 85770967253020) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1117015863360159772) (lf 1351717) (lf 1351717)) (node (lf 13826056326) (lf 126450683002956) (lf 13826056326) (lf 13826056326)) (node (lf 1859795) (lf 8191291194421656813580) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 102258474123275) (lf 1695903) (lf 1695903)) (node (lf 103915728511147) (lf 981879282806980652) (lf 103915728511147) (lf 103915728511147)) (node (lf 123159329751184) (lf 101166881923120) (lf 123159329751184) (lf 123159329751184)) (node (lf 3195149) (lf 828759098526138390) (lf 3195149) (lf 3195149))) (node (node (lf 14563860629) (lf 123158187737099) (lf 14563860629) (lf 14563860629)) (node (lf 12550856883) (lf 15032975412) (lf 12550856883) (lf 12550856883)) (node (lf 12913148743045081579550) (lf 828752500516749320) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 891813892027105312) (lf 3375413) (lf 3375413))) (node (node (lf 846763051944411276) (lf 864776894657396764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107373) (lf 102260353335354) (lf 12685107373) (lf 12685107373)) (node (lf 9076870067985174806694) (lf 7969660049559096819724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244383) (lf 1044949473899970598) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9740061023700435124228) (lf 94560953106443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 15032811560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 128657893703766) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023655) (lf 6272613642368306118676) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 128652189450292) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 864785692227010604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777813) (lf 6051162634893771505672) (lf 1777813) (lf 1777813)) (node (lf 3211543) (lf 6125039693076896153626) (lf 3211543) (lf 3211543))) (node (node (lf 14564139145) (lf 126450682888203) (lf 14564139145) (lf 14564139145)) (node (lf 65424633159703) (lf 1053962166686400564) (lf 65424633159703) (lf 65424633159703)) (node (lf 1013431976446263456) (lf 6494019600652427411464) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244351) (lf 7305658340891777351716) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 85767007666204) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 1035951072080609338) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407411962027) (lf 6051252709085342334988) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539307) (lf 7969885249331675054128) (lf 3539307) (lf 3539307)))) (node (node (node (lf 42333143932933) (lf 119856096297000) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831877675) (lf 105557948629032) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495245658989871116) (lf 666607519896076296) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 1007709) (lf 7305766418486741418004) (lf 1007709) (lf 1007709))) (node (node (lf 10403094675) (lf 123157517262902) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 1116987273641639980) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 7969660047360073564168) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 828755800259641370) (lf 3522845) (lf 3522845))) (node (node (lf 102814874558611) (lf 119852807929867) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925158) (lf 1008911881861595190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859749) (lf 999900281473581064) (lf 1859749) (lf 1859749)) (node (lf 3342663) (lf 1044931881579446308) (lf 3342663) (lf 3342663))) (node (node (lf 10805829789) (lf 1008908581581832220) (lf 10805829789) (lf 10805829789)) (node (lf 175926223028272) (lf 981890277923536960) (lf 175926223028272) (lf 175926223028272)) (node (lf 13503516619794991923246) (lf 1044926382410612748) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506547) (lf 127557308973136) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 100064618266635) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1116978477548535836) (lf 2886000675) (lf 2886000675)) (node (lf 6644392003) (lf 128649974693960) (lf 6644392003) (lf 6644392003)) (node (lf 974931) (lf 7305766414088694906892) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 94567328825388) (lf 1187979) (lf 1187979)) (node (lf 8633913991695749628042) (lf 123159932780584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 792723702222815268) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 6125039690877872898070) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 1053944576715079738) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766673) (lf 1116994970222805044) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 7305604282303086018568) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 7969930273233320935450) (lf 3260715) (lf 3260715))) (node (node (lf 10478164982626875817996) (lf 136354475335800) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105016045559979) (lf 9150566945342316298294) (lf 105016045559979) (lf 105016045559979)) (node (lf 131407277777063) (lf 5534689831825006821388) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227993) (lf 909828290939273254) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483200005) (lf 85767678558219) (lf 2483200005) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 94563100622888) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852103) (lf 1053962166686400588) (lf 48933703852103) (lf 48933703852103)) (node (lf 991349) (lf 1071984264059142156) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 4832264203) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 819749695013699628) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097808) (lf 108864000188486) (lf 15034097808) (lf 15034097808)) (node (lf 3162383) (lf 7969786155846221561878) (lf 3162383) (lf 3162383))) (node (node (lf 12416376969) (lf 9060319304) (lf 12416376969) (lf 12416376969)) (node (lf 12550824083) (lf 5771984948) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195727) (lf 7674584199774221926408) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 127555698163744) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 123155771621404) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 1116994970222919738) (lf 12684992669) (lf 12684992669)) (node (lf 61030076801099) (lf 6272568601973985820684) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9664798854) (lf 100059182333963) (lf 9664798854) (lf 9664798854)) (node (lf 1035923583015338118) (lf 100060390408232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1117021358502264918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1693419988264583256) (lf 7674566191972782178324) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940553) (lf 837769590141796363) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 7453115184498247565320) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 7453205266386399789082) (lf 3326231) (lf 3326231))) (node (node (lf 972878684649324680) (lf 136348502523976) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107957927) (lf 136354475212852) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859683) (lf 828759097586614280) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 828755800930730020) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 1053928081825628188) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 9150639005135377612858) (lf 12953575599) (lf 12953575599)) (node (lf 1071986469458690218) (lf 7305631306099873546252) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3309935) (lf 8191291214212866113584) (lf 3309935) (lf 3309935)))) (node (node (node (lf 81000833945388945089052676) (lf 126452897726504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 1053947873035026472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 936823497538797576) (lf 5436465223) (lf 5436465223)) (node (lf 16577847519) (lf 1044943975133790228) (lf 16577847519) (lf 16577847519))) (node (node (lf 12013723795) (lf 1053942375476805643) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 9150566939844758159404) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 5903633718300100444168) (lf 16711950553) (lf 16711950553)) (node (lf 3277089) (lf 8781415875692177211418) (lf 3277089) (lf 3277089))) (node (node (lf 6862900449933387776138) (lf 126450683002891) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 123157516714038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1941669) (lf 7969849198544423469064) (lf 1941669) (lf 1941669)) (node (lf 3195211) (lf 7674737337554715590692) (lf 3195211) (lf 3195211))) (node (node (lf 15100813471) (lf 864776896133988380) (lf 15100813471) (lf 15100813471)) (node (lf 106115691421881) (lf 1116998268757917760) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040943823) (lf 7305676342096147333132) (lf 16040943823) (lf 16040943823)) (node (lf 3424633) (lf 7969930293024530235454) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704900767711243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1053928081825906716) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 1053962166686400584) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007667) (lf 7674737324360576057356) (lf 1007667) (lf 1007667))) (node (node (lf 1695889) (lf 123156845395979) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 126458870415400) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 101166210785318) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 105562176553024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864788446912544912) (lf 981890277923356724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060489179290) (lf 6125039683181291503624) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440941) (lf 828753601639006240) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397517) (lf 1117019159478976519) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 8634112154473037873206) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526599) (lf 6124985642184786214924) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 127555698212902) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 123155772432412) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 1035922479140667432) (lf 30239321546787) (lf 30239321546787)) (node (lf 1477229061658452038) (lf 136354475212876) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 8121147479) (lf 6125012668180596998164) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 9328836660) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511141) (lf 8633895976193365557292) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 936857581996605510) (lf 5839151123) (lf 5839151123)) (node (lf 3293455) (lf 127555698081814) (lf 3293455) (lf 3293455))) (node (node (lf 12416458901) (lf 5771952139) (lf 12416458901) (lf 12416458901)) (node (lf 11363716796102272647188) (lf 136347495530548) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967070927) (lf 6272640657369000624136) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 1044943975939096608) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 7084324429206577840156) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 1116994970222952506) (lf 35738356244527) (lf 35738356244527)) (node (lf 13355992209000575549482) (lf 6051225687487578062860) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3424615) (lf 855785096081817648) (lf 3424615) (lf 3424615)))) (node (node (node (lf 352267) (lf 105557411561483) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 1035927976698888232) (lf 26940786663461) (lf 26940786663461)) (node (lf 128656686538890) (lf 8634112174264247173210) (lf 128656686538890) (lf 128656686538890)) (node (lf 136905775456441) (lf 7305658332095684329492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7674638256168252833928) (lf 100064886882358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 123156845625388) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907527) (lf 5534689829625983565832) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277083) (lf 7305649328194964455450) (lf 3277083) (lf 3277083))) (node (node (lf 50029859676187) (lf 15033524300) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107859607) (lf 837769591081353270) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892579) (lf 7674638242969750470664) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 7969759141945038684196) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749213) (lf 819740899860201500) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325111) (lf 123158187802688) (lf 12819325111) (lf 12819325111)) (node (lf 1941739) (lf 7453223273088327909388) (lf 1941739) (lf 1941739)) (node (lf 3441009) (lf 909831590682116158) (lf 3441009) (lf 3441009)))) (node (node (node (lf 85771571798154) (lf 136348770959400) (lf 85771571798154) (lf 85771571798154)) (node (lf 102816082665643) (lf 119852807815208) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 747674511809495052) (lf 6375989323) (lf 6375989323)) (node (lf 16510730462) (lf 1044953870738587668) (lf 16510730462) (lf 16510730462))) (node (node (lf 7748434236364146507923) (lf 102263641669690) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 9150620983040286703660) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 828744803935240200) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 1044931880908357658) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539877081226) (lf 123159932780555) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 981884780365316150) (lf 16711688377) (lf 16711688377)) (node (lf 56631493189671) (lf 7969885227341442498568) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440973) (lf 1044953871812329508) (lf 3440973) (lf 3440973))) (node (node (lf 106113677893777) (lf 85767007830044) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 1076488969238724782) (lf 1044928581433901068) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3539321) (lf 8191291226307494019142) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 1044953874765119568) (lf 90117)) (node (lf 15101075617) (lf 1053928081825792028) (lf 15101075617) (lf 15101075617)) (node (lf 106115288670369) (lf 119852807848008) (lf 106115288670369) (lf 106115288670369)) (node (lf 202317522141232) (lf 7969786150348663422988) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 385041) (lf 837764098019508268) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 119852807847976) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 891789699885613068) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 6493947550754970746902) (lf 3162371) (lf 3162371))) (node (node (lf 1243022085866012676) (lf 102263910219834) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 35737416605737) (lf 123157516566580) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033349713947) (lf 1044917586049024008) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 7305766421785276301338) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 1117012563415990362) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 123157516828726) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208400238163494748198) (lf 7969903241739952013320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211601) (lf 7453277330577507614758) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 837755296490422283) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 9150566931048665137180) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1117021358502264904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 8191264172823892541452) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 1433735) (lf 1433735)) (node (lf 1351104630041640972) (lf 94562832252972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436416017) (lf 909820591069544490) (lf 5436416017) (lf 5436416017)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))) (node (node (lf 10805764245) (lf 105562445103168) (lf 10805764245) (lf 10805764245)) (node (lf 3959857203) (lf 5100863540) (lf 3959857203) (lf 3959857203)) (node (lf 6241755165) (lf 1044923083607244808) (lf 6241755165) (lf 6241755165)) (node (lf 3244337) (lf 7305676353091263610912) (lf 3244337) (lf 3244337))) (node (node (lf 720662262378037388) (lf 1117021359777448042) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 846779546229620890) (lf 8043645209526441345082) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870068535266394310) (lf 7305577262904345001996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342685) (lf 1044943976341749798) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1630343) (lf 1116978478555529244) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 4832264232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174317131) (lf 1053962166686400598) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040055) (lf 7969687075554907602964) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 126450682724363) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 9150422824656682041388) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 5460866824533992112136) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 8191291199919214952470) (lf 3277077) (lf 3277077))) (node (node (lf 12416458889) (lf 15033491528) (lf 12416458889) (lf 12416458889)) (node (lf 34638307581975) (lf 136347495612468) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025113761) (lf 7969741112153366380552) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506491) (lf 6494001601647080685604) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 9150359765465805717532) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 8486484160886587736122) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 130307900334283) (lf 7010456379322219577356) (lf 130307900334283) (lf 130307900334283)) (node (lf 3391851) (lf 7305766433879904206896) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1663115) (lf 5771689995) (lf 1663115) (lf 1663115)) (node (lf 1333091880732508168) (lf 123157785034792) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 51132727140365) (lf 1117021365481701482) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007723) (lf 936849887495585812) (lf 1007723) (lf 1007723))) (node (node (lf 5570207763) (lf 981884783653765174) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 981879282807259180) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 7010429355525432049672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440925) (lf 7305658335394219212826) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 136347495530507) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322663) (lf 864791188845625398) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772442787) (lf 891813890416492552) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 7674638258362913259556) (lf 3227975) (lf 3227975))) (node (node (lf 10625612834976808796176) (lf 837755297430192156) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7084410014100092207262) (lf 981890277923455040) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7449927759) (lf 7305658327697637818380) (lf 7449927759) (lf 7449927759)) (node (lf 3391859) (lf 127556637884486) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 123155771916316) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 119852807929928) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 958547) (lf 972878683977744396) (lf 958547) (lf 958547))) (node (node (lf 647199) (lf 94567328710700) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 15033090088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 765696607303057434) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 7969687076654419230742) (lf 3252619) (lf 3252619))) (node (node (lf 1286293) (lf 123157785698362) (lf 1286293) (lf 1286293)) (node (lf 4362477585) (lf 102259682132020) (lf 4362477585) (lf 4362477585)) (node (lf 104576584816600607743361050) (lf 6493947543058389352456) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162411) (lf 7969885237237047148570) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521677) (lf 126458870415371) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104749883086422042) (lf 1008926175512969270) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108608643239) (lf 8191327221019652587528) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359063) (lf 1044931881713664038) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 85771235688476) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391523) (lf 9150620974244193681436) (lf 24741763391523) (lf 24741763391523)) (node (lf 126457663250566) (lf 136347495612492) (lf 126457663250566) (lf 126457663250566)) (node (lf 1859763) (lf 1044949472155140108) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 102263909990452) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 123156845461548) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027440272) (lf 891809491497566256) (lf 14027440272) (lf 14027440272)) (node (lf 3244301) (lf 7305703369191469744150) (lf 3244301) (lf 3244301))) (node (node (lf 10805764233) (lf 123158188351552) (lf 10805764233) (lf 10805764233)) (node (lf 12282388643) (lf 126450682888244) (lf 12282388643) (lf 12282388643)) (node (lf 1576312102422429726) (lf 7010501413119470108680) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3391797) (lf 909828290536620064) (lf 3391797) (lf 3391797))) (node (node (lf 846764701413179532) (lf 85766739132444) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685107357) (lf 981886979388538938) (lf 12685107357) (lf 12685107357)) (node (lf 16712016103) (lf 8191020978444014092300) (lf 16712016103) (lf 16712016103)) (node (lf 3277151) (lf 1044953871946547238) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205138888510980100) (lf 94567328481320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005338427555) (lf 128649974415400) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829174300739) (lf 136354475212886) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023607) (lf 828750302298767380) (lf 2023607) (lf 2023607))) (node (node (lf 14026940557) (lf 136347495333895) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486540) (lf 8043645201829859950636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14497235092) (lf 6272523563778688778248) (lf 14497235092) (lf 14497235092)) (node (lf 3227927) (lf 6272613645666841002010) (lf 3227927) (lf 3227927))) (node (node (lf 828750302433935496) (lf 128651921014856) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437512784544503578662) (lf 1117012562409111604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709958062240) (lf 7305676339897124077576) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277119) (lf 7674593222366639472676) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 85767678754844) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 1053965470590124090) (lf 12953575611) (lf 12953575611)) (node (lf 131407411765419) (lf 6125039685380314759180) (lf 131407411765419) (lf 131407411765419)) (node (lf 3162479) (lf 8191246178216592326704) (lf 3162479) (lf 3162479)))) (node (node (node (lf 42334217674757) (lf 15033491496) (lf 42334217674757) (lf 42334217674757)) (node (lf 58827831894059) (lf 105558888153128) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495245659191222284) (lf 693629117660348424) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 208915397509212) (lf 7674737328758622568468) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 12013707411) (lf 1035927976698888203) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 1008926174841880620) (lf 12819243183) (lf 12819243183)) (node (lf 189121973370952) (lf 8191020976244990836744) (lf 189121973370952) (lf 189121973370952)) (node (lf 3178785) (lf 7010528444612839030810) (lf 3178785) (lf 3178785))) (node (node (lf 120407060603027) (lf 119856096297046) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 8633941017687197483062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1941737) (lf 127555697967112) (lf 1941737) (lf 1941737)) (node (lf 3457353) (lf 891813892295540772) (lf 3457353) (lf 3457353))) (node (node (lf 106113677910173) (lf 9150422815860589019164) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028256) (lf 123158187917376) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040943847) (lf 6494019602851450667020) (lf 16040943847) (lf 16040943847)) (node (lf 3252619) (lf 127557845844056) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 9060401163) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 981870486714236956) (lf 6644097059) (lf 6644097059)) (node (lf 11880144581317376917571) (lf 136347495612488) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 974899) (lf 7453340366678639755276) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 981879282806915079) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1035947767908483112) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 792723702625468452) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 7305631311597431685142) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 1116994971229945914) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864788446912544912) (lf 105557948629044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 7674539163777948139528) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 1044953871141240858) (lf 3309867) (lf 3309867))) (node (node (lf 10478164980977407000588) (lf 136354475212811) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559963) (lf 1035951071812173878) (lf 105016045559963) (lf 105016045559963)) (node (lf 135805324288199) (lf 5682263784414951669772) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277145) (lf 936849888703545382) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 981870486713761803) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 94563771711528) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 1117012562409111628) (lf 44535120453641) (lf 44535120453641)) (node (lf 958517) (lf 7305586274501646270484) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 5100699659) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125925) (lf 819749695953223724) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 114361558327376) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 1044931880639922198) (lf 3211535) (lf 3211535))) (node (node (lf 14563860617) (lf 9328754760) (lf 14563860617) (lf 14563860617)) (node (lf 837769598262853778) (lf 119852807847988) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101321435) (lf 7969732104954111623176) (lf 15101321435) (lf 15101321435)) (node (lf 3522869) (lf 7305766425083811184672) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 1116978477548240924) (lf 4228128799) (lf 4228128799)) (node (lf 864795044787617948) (lf 981886979388571706) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61030076604459) (lf 7305586270103599759372) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162467) (lf 7969786166841337839658) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1138699) (lf 100064886702120) (lf 1138699) (lf 1138699)) (node (lf 1035927981061849222) (lf 100061329932328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1035951074228093018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 206716307161204) (lf 7305649324896429572116) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11879587985) (lf 837769595577647158) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 94563100852268) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 7674476113383164837896) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 6125057707475405668378) (lf 3162395) (lf 3162395))) (node (node (lf 972878685320429704) (lf 119856096297036) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015777091751) (lf 1053968763756265524) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 7010555456314998652936) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 7010528450110397169700) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 1116978477548339228) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 105558217130048) (lf 12953575583) (lf 12953575583)) (node (lf 1071986469458493610) (lf 7453205258689818394636) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3342703) (lf 1044949474571059248) (lf 3342703) (lf 3342703)))) (node (node (node (lf 81000834017446539126980612) (lf 126450682626059) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1116998268757737512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 666609718516678668) (lf 6376005711) (lf 6376005711)) (node (lf 16577847487) (lf 7969930269934786052116) (lf 16577847487) (lf 16577847487))) (node (node (lf 14161207443) (lf 1053942377691824182) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 1035951071141085228) (lf 16040452267) (lf 16040452267)) (node (lf 1843417) (lf 6051207670890045292552) (lf 1843417) (lf 1843417)) (node (lf 3195173) (lf 7305703371390492999706) (lf 3195173) (lf 3195173))) (node (node (lf 8043492070650799079562) (lf 136348502523990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 1053942375476953142) (lf 12953526455) (lf 12953526455)) (node (lf 129757943185572) (lf 1044939576281907208) (lf 129757943185572) (lf 129757943185572)) (node (lf 3260747) (lf 7969885242734605287460) (lf 3260747) (lf 3260747))) (node (node (lf 10805813393) (lf 8043645193033766928412) (lf 10805813393) (lf 10805813393)) (node (lf 106115691421873) (lf 1008926176184057920) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040943791) (lf 7453250294686092181516) (lf 16040943791) (lf 16040943791)) (node (lf 3449251) (lf 7674755370644922777670) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 774704907143184412) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1116978477548617756) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 1117012562409111624) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 7969885229540465754124) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1035922479140667403) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 136354475212840) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 101166210834470) (lf 5436465229) (lf 5436465229)) (node (lf 3178761) (lf 6272631657866327261206) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 105557948629003) (lf 12282159251) (lf 12282159251)) (node (lf 105564995960976) (lf 123158187737140) (lf 105564995960976) (lf 105564995960976)) (node (lf 120410617757850) (lf 828750301493461000) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457325) (lf 7305658338692754096160) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638235) (lf 1117019159478976523) (lf 103914654638235) (lf 103914654638235)) (node (lf 102816351084699) (lf 9150620988537844842550) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143526567) (lf 6272559594774731063308) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473755) (lf 1071957877524906022) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 1035913683047514123) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 1053936877918584872) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477229061188665352) (lf 1117019159478976588) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 8121147447) (lf 6272586620770541846548) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 119852807651339) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 9150404810258172526636) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 936859781019861066) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 7674737329858134196246) (lf 3326223) (lf 3326223))) (node (node (lf 14563942549) (lf 9328836680) (lf 14563942549) (lf 14563942549)) (node (lf 1387172460461588500) (lf 119852807929908) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967070879) (lf 6494001586253917896712) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 7969930276531855818784) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 774704902915325980) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211759) (lf 981886979388653626) (lf 35738356211759) (lf 35738356211759)) (node (lf 13355992209000575352874) (lf 6125012663782550487052) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3457383) (lf 891813893100847152) (lf 3457383) (lf 3457383)))) (node (node (node (lf 614411) (lf 9060286504) (lf 614411) (lf 614411)) (node (lf 22542605918217) (lf 1053942375476805672) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491845258) (lf 9150621008329054142554) (lf 128657491845258) (lf 128657491845258)) (node (lf 136904835801273) (lf 7674593213570546450452) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 100064618528822) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 1116987273641525292) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 5682263782215928414216) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 7453223280784909303834) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 126450682920971) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 837769592020877366) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925347) (lf 7969786148149640167432) (lf 1925347) (lf 1925347)) (node (lf 3547567) (lf 828759099465662500) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732817) (lf 8043600157037493141532) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819325103) (lf 1035933474257174592) (lf 12819325103) (lf 12819325103)) (node (lf 15906726061) (lf 7674584201973245181964) (lf 15906726061) (lf 15906726061)) (node (lf 3457393) (lf 127556101013566) (lf 3457393) (lf 3457393)))) (node (node (node (lf 94567664820362) (lf 94561490010123) (lf 94567664820362) (lf 94567664820362)) (node (lf 129204361732267) (lf 15032975400) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 765688910319009804) (lf 7449731147) (lf 7449731147)) (node (lf 16510730430) (lf 1044957169273520148) (lf 16510730430) (lf 16510730430))) (node (node (lf 1220629) (lf 102263910105146) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9150638997438796218412) (lf 1450033) (lf 1450033)) (node (lf 52233044189259) (lf 7305586267904576503816) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211559) (lf 855785094605422618) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 123159933182042) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 123157516746806) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029808136231) (lf 8191246156226359771144) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 828755801064947750) (lf 3457357) (lf 3457357))) (node (node (lf 123705863938193) (lf 85767678918684) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 1053965470992777280) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449747505) (lf 8781415867995595816972) (lf 7449747505) (lf 7449747505)) (node (lf 3187075) (lf 1044949476047454278) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 8781623070961850581072) (lf 155653)) (node (lf 123708011454609) (lf 1116978477548503068) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305118384) (lf 15033008200) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 24696717360) (lf 891813890684928012) (lf 24696717360) (lf 24696717360))) (node (node (lf 647185) (lf 864785690750451723) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 15033008168) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 891789700288266252) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 828747003898052630) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 981886979388424203) (lf 10537312403) (lf 10537312403)) (node (lf 3288703017) (lf 1053942375476805684) (lf 3288703017) (lf 3288703017)) (node (lf 104576584825608357357961290) (lf 5903651732698609958920) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3424553) (lf 7453340374375221149722) (lf 3424553) (lf 3424553))) (node (node (lf 51129237069845) (lf 1117012562409111563) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104751532957909034) (lf 1035927976699150390) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13208400242012120989734) (lf 7969930263337716285448) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244369) (lf 7674638259462424887334) (lf 3244369) (lf 3244369)))) (node (node (node (lf 89070240874630) (lf 837755301926486044) (lf 89070240874630) (lf 89070240874630)) (node (lf 15235113123) (lf 1035951070067343388) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 119852807929932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023635) (lf 1044946173620207628) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 100059182432267) (lf 1695879) (lf 1695879)) (node (lf 1351106279510409228) (lf 94563100688428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396576851988690042896) (lf 936842189236469802) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217))) (node (node (lf 10134659209) (lf 981890277923356683) (lf 10134659209) (lf 10134659209)) (node (lf 3557187603) (lf 5771952180) (lf 3557187603) (lf 3557187603)) (node (lf 1567303803656044572) (lf 6272631650169745866760) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3260721) (lf 828759099197227040) (lf 3260721) (lf 3260721))) (node (node (lf 846764701413228692) (lf 774704900767809564) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 855786745484361882) (lf 1008911882130030650) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076870068535266394278) (lf 7453151215494289850380) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162463) (lf 7969930279830390702118) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122313) (lf 1116978477548142603) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 5100699688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50032947060803) (lf 1117012562409111638) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130791) (lf 6051252713483388846100) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 128651921014836) (lf 9731940489) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 864785691287486508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777875) (lf 5682227753418909384712) (lf 1777875) (lf 1777875)) (node (lf 3293461) (lf 1044949472826228758) (lf 3293461) (lf 3293461))) (node (node (lf 14563942537) (lf 15033524296) (lf 14563942537) (lf 14563942537)) (node (lf 65425170161703) (lf 123159932780596) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622460577) (lf 8191102041038283653128) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 828753601907441700) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 864776894657495068) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 8634058113476532584506) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130307900137643) (lf 7305604284502109274124) (lf 130307900137643) (lf 130307900137643)) (node (lf 3441003) (lf 1044939578966261808) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155085) (lf 9328836648) (lf 1155085) (lf 1155085)) (node (lf 1333091880732491784) (lf 1053944574500093992) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1495245659191222346) (lf 9150639029324633423974) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1007707) (lf 972878684514615316) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 123157517230134) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 123156845740076) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 7305577260705321746440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3473693) (lf 7453232287984164061210) (lf 3473693) (lf 3473693))) (node (node (lf 102815008792731) (lf 136348770959436) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505322647) (lf 864791189785149494) (lf 135802505322647) (lf 135802505322647)) (node (lf 1908963) (lf 936849886690279432) (lf 1908963) (lf 1908963)) (node (lf 3260743) (lf 7969786163542802956324) (lf 3260743) (lf 3260743))) (node (node (lf 1297071879269629968) (lf 837755297698627612) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1581121) (lf 123158187835456) (lf 1581121) (lf 1581121)) (node (lf 7449927727) (lf 7453232280287582666764) (lf 7449927727) (lf 7449927727)) (node (lf 3424627) (lf 972891881070067792) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1035913683047907356) (lf 2885984291) (lf 2885984291)) (node (lf 869298094524989600) (lf 15033090120) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1007735) (lf 999900281742016524) (lf 1007735) (lf 1007735))) (node (node (lf 647215) (lf 94563100622859) (lf 647215) (lf 647215)) (node (lf 8633913991695816810634) (lf 126450683002920) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 101165405528090) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 1044919786011836438) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1035930175722176523) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 102260353220660) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825607806998102042) (lf 828747002958528520) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195179) (lf 7674755346455666966554) (lf 3195179) (lf 3195179))) (node (node (lf 10477894764999764770828) (lf 128657893703691) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 94905178124557991190806554) (lf 8486484158687564480566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135805726957799) (lf 1044953869933281288) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490135) (lf 855785095410728998) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 85771235721244) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 9150638988642703196188) (lf 29140078370853) (lf 29140078370853)) (node (lf 15436669062) (lf 123159932780620) (lf 15436669062) (lf 15436669062)) (node (lf 1728691) (lf 8781587004781436207116) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 105557411659787) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577771) (lf 1035922479140732972) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329751184) (lf 909823889604427824) (lf 123159329751184) (lf 123159329751184)) (node (lf 3260685) (lf 7453277321781414592534) (lf 3260685) (lf 3260685))) (node (node (lf 12416458903) (lf 1035933474257109003) (lf 12416458903) (lf 12416458903)) (node (lf 12282388627) (lf 128649974579252) (lf 12282388627) (lf 12282388627)) (node (lf 1576312102153994270) (lf 7305649318299359805448) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3424565) (lf 936849888300892192) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 85767007567900) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 123157785149498) (lf 12953559213) (lf 12953559213)) (node (lf 16644907238) (lf 1044916486805815308) (lf 16644907238) (lf 16644907238)) (node (lf 3318163) (lf 828759099868315690) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605864921497911300) (lf 3489988619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 136347495333928) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 1053968763756265558) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 7010483405318030360596) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 136347495333899) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 1008911881190506540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106587207) (lf 6493884492663606050824) (lf 48934106587207) (lf 48934106587207)) (node (lf 3277079) (lf 7010483408616565243930) (lf 3277079) (lf 3277079))) (node (node (lf 972865490509791368) (lf 128649974579211) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437512784544503578646) (lf 126458870415412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709957996704) (lf 7674611221371986198536) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309887) (lf 7969741127546529169444) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 981870486713958428) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1117015865373425722) (lf 106115691372703) (lf 106115691372703)) (node (lf 129207851638955) (lf 6272613637970259607564) (lf 129207851638955) (lf 129207851638955)) (node (lf 3260783) (lf 1044943977012838448) (lf 3260783) (lf 3260783)))) (node (node (node (lf 42334217805837) (lf 15032713227) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831861283) (lf 981890277923356712) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 891787500862357512) (lf 1695823) (lf 1695823)) (node (lf 1941693) (lf 7969885233938512265236) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 1053942375476805639) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8486484153190006341676) (lf 16040468655) (lf 16040468655)) (node (lf 189124053770326) (lf 1044916486537379848) (lf 189124053770326) (lf 189124053770326)) (node (lf 3211553) (lf 7305676349792728727578) (lf 3211553) (lf 3211553))) (node (node (lf 120409073885339) (lf 15033491542) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076626847213796245654) (lf 100061330079798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15906709669) (lf 1071957875511640072) (lf 15906709669) (lf 15906709669)) (node (lf 3490121) (lf 936849888569327652) (lf 3490121) (lf 3490121))) (node (node (lf 123705863954589) (lf 864776895194464284) (lf 123705863954589) (lf 123705863954589)) (node (lf 1441187619047604256) (lf 1035933474257289280) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407411994831) (lf 828755799320117260) (lf 131407411994831) (lf 131407411994831)) (node (lf 3375481) (lf 127558248497246) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 15033491467) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 123155771998236) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 123159932780616) (lf 1630279) (lf 1630279)) (node (lf 1007715) (lf 7674701295563557027852) (lf 1007715) (lf 1007715))) (node (node (lf 1302673) (lf 981879282806915083) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 1053962166686400552) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 936838890701586468) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 7674566193072293806102) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044682629126) (lf 1116994970222805003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105564995961004) (lf 105558217064500) (lf 105564995961004) (lf 105564995961004)) (node (lf 122060489244874) (lf 7969687068957837836296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375405) (lf 7305649331493499338784) (lf 3375405) (lf 3375405))) (node (node (lf 10478164982626875768844) (lf 136354475368568) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015911276715) (lf 1053965470321688630) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805324288167) (lf 5903624713299868942348) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342681) (lf 972878685722574886) (lf 3342681) (lf 3342681)))) (node (node (node (lf 73735) (lf 981870490002604060) (lf 73735) (lf 73735)) (node (lf 11544076450) (lf 981879282806915112) (lf 11544076450) (lf 11544076450)) (node (lf 48933166964745) (lf 126458870415436) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 7674521155976508391444) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 9328754740) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059277) (lf 8043600165833586163756) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 122058139721822) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 891813891356016662) (lf 3244303) (lf 3244303))) (node (node (lf 14564139159) (lf 5771952135) (lf 14564139159) (lf 14564139159)) (node (lf 1387172460461703204) (lf 15033008180) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101321423) (lf 8191093033839028895752) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 7674737335355692335136) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 774704901304713244) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 123157785182266) (lf 1564735) (lf 1564735)) (node (lf 58830516477995) (lf 7453160222693544607756) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 127555698245674) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 102258474024971) (lf 106507) (lf 106507)) (node (lf 1035927981531652230) (lf 981884780365135912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314800843) (lf 1053965472737607770) (lf 129207314800843) (lf 129207314800843)) (node (lf 1693419988264583256) (lf 7674584206371291693076) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027071633) (lf 864791188308672523) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 94563771940908) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 7969624018563054534664) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195163) (lf 6272631660065350516762) (lf 3195163) (lf 3195163))) (node (node (lf 972878685320413320) (lf 15033491532) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091735) (lf 1117019159478976564) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181459523) (lf 7305703361494888349704) (lf 7181459523) (lf 7181459523)) (node (lf 3440961) (lf 7305676355290286866468) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 819740898920677404) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 105558888218688) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062978719843958954) (lf 7674566187574735667212) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3375473) (lf 1044953872617635888) (lf 3375473) (lf 3375473)))) (node (node (node (lf 81000834017453136398098442) (lf 126453166161960) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 5100863528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 666609718919331852) (lf 7449747535) (lf 7449747535)) (node (lf 16577716415) (lf 8191291198819703324692) (lf 16577716415) (lf 16577716415))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 1053965469650599980) (lf 12819226791) (lf 12819226791)) (node (lf 2040025) (lf 6124994647185017716744) (lf 2040025) (lf 2040025)) (node (lf 3260709) (lf 7453277323980437848090) (lf 3260709) (lf 3260709))) (node (node (lf 8043618172539944263818) (lf 136347495612427) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136902151184567) (lf 1116992771199664182) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 7453376393276635529224) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 1044943976207532068) (lf 3342667) (lf 3342667))) (node (node (lf 12953329821) (lf 1008911880116764700) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421857) (lf 8486484164185122619456) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040911055) (lf 7674611223571009454092) (lf 16040911055) (lf 16040911055)) (node (lf 3473785) (lf 1044946177512521798) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 85765396856843) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1008926173768138780) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 126458870415432) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 1044943974596919308) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1053936877918584843) (lf 1433739) (lf 1433739)) (node (lf 11068262641749675245580) (lf 1117019159478976552) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436448841) (lf 936839990213214246) (lf 5436448841) (lf 5436448841)) (node (lf 3211529) (lf 6493992586751244533782) (lf 3211529) (lf 3211529))) (node (node (lf 12282224791) (lf 105558217064459) (lf 12282224791) (lf 12282224791)) (node (lf 105564995944592) (lf 1035933474257109044) (lf 105564995944592) (lf 105564995944592)) (node (lf 999919527894007962) (lf 7305631303900850290696) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506477) (lf 7453232291282698944544) (lf 3506477) (lf 3506477))) (node (node (lf 103914386186389) (lf 1117019160754192486) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221098) (lf 9150639002936354357302) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 135805726941383) (lf 6493920523659648335884) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 1044939578295173158) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 1053928081825431559) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 1116987273641295912) (lf 56628003282983) (lf 56628003282983)) (node (lf 1477229061658451976) (lf 1117021358502264908) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 119856096297012) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577765) (lf 837764093523214380) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586579) (lf 972891876976427088) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 7969885235038023893014) (lf 3178773) (lf 3178773))) (node (node (lf 12416360585) (lf 119852807815175) (lf 12416360585) (lf 12416360585)) (node (lf 1499191) (lf 15033090100) (lf 1499191) (lf 1499191)) (node (lf 1008928926708908190) (lf 828753600028393480) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 1044949473497317408) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 8043555121041219354652) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211743) (lf 123157785264186) (lf 35738356211743) (lf 35738356211743)) (node (lf 13355992207350703931434) (lf 6272586616372495335436) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3506535) (lf 909828291610361904) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1155211) (lf 9328721960) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 1116992771199516712) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398212746) (lf 9150639022727563657306) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136905708339416) (lf 7305703368091958116372) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1543675923) (lf 100061329932299) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 981879282807177260) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907479) (lf 5903624711100845686792) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326235) (lf 7969732114849716273178) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 128649974611979) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841255) (lf 1008908583326662710) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859747) (lf 8191147077034557440008) (lf 1859747) (lf 1859747)) (node (lf 3457347) (lf 7010555471708161441828) (lf 3457347) (lf 3457347))) (node (node (lf 10625612834976808796176) (lf 1008906382558543900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819325087) (lf 1053947873035092032) (lf 12819325087) (lf 12819325087)) (node (lf 1941677) (lf 7969732107153134878732) (lf 1941677) (lf 1941677)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023)))) (node (node (node (lf 774704907479523466) (lf 819749693805658123) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102815948431523) (lf 126450682888232) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 792710508083281932) (lf 6375989319) (lf 6375989319)) (node (lf 16510599358) (lf 6051225692985136201750) (lf 16510599358) (lf 16510599358))) (node (node (lf 29139004465171) (lf 102259682131979) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941189365801) (lf 100060390408244) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133398278219) (lf 7674521149379438624776) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227943) (lf 891813891624452122) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 1035947767908483083) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1053942375476985910) (lf 1531963) (lf 1531963)) (node (lf 65427854647335) (lf 1044943974328483848) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490125) (lf 1044928583178731558) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454621) (lf 981870486714122268) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 1117015865776078912) (lf 106115557171377) (lf 106115557171377)) (node (lf 24696963152) (lf 828759097855049740) (lf 24696963152) (lf 24696963152)) (node (lf 3219847) (lf 1044953874094030918) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 1071984268622544976) (lf 286725)) (node (lf 8265006124671624773776) (lf 85767678951452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194305118368) (lf 128649974612040) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 974965) (lf 909828289194442764) (lf 974965) (lf 974965))) (node (node (lf 253963) (lf 94567060275244) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 136347495530536) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 101165137092630) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 7010456384819777716246) (lf 3195139) (lf 3195139))) (node (node (lf 1220755) (lf 981886982677020730) (lf 1220755) (lf 1220755)) (node (lf 4362477613) (lf 1116992771199516724) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608357357961242) (lf 6051225685288554807304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457321) (lf 7969849208440028119066) (lf 3457321) (lf 3457321))) (node (node (lf 18143888187405) (lf 1117012563684425818) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909018) (lf 1053942375477067830) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407277777123) (lf 8191291192222633558024) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260753) (lf 7969786164642314584102) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 864776894657298443) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1053965468576858140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 15033090124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023603) (lf 8781559983183671934988) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 100064886702132) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 94563771777068) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097870) (lf 101166881873968) (lf 15034097870) (lf 15034097870)) (node (lf 3178765) (lf 7674593214670058078230) (lf 3178765) (lf 3178765))) (node (node (lf 12416376981) (lf 123158188318784) (lf 12416376981) (lf 12416376981)) (node (lf 3959873587) (lf 119852807815220) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7305703374689027883040) (lf 3309873) (lf 3309873))) (node (node (lf 846764701413228684) (lf 85765396955164) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559227) (lf 9150449853951027707962) (lf 12953559227) (lf 12953559227)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211615) (lf 8191291208715307974694) (lf 3211615) (lf 3211615)))) (node (node (node (lf 40134926016521) (lf 1116978478823964700) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952419553286) (lf 119852807651368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829040083011) (lf 126458870415446) (lf 58829040083011) (lf 58829040083011)) (node (lf 16712130743) (lf 6125039689778361270292) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 128649974415371) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 864785691555921964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728661) (lf 5903588682303826657288) (lf 1728661) (lf 1728661)) (node (lf 3162391) (lf 6051252716781923729434) (lf 3162391) (lf 3162391))) (node (node (lf 14564139169) (lf 126452897726536) (lf 14564139169) (lf 14564139169)) (node (lf 65425170161687) (lf 1035947767908483124) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709958062288) (lf 1044926382142177288) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162431) (lf 7010510435711887654948) (lf 3162431) (lf 3162431))) (node (node (lf 12819112095) (lf 85766739230748) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 9150566947541339553850) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407411962059) (lf 7453178237092054122508) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457387) (lf 7674737344151785357360) (lf 3457387) (lf 3457387)))) (node (node (node (lf 42333143965709) (lf 119852807553035) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 1116994970222805032) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458444) (lf 666607519493423112) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1007675) (lf 127555698065428) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 123157516566539) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 1035922479141011500) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 6494019610548032061466) (lf 3490077) (lf 3490077))) (node (node (lf 120407194837147) (lf 119855827861590) (lf 120407194837147) (lf 120407194837147)) (node (lf 7010591510958326464662) (lf 8043645207327418089526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1941731) (lf 972878683709308936) (lf 1941731) (lf 1941731)) (node (lf 3293511) (lf 8191147092427720228900) (lf 3293511) (lf 3293511))) (node (node (lf 1297071879269613584) (lf 8043618171436002656284) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 35738356162593) (lf 1116998268757835840) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076833839) (lf 7674593209172499939340) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473779) (lf 999913478834339920) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 9060024331) (lf 286731) (lf 286731)) (node (lf 6644080675) (lf 1053928081825824796) (lf 6644080675) (lf 6644080675)) (node (lf 5033746499) (lf 126450683002952) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 127555697999884) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 94563771711499) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 136347495612456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 891797396467007514) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 8781343815899115896854) (lf 3318163) (lf 3318163))) (node (node (lf 47830836371475) (lf 1053944574500093963) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751783085) (lf 123157785034804) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 7010456377123196321800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 8781559990880253329434) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875818004) (lf 128657893974122) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105016045559987) (lf 8634058111277509328950) (lf 105016045559987) (lf 105016045559987)) (node (lf 131407277777095) (lf 8781623031379431981064) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178841) (lf 891813892429758502) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 94561490010152) (lf 29140078338053) (lf 29140078338053)) (node (lf 126457663250566) (lf 1035947767908483148) (lf 126457663250566) (lf 126457663250566)) (node (lf 135255098540210) (lf 1044953870201716748) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187857) (lf 9060286516) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 1116987273641361452) (lf 103915460059301) (lf 103915460059301)) (node (lf 123159329751184) (lf 936845487771353136) (lf 123159329751184) (lf 123159329751184)) (node (lf 3326221) (lf 7674638250666331865110) (lf 3326221) (lf 3326221))) (node (node (lf 14563942551) (lf 1053947873035026443) (lf 14563942551) (lf 14563942551)) (node (lf 12550824099) (lf 136347495497780) (lf 12550824099) (lf 12550824099)) (node (lf 12913148743045081579550) (lf 7453223270889304653832) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473717) (lf 972878685319921696) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 981870486713860124) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 1053944574500208698) (lf 12953559197) (lf 12953559197)) (node (lf 1925227) (lf 8781316788803793485836) (lf 1925227) (lf 1925227)) (node (lf 3342687) (lf 7305703380186586021930) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205152083120300038) (lf 100064618266664) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 819750800901554310) (lf 837769590141796392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 1117019159478976598) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039929) (lf 7305631310497920057364) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 136348770959412) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 8633941012189639344172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721031) (lf 7305541231908302716936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 7305631313796454940698) (lf 3293463) (lf 3293463))) (node (node (lf 972878685320429716) (lf 128652189450312) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091763) (lf 128657893703732) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709555343520) (lf 1044928581165465608) (lf 123709555343520) (lf 123709555343520)) (node (lf 3350935) (lf 1044926384021225508) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 123155771719708) (lf 14966579355) (lf 14966579355)) (node (lf 12953575607) (lf 9150620990736868098106) (lf 12953575607) (lf 12953575607)) (node (lf 1071986469458690250) (lf 7010483400919983849484) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3285391) (lf 7969930285327948841008) (lf 3285391) (lf 3285391)))) (node (node (node (lf 80999653353768227677749252) (lf 15033524264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 123158187737128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 936823497136144392) (lf 5436465227) (lf 5436465227)) (node (lf 1933500) (lf 8191246162823429537812) (lf 1933500) (lf 1933500))) (node (node (lf 10403111059) (lf 1053942377423388726) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 8634058105779951190060) (lf 11745452199) (lf 11745452199)) (node (lf 189124053770312) (lf 5682272789415183171592) (lf 189124053770312) (lf 189124053770312)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321))) (node (node (lf 120409073868947) (lf 15033090059) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651826838) (lf 981884780365283382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1908901) (lf 7305766411889671651336) (lf 1908901) (lf 1908901)) (node (lf 3162443) (lf 127555698196516) (lf 3162443) (lf 3162443))) (node (node (lf 12953329823) (lf 864776895462899740) (lf 12953329823) (lf 12953329823)) (node (lf 175926222913568) (lf 1053947873035206720) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411994799) (lf 7010528436916257636364) (lf 131407411994799) (lf 131407411994799)) (node (lf 3408249) (lf 130857454469230) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 85771235426332) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1035913683047989276) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 1035947767908483144) (lf 47833655337027) (lf 47833655337027)) (node (lf 1007699) (lf 7453376395475658784780) (lf 1007699) (lf 1007699))) (node (node (lf 1433745) (lf 981879286095626284) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 1117012562409111592) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 792724801734443046) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3547567) (lf 8781370837496880168982) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044239291965446) (lf 1116994971498381370) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97318457409680) (lf 105558888153140) (lf 97318457409680) (lf 97318457409680)) (node (lf 122060489244826) (lf 1044919785072312328) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391789) (lf 7674584212968361459744) (lf 3391789) (lf 3391789))) (node (node (lf 88521223397525) (lf 1053968763756265483) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 1117015865104990262) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608413863) (lf 6051198665889813790732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 999900283486847014) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 123155771523083) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 123156845396008) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 128657893703756) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147495) (lf 6051225691885624573972) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 5771788299) (lf 5435957261) (lf 5435957261)) (node (lf 130303739125901) (lf 1008906383632285740) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151171) (lf 15570763899) (lf 5839151171) (lf 5839151171)) (node (lf 3260687) (lf 936849887629803542) (lf 3260687) (lf 3260687))) (node (node (lf 10805747849) (lf 9060401224) (lf 10805747849) (lf 10805747849)) (node (lf 1387172460461703188) (lf 128649974612020) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101321375) (lf 1044925282630533128) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 7969885240535582031904) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 6862963500321660567580) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 1053944574500241466) (lf 35738356244535) (lf 35738356244535)) (node (lf 13355992209000575549514) (lf 7674521151578461880332) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3408231) (lf 7674755355251759988778) (lf 3408231) (lf 3408231)))) (node (node (node (lf 221195) (lf 102263909990440) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 123157516566568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860593516682) (lf 1117015867520909402) (lf 119860593516682) (lf 119860593516682)) (node (lf 206716307144792) (lf 828753600833699860) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14027202705) (lf 100064618414134) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 981879282807144492) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 1044912088490803208) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 6493992588950267789338) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 15033008139) (lf 1269787) (lf 1269787)) (node (lf 135802505339063) (lf 1117021358502264884) (lf 135802505339063) (lf 135802505339063)) (node (lf 13060772241828601151522) (lf 7453277314084833198088) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3473729) (lf 7453250307880231714852) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 819740899189112860) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 981890277923422272) (lf 105015911309471) (lf 105015911309471)) (node (lf 1071985919098699946) (lf 7010501415318493364236) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3408241) (lf 891817192172601406) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95118293082253) (lf 128652189450280) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218878664867) (lf 5771952168) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 693631316683603980) (lf 5302214727) (lf 5302214727)) (node (lf 16040845503) (lf 1044949472692011028) (lf 16040845503) (lf 16040845503))) (node (node (lf 14161240211) (lf 864793387331960843) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 1117015864433901612) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 6493929528659879837704) (lf 16711950553) (lf 16711950553)) (node (lf 3309861) (lf 7969786158045244817434) (lf 3309861) (lf 3309861))) (node (node (lf 8043618171440365453450) (lf 123159932780551) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 100061330112566) (lf 16711622839) (lf 16711622839)) (node (lf 61029808365639) (lf 7674737322161552801800) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391821) (lf 7969930278730879074340) (lf 3391821) (lf 3391821))) (node (node (lf 15100813469) (lf 9150449837458353291292) (lf 15100813469) (lf 15100813469)) (node (lf 106115691389105) (lf 8634058116775067467840) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911023) (lf 7969759128750899150860) (lf 16040911023) (lf 16040911023)) (node (lf 3506553) (lf 7969930297422576746566) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204363) (lf 85771235524636) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 8486484144393913319452) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 128657893703752) (lf 56630687899719) (lf 56630687899719)) (node (lf 679987) (lf 7674755338759085572108) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 1116987273641295879) (lf 1695883) (lf 1695883)) (node (lf 1351106279510458404) (lf 1117021358502264872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388905489) (lf 127554489901094) (lf 44535388905489) (lf 44535388905489)) (node (lf 3227913) (lf 7674584207470803320854) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 105562176667712) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 1053947873035026484) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 7674566185375712411656) (lf 6241869901) (lf 6241869901)) (node (lf 3522861) (lf 7674593220167616217120) (lf 3522861) (lf 3522861))) (node (node (lf 103914386186381) (lf 1117021358502264839) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221082) (lf 864793387868880954) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135805726941351) (lf 828743704692031500) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539291) (lf 7674737338654227218470) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 1053928081825431563) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 102258474123304) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 123159932780630) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 7305604288900155785236) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 15033491508) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 1008908582655574060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794259) (lf 127557308473424) (lf 1794259) (lf 1794259)) (node (lf 3195157) (lf 1044943975268007958) (lf 3195157) (lf 3195157))) (node (node (lf 14563844233) (lf 119852807815179) (lf 14563844233) (lf 14563844233)) (node (lf 34638307680295) (lf 126450683002932) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025179345) (lf 7305658325498614562824) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440955) (lf 1044953871543894048) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 1008900885000323100) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 1035930175722405946) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407546245323) (lf 6493947545257412608012) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539303) (lf 936849889374634032) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1269899) (lf 9328754728) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 864793387331960872) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 1053968771675144294) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905708339384) (lf 7969786154746709934100) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1812111379) (lf 100064886964278) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 123156845658156) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 6124985639985762959368) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375389) (lf 6272640667264605274138) (lf 3375389) (lf 3375389))) (node (node (lf 85231410240267290920763402) (lf 128652189450316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 8633913996089433210934) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772475619) (lf 1044931879700398088) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 7305703376888051138596) (lf 3162439) (lf 3162439))) (node (node (lf 1297054836638056464) (lf 8633895967397272535068) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819292335) (lf 1116998268757803072) (lf 12819292335) (lf 12819292335)) (node (lf 1957999) (lf 6272640659568023879692) (lf 1957999) (lf 1957999)) (node (lf 3539313) (lf 972886383511928902) (lf 3539313) (lf 3539313)))) (node (node (node (lf 94568470126730) (lf 819749699509993516) (lf 94568470126730) (lf 94568470126730)) (node (lf 129204227498147) (lf 128649974579240) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 792710508485935116) (lf 7449731143) (lf 7449731143)) (node (lf 15973728446) (lf 6125012669280108625942) (lf 15973728446) (lf 15973728446))) (node (node (lf 10182836931262867980292) (lf 102263910137914) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416622121) (lf 100061329932340) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133398212635) (lf 7969669054559328321544) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260711) (lf 936849887898239002) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 1053962166686400523) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115755) (lf 1116992771199696950) (lf 34638576115755) (lf 34638576115755)) (node (lf 13208400242012121219142) (lf 8781541966586139164680) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539277) (lf 828759099599880230) (lf 3539277) (lf 3539277))) (node (node (lf 12953329809) (lf 123155771883548) (lf 12953329809) (lf 12953329809)) (node (lf 106115557171361) (lf 9150620994035402981440) (lf 106115557171361) (lf 106115557171361)) (node (lf 24696963120) (lf 7305703363693911605260) (lf 24696963120) (lf 24696963120)) (node (lf 3375485) (lf 1044957172628963398) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p35698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca8a1c2ed06351b0e3e786c28d6b00d404780350d6a1fac3659143022545de1f381dca2eb032c0d5517380b243da8b8c4d909aa40c28b7c75f0d351a3e01a805b0d1e45428b6c6d50ec110be0208597085d45162079144a1ab435404750af85b642ba8b5c523206145a606b9164a2cf1d843b8c7fd0ee1459603082e70159458e37581e4a1af023c86b811488bb018c22e516180820ba4056515b8372015c8ad515f813202ac18b515d86861c028adc0e522b30d0c87b5157804e01ca8aac099063545462378035081e45428a9c03522a310cc211514f811e1ad434f804ca29b151425746bb8d76023a8a5c293062d452601a8114a28f02540538316a28b16cc2295143867a093a8a0c69f0f091a2e01a868a8d631ac4047513fa166091289dd13b011d1f8e40187e30c4144f601a825b00560122391c69f0e45437e05c825d05aa1c0285ec1ad012a029c1e283e506351c0601a90df0f5a1c041218013000e42f286fc0350d461b3c86f50d5a1aa091a89dc6b70e971f3c3a550bf811e42fc0f2513985260c4a89bd0d90dad430e00c808f21861a1a389c7ad0e251da63a787688d231a440475135842e08d2359c6b3011d44ce0648312a26343e40ee50cb842a432a897c035016201bc025912d8d3e1aaa895c0e5022509be1c0826ea1530104854511f814e447a894c05904dd449e13087070fe9449618183ee8e7b200c39e5123a1b21bba890c7cf0e21447e04a831aa23b034c18d511b8f121d3c357503d808640f288cc2e90635445e101854ea22b1fc43aa511385d2093a888c653221f19ac3f788031001443639787078fba1c1a854c2e921511e6640187988ea316ac2b9473b8e7620343a8910b86120fa284dd09b0e751fc63f987f08d731ae404750738c660c8c19b470b8e1641cc186469987d21a6439d510983fa1022883c323066944163188323070e1cec40687ed0ca5440e24480aca203085411a50ff829243fa87ac633064643d287fc13d09951c3604790c30e1943f63fd870aa1f708442bd82488dfb1fac37e50f98dde1a7e3f5869ea1df00e412e90eea1ef00dc04790d7023143d619a9093070d43ce406873aa1e318cc19a90a30ca543be01480488d531ff435450318c4219ac81887e0a1c7016401c821121c609c4876c6fb21d71ff438650d5a1aa1bf2874c1fd0819434601c90e28df306bc0bf808f00e21a4635887fb0d4d1a3e3b4808f0d221aea342c6f90e021a14347869b0ece43423b1c6b5011d1a2e04786b10d6a1a14345869b0ec64346868804ca1cf1fac3b150e58e021eb43b350e384220912870c40f09b6109a86fc049000a044a86ec063090602b286dd0d7011d434e869808ea1b31fac36550d78d9643563f586b4a1a71adc83281128e4f1a3c39350d18012108a363c7fb0d8d433e01b802b0172433602490ad811e42b434d50cb85ea01041a9824ea1931f3c36c50b9a1721be2863c1b7022543163fd86f88dab1ff436a475f8ff61d7a861c7fd0d65430637581dea17f42b4375417580be05d2366c6cd0f9e1bfa85ec113009242ee36390b98ff61a6a85bc7fd0d7d42c603090b0a0b7018c82d50b58d1e1c023e1c8030f8542ce380808f0d1e1ae2858c2f1051905e602f8178a15f0844121417981de05e2390c30d011e1c84856c7fb0d6142ae02082f52153085412747db8bfe1a5634a87da885b010c21647ff8ffe19aa39cc05f02f11a5e34b8738a127424c39d50a7843e088431750a582b6063a844d0890e75428e3f7872b90061caa349c7f10d261d541f444e18c7a107c27050a1897e132a84fc64706ea198284ed05f00491a6634c8750a1371a643a883eaa1330fac1a690978ea21cd64068734a12b07cc08581a4a12720343945061866e1cb633590610e594246190823f0695160e11f841f069618742c147e58fca18823cbc797101a1b7a847c6430cf542363ce87b10e85422e4068796a11320343f6508783fa153a3c5c80d0f1542161cf83a1065e0a2a371c6e321071fcc3965081844a0bcc145507f85e20a2283ec2ef051512c6278865c894f129c04c84b0a0f7086410b83a2a0f30e7c1d18061042e0bc414542af842e0abc144507787960e7a83ac06309161172839c7fb0e4141c61d483a2a0df025404c853c8e8f1fec3a3506d875a19ba835c4311af910a60218428a0d30024002800108e210c42698421022a419e3b290658f9e1b32215c42b0b2716242c9862ea0c7027c0528024a0c31fcc402505f8432086c317505d8086122c214505b891a117282cc4950159415e2439055839214f23d2c7fb0f49414e04980a1040d41463218660a09f150c826c487095d014601e80cf00a1412e01e8050a093034c201831aa08f018c2458456a07f018c81f5045890a410e021842aa08300f40688050a07f120c22b503d890a10a281dc66b07d220044018752a0730ec43375037875e19ba81ac51f0cca1124819c5050cd61e5c818c80d0ffd40be2e0902d85e60a32815c21d051140a633284490b75409e14f90258cd61c6c3ee8806a047199428f84490a1540861bb901f89ee198280ec0f702e51956318863b0ca9406e2608024a03318c432a86130669405e1838604a02b199c19383b70709404e10e82ef04ad40465f584e917b1403e5c184e916e14036183829e8ca318c4328500b893a30e221cc41f0871) (ReplayFast.packedGroup 6 0xc5a2cec4f90a7916662cc859d0c5d485e25f851aa42b0afc20052138c9619e2386c05905ba0e0438652118a8a129a907c2eb07ee4812200c4010cdd48360d0866e87e70fcc337520b857e01ea904c2eb01a60fec1895207841644f485c8242a40b035c18d520381a64792900c17f03b947fe23986b0a3fb00fc0e880aca3f70ff433751f9a25a01c28fbd09707d147d62f88678a1831b1c86051f383a20bac1fb835507c547c61768312a3df0bb418b5181807e46028f6c0d7095547ae175911ca3d30b7c3b151e789f2058a8f2c3fb0635478e0ea83e2a3c30fdc175831aa3bf0bac0ea917aa0b3075482c51dd8bb60b328edc0e70241464e0e8803f2325476635486eca3af0d941af862e8827104c3d0505985f241628eac4912085474e2ad85d4a283450425251d1a1f2077a8e7c491085147361918384a3970cf41f151c984ba471e0138048a38b060c08051c3866a1cac3a983e8a383163c82151bf822a1b3412451bd822a419400c51bb818e12aa8dcd0f30ffd46de35886bb0d361da40268009084103fe3e880fea36b045436386bca367136c08c51b18d6243028d7c53f095d46b683d8234a35743d43b15149a292077a8add15b07c546a600e8234a34f0a4c03d51a58422431487e824304ea0cf48d1c37d07c546861be815ea33f1a7c026519d8926410a8cdc17b0201461e877917d80521afa3aec75d0e51456e17c8678a2af02ac1f142c98eb219aa162c2c90cda0b128a9c23504361752160c0c70582068403e5149a1ea1bba310c78d0c414516037800704e1433e03790cf0d5544fe065807aa25f1afc02451058bb60b2a385c059052a083438550fb8d5643d63608100a1cb19ac3ac83ea85870b0c03d50e383761ac2870c0492176431a86fc7350e51435605d82d300560a5410682710e1e433e34f804886df196c2d6436786ce189c1b7506ba1ca108a35ac0410d691c2e169870a8d230154348480d807244fa405c03921a9202631d91048df302cc37c442b808610aa347c4770d1d1a1601d8684900f06c4867426f80b209ba402c05b2289200e170915a900300ec87d47fd88f243823fdc055225d1fce0d891868fd7010c8be47e9836245223f2c1b121bd1f8623891528fbb01548ab47d385b6438a3e8c66721e91f2e21b906a809b00d40264049806a0122025c0350095013e01a804e8b77198c2dd45bd8cc616f22dcc6630b7116de33185b68a1b199428645098cca1422282c6650a09057e02b815e848700e4121407380aa01ca138c05904e1058602b816082c7015c0b144238076108a037c05500dd114602d8450884300ec21044278076109a212c03b0849092601c8248848b00e412242478072091a08cc0370231045601b8114822f00dc08b4113806e044a227c05b089d01c602a807080eb015403a43398c660ce219bc633066d0cee319833a866b18cc19a427580b209d2229c05b08a5194e3188652870b199c1c2450b8cca142a283c6650a0d0e36333838c8717199c1c543898cce0e221c3c667070d195e318865684e7016413947c78fe61f923dcc7f30f711cde3f987368e0b1fcc38247b190061f823bbc8030eed1c5e40187168dc3200c37046898fd61a223c8c7eb0f211b063f586c08aaf1fec2ab46b18ff61ac2341c7fb0d051dbe3fd87ca8eb71fec3b747598eb61d623a2c75b0e891cce3ad87328e3f1d6c38f47098eb61c22374c75b0dd11e763d8879c8f1b1ec43c6477d8f621df23b6c7b10ed91b9e3d886e688271f7420947c18fba1f1a3ddc7dd0f751dee3ee877a8ed71f743b5475d901a1d723dac80d0f811d3e40687b48d1b1d3c34647cf8e9e1f4a3d7c74f0f5d1e563a787948f131d3c3c447ad8f5a1f4237bc7ad0ded1eae3e787aa8f271f3c3c946f18f9e1bc2343c7fd0d0d1bce3fe86f28cd7202c33547e7901219aa3f0c8010cd51ece403866a8f47201433546218fd218823d0c7e70c411d763f086208aaf1ecc2ab45258f421492346c7a30a49104e3ae841280331a3400c46898d120062343c68700311a0e3418018a26302e401a9130a3330e040dc82dd078142be01c90aea18f039401b90c6a31f06bc8c75197890a10ba889c0412225441e3199106a1030184840507d80c241f283fc06120fd0abe03082aea32b0354827445780c6115a03fc05d00fd01ee02e807a849f0104127445980c6116222dc06308b5095e020825684a7010412942518082094212ac04104a90a46030829085130184144428b80c20a2a146c061051940ae030902a851f0184147502f80c240ba090c03f024101e602e807880fb017403e501d80be40720b9c05f02e505c602f817082ef017c0bb50138082404a8c9c2f922051c2e38582708d7f1a743fe86bf020144c68988048a3230a4c11a518f80ae037c0be815ea31b1cbc38dc7dd0e3543be05d90eea2570b5c05f83e70619448e0dc912b22460772365c70f0fd61b2c895c1b900720d0c89550578a86415a36cc0570db1448686c87488db3058c13a91210db1462e06a84aa8e9b1eb43a647758e9e1dd2369c7fb0da542ce8598248a313015405a829b005e01ba8c3c0dd022546161b9831aa307017c0e7917aa3030714056517f823603e2386c70d04e940b6030902c8a07140c27f90308d6f12442d4408f8d6e023a8bec0d7090a02b28bdc0d722f3121c05646918d22)) (q (ReplayFast.packedGroup 6 0x21e4986930f1c764c5a724cdcd04d2392298bc835130209a46e6530f80c601848e94e3b80c6017c71d4e4980c6017c4c08e3b8a6614626e6c0611c7637340bf81831c91373671d805d00c2366c0be8dcca61b23d409e8021052608d404e824f00ba017c986882110a6238c0ad88d900da4c3c6dc53158cce4c4e318851f22214c4614992eea61b00841498235012204f447a809d062e018c0308409076a474c02e805f261a09a4420887712be3b3403688cf261f36ec12d8cc4a61b0c9c31d83850e7f1cfc985c7f10ca53b367668840a60f07f40d34f5383ea042c0d14f47889216da695c061045a233c7a083811e8e34ac12e8f5c9e833d4c74d83431e8139f622485048fa3245c98087d110f2211c0ad898711eb018c02f9216919f0174030805f1b723b5414b8ed690f30ebc02e805f03ea069a3e8c8f5260e21e4467822d0fa123d698388f5013a008402f930b049e21e473e822d119d4c2e1499309804208d2983c8a3260b17748364e7d9da60d0c73e53038bba0b32980c09b003e048297fc5270a0d161e2c3862ea5fb1ecc34a85fc9913199c030805f071632248dc52fb8fb61eca71dc05d00c2017c6de8ecb030e38ea97cc2cb25ef0274048831aa5d749742dc52e58f661a543004ecd82b62602726c6670f61373e33392e49b87373c6e146978c761a5a6e7d2eb1c9a060c6e74dc39b863b3271ec7331c791a5e1a686510d2e1fe297ac32320c144b6013804b225a1f7286fd0df06994bce02e805f03ee069a978c2fb0c014bbe04e8091062d4bb634a87b29c7b1fe43294dc39c7a061c6e152eb82fa05fc6d052e985de087412850bba176044a973c2e925bd4b9613487ff21e60e12971c223044a18ba970c05905a61ae296fc21504a14b7689f83b100f1459e23b840f084e459c22944ad81ae12b296dc03904161a0a96cc0d308060c4a96bc47b081e15ec21352d581ca435a969c05b08f21ac2968c0c9055601ea967c1cd259b0e640b852cb81a64b260e380aca58f100c18a52c581a64b0e0e480aca5830b9c18b52bf890a12aa95ec2e7054e4aee10b8288a5733ca47dd8fd7038e0bac1fd83e2a56f383c0168e66a0330fac3a987550e561fc480c52b5860e40ea923d2470b714ace2ff92b18d2a1fd2913d22708414abe22b85d6a55b03540638da6a557009c954c46100e14a9e280844ea54b06dc072815ea547150c25452a1817a11bc86b529f80c20bc4056529d85ea093a94dc0dd01ca364a94cc0f50e714a5e343869ca1af00dc86b513781ba060c0db815f226e045294ac297042244a2949c64d0c5d4a46169820d052a09c2947c09920954a360e5928b81de0482944c48b2085436e0d890db022d4a1e0e6839905e20f8a942c39920fd4a0e1da826707394a0615f831d819201ea18ac31d012e0c5293fd0830ea949f61e48329073949ee93d840ca4e7080c939527ba3be153a93cc0e902e10abe17982aea4ef13c4850527586f21982939c54f0a9610348ef8406a4e31774337526f8c661eca936c7b30d2a1812935c7170fad49a619087330669499e02a805924c149963ff87b50b75498e3d987c10b79497e3da8714a49b1cfc841907293370a0483849978ab6173a4c5c1fd080d25f60b68516925b157401248c3897e145244dc16d10e712fc28b483b90761e7c3a2879b0e36230c2ee88731135230e02b805500b219bc461889b05420c1c926892c9187015c02c83a9118521ce41d879b0e36015402c82a1060a21ca4b8c05b00b216ea4adc63912931944486d11507d507b60fd81ed015923ae08584ca9077262c4b8805700b2252492f897d12b6148c41d84bf0a2e05b448688eb1292262c4b8899724be25f44ad84bf0a2a148c41d873f0e821fc438d9263133619bc2df8678933718d432186531335498e02a8059075e0ec4496889b24c30c1c150525f8a3e256a4b8c05700b6149c299897d12e231ee25a850c932f265c63d895aa4b70ea43374c7b9316015c02c851f0a4625f441d8533097e145428b816d121a31ec475c38907160ed4193867d0c9623aa63dc98b00b6016439f87410fe21f042dd85bd0bbe183c33c925f0c86139c328899a9293496c4be8c7b0c6a190c4cd86530fde1ddc4a4895aa4bf151c2a58483231549763e087b29293016c02a8467093a252263dc98b0a6612fc28b851500ae015402c867d0cf20ed40e682f9091e17e42e385bf0b9618bc337839701ea24340b886670712067c3a28c7b0cd5496e02b805b0a1612d44b85259876a0faa92bc2810ba14956335860d0ca1494e3ff832321e60e2a928c3a70cdd493e140839ca49b0e9c461c90d1186492e191838aa493085c14552478fe21f12922d10f0ca1490e33a839ea483123c2fc523f8ef61b9291ec0390ece439c85a923b8ec6003c122523980b611ec358523780ba031c05647a18b021eec3d051d983ba4764037523587020f1a919c42322de0132918c1c901aa45e2833c03709b61ff48338118a45f061c037522d85ae0f9c1e0522b8abe173a914c2d707ce1ae43a683c0a44f45bc0255225891217e2911c1cb01de05c2910c5112039487e03791d903bd43560de83430225040e12e90d505b6084401490ef01ba1a6c34e90c521fa42dc857827506861f4408151d38bb2474a90ec17102ea03dc28a51458d5243ac8a2521b862e02ac255521981ae) (q (ReplayFast.packedGroup 6 0x4d9601f803d1a05197e321865ea6b70eac9ad484f89ea213a7d3c64706ea197a761c6430cb9213e7d3884f20a2190c1bc83770cba21ac021804126ca4d9c2198ec31f414d9e020803d1d86350a9b2c0a301260104761891906360c247c34fa79f4e21aa9b0c37920a13e9e7d386618c8e0ddc33051c38642470a7d3cfa726c2213a9b1c30907dd4d86021803d1d861f2c46b823f128e19149a74e9989a63a629afc043008200f469f90059e92097c7c04fa7909e250c7c2c043008200f421884371a7d213e27a8ff90c863f4432e8377109e21ac7618fa69e97010401e8d411e96097c7c24fa78146024c0218041007a4d246a08f9f063610d47c2830912311d763ae83349d8716ac7d3484f9ff20ddc76184f51fa2213a7f8c25904b6356a438c043007e3b047fb83430af63fc433b9004909f190c32e80a50146024c0218041007e00f418d84af1b0a3b047d28ff71f9e097442783431fe219dc802857b10e14d761da83709f4f239411f89889d8713d47d38ec31a013f461bc8ff89a03010c01f803d1b1634042698d7a9f4f3fe402086430cfa3f447d3920f1f1221841bc8309123d3f464308ff926ba0de4051809304ba0c6c9a48fd0a6bb00f49a48d869ff313d48284ec3807e010c0528093095e40047618ff9086a134c49b4d5f84b2357a9adc16d03494d66051809306354d5e1538312a6ab0f2c1d38408a6a7010401f83d906520dc29a8c25d04b63d6a9a7c04300824d362ac85a6a697010c01e8d6304ba3eea438c5ab10e14d260528093095d4d1e3508765086610849a2c009009548b60d9922ca6870b5440653418d0a091284cc1b70372426299fc6290c5a089a99ec0f501d6069299dc3a9073d4ce6105933785c609128cfc4a5233e1e1299ad06320854cce2af85d6a6630bbc1568316a65f192c33d532d85b202d43b1532b8a221ce2994d0a7049d4c9e03e9325875619ba991c50102c54c860db80e502314c7e01b81bf0d714c7616d8248a63703cc090531789f205ec1be815b02ea344a98ac0c520954c464868656a61b067493c5309815a07b406593078762069c0d580e90e714c0624785c708b149f60f6854ca21340a480fc7c10f353ee61d3927c9f6b00fc01e820302993d4e0208251004202b2766c5070f2f1e5c0c84ea98c9219e2742c64b079e19f2740c6130ca536fe33691089943071c94f42af8ab6474c15785ce84f7156c13d85d0991b1ecc3bd846a921717842a985b6920f13cc85048d3a60a1cfa45ac6331169220e7bd8f910b663e6a39fc73f1b7e245c3e888d30c764c0444183b50ca6241c31d863100c2017c3f787ed0e6a1ec433286190cc632846438c8d06960b6c10881b701ca1b62441c73f0fa2234c4419301013a02440108e8110ad241e48588e9104a14844834e81860a093c18b8ea91efe0d0c7dc490791ea241a6e0cfb51c1e0a5c7e04dbf8e7e36fc485487f8f16138a39fc7d110fe211c39f4dbf8fa2211e321901e8e7f21fc474873f0fa2228c423805d00be259403688f51b7e261a43fc73f10fe26526dfc15b1b8134ae31f85532061238e1da867a91b30a6c6f648a7893a17f244bc06300be146243fc6430fa221e627a866090430084127473f8fa21cfc43c887f104223d4471815b00ba017c6e0806d11b121fe98087d10e7e21e431d88f5114e21fc4bd88f5117a373431886670cd61ec439987ef20e6194407d84e70406053a43fc631013a008402f852102b60c9c3338e850cd61d141c38343049e3b8240bc53d0cfd1cfe3e8809d00ba008402f88f5112e093c40b887f064e18ec980805f02b63a1477083430e7d206e3f7872b20e5205e7a9881a8fa30de43e888171a564c1443f8879103618ec33388f51b7e225a724c3371bdf1ccc3fc86509bbf177c33d4dd78fde194a6e6c5230a42254a165c05d00c217741654d2b86f21f444698d2b104a18ec47a89070cca36fe29091109b630c8419b4d2b91d2242a455c05d00be06a240bc3790fa2205c45588d292bf017402f810b035123a61d7805d00be4c1a455c8570c7622ac434c22d10bf0c8487848539c8a05fc6cb484188821114861473f8e7e0e1a40bd30106f21f4443c866700c60184434840307f2050c40b885304d22102429c09d0042093c030805f1d023b7c7738eeb1a120d0c429481790f2080c40b485384ba214a420d1d311e6210431d806300c2474c4af85232221205e1fc8403013a0084127806300c2205c474885f23a634aa45ac72d220d217e1498021046a01740308f4110be01b46ef8db1068637ba434c87910d222d441c815b11ea25ea695c26911ea3b32644c7ef119f1cac88348b5852600846449311116a08d44674c89813a0a4c048805d00c2017c6de93091daa0a6c18b8ee6916b017402f8299052a36fa40bc293004208d404e824f00ba01844108817103e08b44678f410702375c14b8f5c90d30de43e8887910d22084453c817103e18ec1168e3d220d21a66e683fd26020de43e8806300c2229c43491d31c9121a61498021046a0ff41f8809d049e04f447a88e310d234ac45e48a78526008411a806300c214840ad88cf23a6199c45a9319114d22d6191822d10ee09a4644485f90be08b445a4dcd86f21f4443c8667261a4c5c98a8dcd0a4209a498788f3263318ec888c63122214c56410863b262a20b298bc3790fa2) (ReplayFast.packedGroup 6 0x5cc0cc814c887700f402180fb05820e4c667809300f200f4021803f19f603740db81150d9242dc1c98ccf09ce03ec0bd8101006234b40a68093058648321c9c03d008600fc67d80dd072634440db91b507fd0e4e016803d008600fc67d80dd008234fc05180a1003605cc39c817b02021af436086c70d56435408a8d6f010206c41cc806f1a3a352c149829725b23552160c4e721410686109803d008600fc67d8d6301f610ec6338d770eda35e43e584d109d235ec2a78cd9072635bc0d08d11214239820d0c03d008600fc67d80dd008234fc86a86c9216e068487582e101260ffc66782c100fa0ad469682931a96082c13743ff805a47120d0c03d008600fc67d80dd02f60684080802d199d0e4e1c983ff007a010c01f8cfb01ba028c05080330336344402b8ce507c60cf429992d50cee35fc42184750342434c05b8cce90870ddc4c1884302b6244a672c66d007a010c01f8cfb01ba024c1be83a9264e333c0168183254a040436086d68337028400d819a872700f4021803f19f6028400d81bd036e35bc688819b83360e4c0b84cd98ad619ba3b6c4f30875137601e803f029910ee01e8043007e33ec66c8d7909ea00f4021803f19f633643b684dd087626423b6c043007a00fc67d8cd9109e264431c843b8ca21db421d4cd989a213a44278990902b0d0c3f244d7853601ca1fec5452691084e1fe80a501262054264821309ae10cc73b84f30951135e01e84c919d9084e1fe84c9102a084c0528093007e00f42b784f30952135c9c28cd889af010401f84331c6a396c72a84db09ad33869bd8cdda3f64d6240acce107fa084c021938b271e39ac021803d19ca39c472e8473007e38cc0208e59028e393c66e856f102a394c12d88069cbb01040218e5905aa0b8472e8e6907ee4d629c7c4c907f94e2e1fe8ff789e64d22730c0a100361ce4725c3ab02e5338667083fd014a024c2648e61229a392a730c03f007a075c0a54ce187fa010c01e84c919c239842198e6289af096c43043fd8426149c1fe8c671ace135c7fb9391271e151c9c5538fa722149c267938ea723010c01e8527007e35e467d84d1271f4e5c4b64ff79ace010c01f93911cde3fdc21b8ebb1f8e13449c74ff7808631a47378527007e3fdc7e48ebd08e6097416a856f19c64e5c09c8f37102a201a9cbc1390a914e46020803f086a10cc7d28ec127223f3a9cac65321460cda9c9c0bb04ba0b5435890d70d360014024539189b64e3e12e8860a71b134443044d78086135c9c68e6d086e39aa9c6c4351fcb10cc73944d7808600f426b8ce487fb084c9c68fe51ace0ff49ac4fe58cda149c05280a3012612bc2a5840124093f7e6338d678086359c7ef843508663f927efcfdf086e3f729c1c03d09be4e0c2188d88a71b4dec33744df886a137a9c5c03f007a33fc9c2c4db12d94e0e01e8d8c89bf10cc801443d84222032109c213087a137c9c2938b18ce10d421993831fc94e2e109843d09be4e140218c67271610dc9c18fdca717010c9c18fdea1a30b6c868538984b6481a9c3c2fb04ba4d7a9c2c4df087a084c6338d67270704e42a74d67808600f46b18d67086235929c0c3a902e14dfe1fe9204a6eb0eb41675367836207929a9ce3d1b61474614b829b1a4946be2f5867aa1670a646a44f2d8146024c18b4e798c964d4a6f7cdef20e539d679684331e51337e8e8913c887b10f426fc4c9042510f666f884f1322010c020843d086610d473a898926ea25b431c86510fea1a542b286490b52177c2fe443d99be213c4c8803f007a39e467f896d09be19443fa876b087a3e1624e89549ceb107c4b64cdf8426010c01e8cdf093213247378e791ce9337e10980a5012612bc66f4e7b8c260cda73cc84f1cf2264266fc043008200f47cf8d770992337a73cc4e912d939d66bc8cdf98d215bc66f8ce29cdf010c0208fa11f0a3e7a671cf73086e3dc2634cffb086e3ff2109c043008200f41098e5919ca39c4634856f19be394a634c213008631a47358cdd808600f4672843709e639b2634c03d0086084c737803f19ba4d22109c0a50126084c219843518d239e473b91af1cf531a61098c692692338a675c25d10d5338e2198ce30ade3952671c0411cb6337e12d886a98d3084c21a843318d2337c2798e7299bf00fc01e8cdd8a7e150c0a64c699cea319e05280930955135e674843119cd084e01e8ceb007e3364670821319ba051c674843109a6339c2a1896c842700f401f81d7029a13cc273803f007a33640d88c690082337c6758c67014a02840218033109e20544b6853d1322107c26b84df083612fc4c486492692339c9b380c10ca21fbc2b2862f0b520c7c33b87e319c6084c170834321654df63b290e720ca1d8c00681149abf15642b947f79abe351a3b6c76d0fed4dee05180930bba0c5a37cc0570df14de63b886faa6ef0b848ae5375814a024c21a84af20054dce395833aa6e33fac767c4351fc537166e28ecf030637426e2c18702fa37129b7c6c702254db640786b0a5ab0104021803d1a7e0b8c1708d7f0cee35ba6a2c40f089d34d60db92d49a0b1fbc3958334998f010401e8d451a6a09646ae481b9036195a662ccc519ba330c0bf8cda998b331466381831a0933160c3817d19894dae87d80709027204c86b5369807a35aa9b3c03d19d948ce00b80072465)))) (q (q (ReplayFast.packedGroup 6 0x40c1ff803d1b0a084c06e84710896127c07d836d0142024c10386f71086075c0208d430066434c0df884f124e264467088bf10d6356c12c90189087010401e8d4301460b54408d0491ab5127e24f895486db00f40208d43076a0db237bc05500ae33540cc8d148897010401e8d430066100c1fc8d5b1ae20b540618343037a434c1b9881087ff040c10980a5012612bc06e80a1012600f400d85431b1606fc23e84db07da1b440fb87af105e14a427c81731a2a060c03c8cd486db0d0c020803f09962394312862d06e1066e109803d03364da41b680310ade34a21b6c03d0336084c01f8cf901ba112c6b38d65020611c41b681bf09b60ffc6a886f70d9242dc676803d007e33e406e80411a7a0284049810102f613cc10383fb06ce35841a188da87ff00f401f8cf9008234f416a80c310250db6676819b007a040c22593691ace010469e8043007e35a42a083ff11ca0d9c33b86751ada0db42bd862b0b5226221ffc03d1ad200fc67c80411a7a010c1a183ff1ac11bde676819b007a040c22593691ace084c01f8cf901ba010469e804321aa35841f68d690a820ffe33b86751ada15ec4c485650b51066e0cd80b9017602c4081843307fe3efc6fe8c831e490ffe05280930956010c0818433033602c470480b907fe39d2362c09300f635dc14986c50dee08c21ffc0a301260c6c90a83168337040c21980410336319c7c98fe9227a210a0cdc10308660294049804303364dc47f4914d19d9066e34d86c70d3a040c2198213007e33b42258d671d6e03740cd854107da3f9a0cdc213020610cc01f8eb701ba42dc01480a1003635dc2b58e0902020ffc0bd905303363bfa421c56f1ed9112e67680a5012645347ef4413807e05421f6c1bf0343136c08a41038086210c0818fe2833749440b841039306010c42181a100823e3c08183fd1fba02f40cd869b227a15bc7b5419b90860684109803f00863ad406e810313060ff47ee80bd07da15047f081bf08e632141da81d701261b1c3698113067a104c7dd92b907f60df4225866f03360eac1d48efd00fa4a940c18e048827010c0208f8f0066097416a936c87db068442180430426040c01f8eb513060ff47ee80bd00823e3c01983ed1fc206fc2398ce31f76104c16a90ef26da1a6a671c8430342084c01f80431d6a0374081898307fa3f7405e83ed1fc206fc2398c850146024c8f24c85807e010c75a80411f1e00cc1b38fd705c20d0c40890d287db210c0218103007e3ad44c184e700823e3c293884f132232141f683b506860d9c47243ed80863eec0eb8fd707f6249c1f691150cad32160d08043108601046758f8e9307084c01f8843007a03ec0a84843820606840528093008600fc1e08843190a3f2475584371f8e3f3425485430ade3f2c4c1938c990b210c0818213034200a464280dd19c6320c73790ef1aff1a7485b8d778126466c03c4ce3990a02ec07d80a50126010c020803319c631a46bd8fa31fea0b54877869b254635dc7ff4d7ba14240fa671c0290086319c737825d21de1a74379856f19c635ec70c84371c3535ee105829b046135de0df92d2990b010c01f8ebd086e319c75d4c83814a46ea421c14702051b0614d806e896f0c1c1f7444b8146024c2ee83188783100c9ac4349837a4dda081c1a10426010c0818f2906923c9c1e082bf9e5a0afc66e43c1808600fc74980dd00823c6c0148dd101620f0422586ab00de0a4c8d48f150d7e44f2225c3c1008600fc74980dd005243d21e0c0431ba202c401f8e9301ba010478d80a30142024c00d817b1b8a05c41be84b71e6606f4170834321aa4574367825b0e9a3c541e083e506260a4c153844b1e4512de00d80a102e20df4051809300860fdc9678f232272112e02080431e36084416d80b122521c3c34f913d1e2a15bc79c43498426010c01f81031d2603740208f1b0342028400d90ef05aa1a6c87e86c721aa3ccc1a4817b089637446e292cf02e23c8c1be92948897084c0d08103069205ec6bf4349808600fc74980dd0082461c78d4103842606840148043008200fc42181030692112c04481b103663ad47528ebb1d5610dc877825d1d7a3afc34d869d0cb6431485b810100260384121869709e62642225c1a1042602e40148043008200fc0ef86ef0d3e1b0425b90ef08963a9225bc043007e3aac225c0dd0201104e021804126963e3a1a4cce119d90d0606e917c8207084c0c3817b0086024c01f810300f236ca081c17b0426061c02180930082040c03c8de2820706c410980dd02f6006c0d08d7702fa061c05c8029008600cc6bf8c85190638146708dff1af643bc12e87e522ba1a6c34e83490682384436392cf0fd237c402c81030eda1ac425b844b0aaa104a6bfc09300f135ee021801b05aa0b8416d8fc3259e3eba6bbc17b0086024c03c8dc49adf13cc2a74ced842603ec01f803d0295339605080930036067c9c0807c908702940498843095d260e9c3804326be244e12d8f5e9087084c07d803f007a13cc0a643938146024c8fd83128343010c01e82131ac606841c98d1d1086319c6bb4843807a010c01f8cfb0362037408a90d90dde024c06081df02f6061c03c8cce8877061c21d476d80b20844343443b816601c21c9c043007a0e4c0a38d78872700f4021803f09ce03ec050801b05820e4c667843b1a22) (ReplayFast.packedGroup 6 0x242c2de85df1076186c75485270bba40d46bbc8950a6622626b8c5ab239e168a6b6c215049d35a6331863324b9359e331863300b60164932805b00aa016481282a10bf61ecc3bd846691fb18cc02d805500b217642ee895d111a198c92e85bb121616f42ef883b0c3a192433d88fd1acb409415048fd876a0c1c48e8dcf11f93406194836891fb0f2c47e47b58f6a2132671c4990a9d1ed63da830519c5231e33192648f6b231c68087b51075340668087c30fae17842ff47b58f6a338e2ee887a8f6b338c46687b51ac316ac32f4d0199c6233402d890b107616ac2ee865f0f6a21ea463c5d9118d338e2ec88c719c61f143f886530c7222da671c05b00aa01642de860f0bba194c680887a8f6b016c02a805919c6233415087190e2a1fc43da86530c1e16f2680c7ef19f31c5c1504ced879619ea675c3cf265d33961da932e99c7016c02a805906f222b41508ce30e2a1c6c3da875712160fa441d83b50c8a19ea671c05b00aa01642ef85dd10f60a8438a87b50b76231c2e085bf062a3ec2670c2e904a9331e21b84351f5241147d14c85842a094a641c45723a531a62ad85d90ae5264630292b10cad26268ed81549307032c03e4973852a44aa4b6c48f05e6172c2fc4955a4664d02493c2112639247e32685590b45244e067831a8f970e8c153907889bf137c6c487cb1b19137e26f8c68905f009c41748e581ee4caa46dc20b05c2090a45fc1cf24f121c629090a490d718bc2b0802490c3163c8ce4843843a41f2417c0b1219d204e0e6835525152046802825d12251fce2c882548def484c1f146c585020b1a360c1f5075e101a26ec6230c52429c254c2e904a1084e02b80e5036e430a0cdc3212061040e2bd93368067066c0198103007e084c21a843318ce3b02109c03f007a33fc2188c6719f9066e01f803d0066066c08184f3042612a40a38cf08953029404984af086600fc0a38e94842713cc019819b0206084c26e80b9086600a401f80a5012601042548ea71d8a15bc6708e9f1d5e096c105913d0d3a1aa4379849f0462469c6db44dd807a00cc01f84f30336338426e8cf68d7b443c32b44dda6ca00f401f804119ea15bc679825910d5127e0c386c0882f1a6c0244341833201e2160c51708b90afe37d8244848314cc2a6423b82f601e2019c2c109e6084c081819b058208ec20b8f85028e0374020803d00660afc02a802d1fee36046a08d1f08ee103c0d88187016604041a086bd0d8e1a0c12087f2857f3fdc15f44198a7e167215fc147007a347c6698419057e356220cc03d1b0211dc02d80411a82037416a83c109b6361c27980a50142024c29e84c50a3601ec6729270882f08ec160819b028e084c06e810301f602940498041007a3fdc22b84f31f0a350468f81b1082e356420c82d5017e334c03d8079076206942898d8708fa136c4094417814a11642ec8416883300b427c80dd1a3e06c40c381010d7a1b1c36983ed02c2361c2898d12882f33740cd43ff8a2605ca1e0c1b1017e435a1c9d1290e264b821b6c33d250d0d0606e91aa8593061c05991d8847708ec7fb82c08477040c219821300520b040cd814700820db405c823b05923ea41c9804919c215bc7a542c9817210cc01982c906820e4c89e83c0872700a406e8d7e868300cc1648433012615bc1618fd305760e4a164c1b101720374877825d05aa1a6c34f86c7218a1fa420f841b247508ee21982c9047615bc715423b8866010411d856f1f5108ee0c38055017200a4019801d0682012411d86c90d524644037423b836202e401480dd0fe61fa411d8239082e106c86142c981ba0b2405c84330082379c6ed825b227a1a6c36390c507da1fa486a8e29083e385499c86771c590b2605c8433005203740c382c9225e33847a542c9817210cc01480dd00660b241a090ef078333847b14341830e0d02164c05505910db6219802901ba01040198f1f1e7a0db46ea8055016215bc78b82c984160b2489e8417252d0db61b6856f1e2d0db60208f1f0052096c10586c48593082c12d8055016244f434d86c7218a4b6c08a841901120912160c21301ba040c07d8041058210d421982c918ce4e0c7d28fb526b23f3c05d90ef04ba0b5434d86c7218a15bc7bb9207041609141f6887120010b260528093095e040c1608433086a084c07d80a5014225b426d9001214214f2160c10306da134c4b6810306da10c4164821309a603ec16080fb0142024c01f803d0036259c0a681f7105e05cc98b8d13226e01e466942c984260db408184d301f60f040eb93490a863ed40fb891f105e0ffc4b982c10996259c31286650a420b241f5844b876a19f2164c63105910ffe26980dd01f6028c327886109da132c3c786250d8e19741f692050ade331a1e0c0fb09b90db610980fb007e00f40a6819b0206084c01e83ff1b0a11c4421844b0782127c0de836d1ae1127e06e803d0066044c86986c900aa000c85b8d7719a90f0601e80a3018620421b6c03d07fe36141e0836c889700f41ff8d8506da01046a183431ae20f062a386770782112c6ad43c18782066a225c03d0bf6363a1b6c19b02060ffc421821301ba00f46c28471089603ec05280a30142024c019820702f61bdc1b68d71093e22fc19e83e306fa236c04790d72192136c68092a520aa05b468a48db917e04444b648bf8336)) (q (ReplayFast.packedGroup 6 0x495296ac6570fe23adc30c87a2a5970c1c1f452b985ce0a2a951d207156e4ad45b452978c66315c57b8bfd22ba199495a5085879642141d0929585e619ea945c6390c762e0a87ac32907b2192c87a8370a4d30e746bf862ea4cb02fc8a45263879619f292ec6631716481c5bd92598ffe422c81152458c66184c19092072489494e61b8c55183e312428f8665244148fe197855d0c5d48ee319915d187248d461041f983f2102291ac7b308921dec917c49d08c9488631c84e91e65487e31284c50cb9414e1e49052a42b08b419a52138b4e1694905c4930851481e5c5851f16f5479682f8234a3b30eac38c875507d20fbc1da81d7073a06ac13380650541471619483d9073d46ee13391b586520f641ce51ab845a3f728d4c63b1e65469e3a983eea33f177c2ff519b8c6e18ec5cc486b8c9221aa8c8c025065e21aa802c48f1fcd394e1d38e5320093986730860d0c3239228c3c7170fdd45fe1da8692a2fb12d4282515d98ae147c61c51378c9a44be2b0862ea22b2cd428f8b44a1eb210c1ce50d58c52189486a50ef939e14845a24e618c62398286dcbe50a3e2fca86ac24d0b51433e3189244a14b03ec0c94e619e661e8c3098e60a12713a459e50819452148c61c507d97ca148c4fa50798a4626c283bcb350a46273a833c3032075414e1b98d008d271a4c329503186520e92815c7330c260cd280ccda309b636aa802c3cb1b65400620f84e90ca21fd43dd857e9fff075c92c4ff7847e107c7c04d059a0a19527fac8431a013f9e32186789fc318dc3294fdf8406152a7eec321066925361d5894c9faf01b42344fcda4d219aa7e5c3a706520f241cf4fc38c4a145a6f1c06d1bc53ede17d82c69f6b120c2a34fa3898605bc28b4f858c4e362a7a5c48308b13cf61ec8f398c9619f2799c633248936ce6d9867c928700cc4a14d0586423412796c4bf08b93c9e30e85bc9e4b041c8bf4f2389d2312278bc03312a1246601989189e2b42341c54f0f80461ce2786c0fb066d3bfe1da834a9d9b07a40564dd78cc6154c31b87e31bad3b1632485590b513b0684991cc9cb7199c31992f498ef31dc304860b0b7a407c2854c778ffe396c8458c769d7f19242d44ebd839603bc0b94eb79a0a195a729c3cb1ca539ee3d887a30fde420c73d86529d6b16ac2ac8eb49a37196c68d4eb58c8a168a757d27f07dd3a9e88a86529d4b070c2044e9f9312054a73ad24b2126441a738c41f0afd39be21485a89cd30434271490d921a1952730d083066d397601b90da9cb7198c93148af806622ba72cc6e3067520a601988289cab087417782909ca719fc33e864912d9393e321867c840f070c1034e338cce494a716c5211d9938ae05e919e9c5302cc90f470d83721c32404c6671011127e05f849e9c2b02f49a34e1180aa4cb2702c1bf20cd37fe16e92348d1f02f434746c58bb61b1226bc02f09ad1db601c876c855f19b41574dfb83764c8a6fac0d7257d37c617592ca9bd700b4917426f85ba09ba402c4771009200616f88008ffb00ec3fe47fb804e1fea3f9c2e90fe5379e0e783fe887700b421d427b8bb609ea43cc37910f1374606592dc9b6f032c90547dd81621f726c5c3a720ed265e2ec899691cb073c47244dd8b1613726c4c1cf244135fe2e490809aef0bbc8154d678a46255a645c57b12a931de30d850a931b05b428c494d82da23f628b862d074520fe02b805924951dfe24a82f30159119e2338d2f04ba3d82233c25904b6355a18cc7b5063217646b3805700b6149c3bf84670a12362a233cd6711fa015c02d80550f361e7c3bd86e908ce263424c894d0a9e075c0fe8d888eff18cc6db883f0bb61dfc33587e70e3e499c6bb477f9ace23f46db883f0bb6263402d80550cca11a43bf871f24ce35fa41fcc771ace20fc64586651b17362c4bf4c8b9ace23f4319805700b6015433587b30dd21dec0c8846703ae263424c894d0a9d31de6b388fd0c66016c02a8dd11bc6176c02b805500b21994333897f121e05b464582b718ed37466db8d670bb22274933871b1b1637426f1c7b31bab1dec2344db79ace17644974d8b8a66263218cc7b51b16378c18c8d6711fa016c02a8dd50ef636da6eac4671baa26326f1c5d91ace20fc4c688fd00ae016c02a894d0a8e152c24c81d708ce48fc0c843199136359c4c683191ace263447e863300b601544bf86650f661dec2338dd5893225342a3431980ae016c02a80591baa12642a683190b7e17046f981991ddd0c666ea84990a9a07ec2ed866d00aa016433c867f0c4e0f6c18c8de70746378c6fd85fb1bd5379e02b805b0732171478785fb1de937562ed805700b601546ea86790cfe189c3118de7073217146e3913f1e19379e336805500b2175c1d18de31bea120c9574de38bb6066489f854c9bab176c02d805500b216fc2e08fb7227e37ca6e8c63312fe19943d94d8b8f6a359c6c5898c9b8b18cc33387b29b6f18cc3d986670bb2243a6d9c6270739363e17d84089b171ed46b388fd00ae016c02a894d0a8e152c24c81d703fa119c3bf86e90bb236260c8883e9b0f17742ec889c929b139c6b388fd09e217644a647798ef219424a6c05b00aa25344d0849d08ce195c3bcc7f10ef126362ec898c9aef149c02b805b0f3a14246bb4d7f8a6622526b4c1fd0a99359e47e8d670c66016c02c8d690b76) (q (ReplayFast.packedGroup 6 0x73439c53e5804608d29f1c0dd02294f2e9e58aaea7c316cc13853df8bbe17429eec2f504a134d626d8d34a7b73a5c93f9106a0c7130c0b5865f0a2a145c22c816b20c54f669de810907564f5e0b480f9025e06929eac64d1f3a18ba9a8c029009535466a88d2926a23d129e9c3231b9d4f461168260a79f08b488353cd81e618ba9e5cb1104d22d5a9e4c55b0baa44d42b94f9d86563e729e1c1d302a53f161918dd78c62375a6a8d3c31aa13e7619680249ae73f146b9825d1f394f1e019885aa78b0bdc128539380724e4a9e1c25f04b234f29e0cd6b1f824efe12e8f98a77b406c0128109099506a60d581a903d21ce29ddc62d06d138ce3198e328873127421c4d519efe4d446a853b981d603b431753b78b5619142d353b58996051c0d54ecd83e63b329d9c37706d14ec6191832116b94ebe108870ca75b127493653ab953608fc630530783da02b403b9306a6e74dcc3eb53a9876e470a47ec3b10ab6176c14085d1275205b447e867707414ea62ad85db05024e9e2e885d5091e115a9d2c5db20714e8e18492faa7432c841848a4ca73f176c836539d85da19ea9cdc639126d4e661f781d70a9d4e5e14d882ea7230f6499752758a6625f2738c5e11ce1487e90f87fe87bb13dc93a416587560f740b2839ea52b0f6c94a839ca03f407c811538f8c76194a92cc6630a3e49629c6c16d073d21fe43f87eca71718e431d8b80a70f1c5c3a95385a23612921c9c2d307254e0e90f8728a70312fc9af5265a4ca17fa3aec3210eb94dee542851f15214dc6727932d0a794db62488fe68f8f0c8432087c6a6d3055c0d2487990f218949af5365861217fa9afc10b09ea132a9a5c3071ac94b969728604a69319943318aeea68f0c1c95a919f8f620ed43eb919f211d4d062a9863f0bc24cde11f8580a65b423c24a8e4ea657123429e5327a03e16da90bc16d242d4c8e2248464a62f0c1430152f585ee4ca274ac6391d294b9634a87569ae315646b852a381560bcc40b52a18612264294bc4950a794a4e324867aa4cb177c1da908ea4bb0c245625253a5621812923c307060a29b2922c3050bfd48ee1828990a46b0c1c97d5221860e4b9290fd08b0a0d476633286631861213e293884ea2bb0c2451a50f58bbe3f9a86dc3070bfd1f563a787d4946f436c5668309146d436e183830514dd42161e59084a00b123422c4ff585ee093a7c1c32120c1057e10b92b88033037c0af90c900313d9e332866318a93c862ac92929e3f0c1c3494f1da48e194a78dc305053d3ab6190863b06953a5e18183e89d2b154c2f090009d2733c41ce4283803a089c14180ac87770eac1dd866f168b15ac3bcc4f51d850eee45583bb168a2cf459a8b4f222a2d4459484490c7213a424e877908c93a4622e8e49891a4012695c5530bc216e268cc6650cc62d2257fc63b0c722bfa66fc3051491243631886bc87770eec455c4bf113605b432fc53908b2146a27ec39f0742018467844fb80be01841d043bb8776042c27d83ab079607d40d5831d081113ee31990db25ba2fec5f98be5246a2f621ddc3ab0776190c337856b0cbe3b0c90f84c9247e051c68c43bb8776149c1d5810b115618cc4a1925319e2198c97a815702ca14f404c8495092201ec0d58e911ece0e7413388431d8a3a4c94584fb09ce403c26583210966337c3298af30fe234aa27dd28b0cc618cc72484fb121a195427e87ef0b7a1e642f0861b0a1a314a749d23b18ad13f62d883210cc618cc32a8f330fde1f8c2f084fd18a53a461ec864b21ea0e740968ff49a570c1c8ec4d19875622ac0d581a500f605a4049802487770eac08588ab0c66250c9298f3d1ece33c41cf839d02ae05940b4928d04ce009414183bb09963e242598625015a497434083210bbe17d44868cdf18c2311c2748c1c99bf198c6eb915d1a552436331863309f616e43078cde87770eac08588ab128633c41cf8169004a0e74929866302f6139c262890d1c924b8c1dd8321262d33c6197833100490eee31992530cc6392427d894308b6129c1d5839f073a017c0b28169251a099c421802510d64b8c1418217085a18d41dd81f3015a125c2ef85b919bf154c6308c53186a147c79944fb8f8a1f043f887b30caa45721ddc3bb077a129c0bd81ab00f603240628099015e17e427d8cdf1a323c8266fc34319be3a547498cf10866307268ccf1f1a323c6c7488f1d09b6037402d92a099bf0d0c749857b1d2d13ee1f38cdf09f63ab41a18f829c932e5c903928b1e6524361f28633252e4a2c32892a3248a1fbc3fc8697121a3924395875901ba06c47ee83e9006249927b3c3ab07ca494c3318943021618cc1da83dd252e4a2c95183211ece139c26584c125ea048402f839920363e2403d81ab03ae0fac3a987550e561cdc7ee834b046e08a499f4f8983e606ac062814c9ecf0c841da83ab0ca224343f787ed03ae1cac39a81ab034a3f741a5805d02d20e5c1cc8229046e00946aec55d044d337e1f381b31f123d9c66f8d5c8a5b0b849c444fb88f2198c0da81df0dd61e94296852b247613ec22492211809494e9298c62a10b0e841cf80610c4e4212830c63320c13e167c29262a63b0f2c20353178c6a18cc19b8e492106457497087a2a5eb042c1d590958352425403d52e18cca198c62e52dd8cca198c5fb52d98cca198c5c752558ff2) (ReplayFast.packedGroup 6 0x341c76e4e8b81b6039c20d4e83874e00941b987d09a2f3c4c21a8d16883702cc02a8cef006e06c40f286ef0de21a7c86c81151cfe134c20d8f071dee0b5c0474e7f9a223b6477980271a0f097c0244cef99de3a2c21a8e8889df13bc336944703ae5144264854b098e05fca1d8d0721f21024206812728a633bc741903d07a219d433b8e8f06e64ca47628e7f0bb20974a12545383ae13bc33690f928a21024264854b03aa05ec1e59278a1f35144264944703ae3bee2a58e65890e47b2683d44703ae5144264854b02f650ec1f28d07039e03a429981729c17134c2754d07836204340bf80b321f20794377869f0f22515427584d3207a3442277c0b3287605fc0eb94510992152c0bd9251117e19bc1f284ef28aa1a8437881e5035a06cc0d88d071df613240a983cf23b534260bd8e649a0f0fc40938e8689df13bc059943b02fe075ca2884c90a9605ec92888bf20da19bc0c383e51a2a382c0d981e50dde1e44275863928a6515c68582970536342489a8d06a8b3103c23b8422a8a72af4a298aa2a8af47ec68654539c7a41ca705cd0f07e23432277d43b03ae5144264854b24a219bc0bd88bf02fe01940eb83e509de382c09390f889df02cc0eb83e509de1e443c986ef0d424d9c0f281b328a6049c6869455804e012aa29c15307e23a1a87cc0b31a2a3a2c01381b121f20792a28d43b03ae512aa27c63b0c722db2a26c095015212aaa25c4f302aa152c0a684cb06e651260e9931aa88f075c6b75445864e0e1aa21c1cf02e1510602c80571b790afe16d82bea87f36746cb870b1b3550f602c82d3052a1c82a1dc1d709e650e6820854ea86f00bc03854358bb619ba3a8c5590ea150ce10e82ef049d50c691e8423285f004400b880ca85b10c425254138bb2504a3b6c4810bd10afe3b682be9f6b14cc28b4f2f85ee0952780c5311f6a1452705ce0b1e5e39960c3817f1cca22fc780542b8c52197e32f8516a853123422b43cd83de0f342055427845e441aa12ca7d0bc229faa11c5011dc150862bd8fe2a29f00d48a7541f80c20174162884aa2f3034401e81d522f1507603082ef0159506e23b840f0841506606f81af02c1505e1468289044a173aa0ac3f50cdd46ce0df91b2a827156c2e853b7a76e1d4a2c2c23f0b09490e2af922689c7189c312816d12fa0eac92144b981ba12e4271541182da503e1d5839ea80700cc49b53ef8b9611629dbc73d26fb0c8c1c350f9a1f2012a972d2b10ca5495e26d87e8a4a70c9c1db834aa49f0ea492752298ab2010c02093b6a44f176c92b449f805a127a6ffc1b91bfd1b161d486c489af02d426b4deb816637aa8d2c5dd27dd40863239020833718cc0cd484180b62102281c6650a0542f617290bca1a700dc8695099835e4262835c1b324513abe16d91a49c2b00dc9be4d718c8a35c25c7c57b20d6040a5c3c1b127c52df637f86a10092001c12247e99c2a10cc83287e9002a00149134b6b9d5e41ca52dc311061e02b2479c51f0f4521c6321867905f2393a0acc15910e214d4476c4f30a9521c6438849911da2dac4798b87173a393c84785330bbe2c1452d8b8f25b218cc18486030fae2df428f87b0a27719242fb867a970f21c44768b6b170e18e424c8a5b17330c2455cd2530ca523ce4768b6b076a296c438849911df0c2497283e891db2e1c4768a5b06f22e745b98b0510e223cc477863909d219443f7872b0e7a2e641da83cb280e0fdc5af80cb279e441c55c91cd0452099c1624b9991da296c5828379173a18e45b984e90ca21fbc3958b9910e212640ac84091ffb0bec4c84b99874e0eb45af93cf157123b65b984f3108e2e745c384e902b223b443888f311de44ec5cc841f2806410c2d68ffca80705648cdc5350a9544ee324919b227614d4a01519b8c9219ec33e840b0bee14dc8bd513b87a6501c0688e9e91db211c5ce88ed0fb21fc43298639170d23b65b58871093223b430248719ade056647988ef281e056433c867d038e0be4438894981aa440a438c871173a0564478c4f10a8d23b61848a5a90e3503c0ac867d038e19e417c820316d60ed40eb88f311de080405684890bea151c27389488dc714843d8415982b2080c5b5444190e21b8c839430b8cf60bcc94a83a101ea05ca0accb870a662e3c25a92d90a4e07dc4ef852103ae23c44768b050c661f9c3d8879d0ea6141c28283eb07de056c0ac8b7d05ae0f1c1858441227525268cd8948a81f190c5ce820316d618d431281d70ca61fbc3fc872b0eb212dc55c85dd24b62d7c582907301f6503627984caa8171014a04c2ed2589501e1e983d1015950161e8867b05da36fa7efc4f31fbd500e2448678a63b0e9c98e5401859e0b341878290a7ff17446bb85a8a7fb017c031851aa7f7189431380f8a7f3031403d53f79bee146a9fac6d50d39167e2cf862ea7e70ebc0fe81aaa7b333c49ec53f1897e130439c53d9a0364f6401253ef8aba08cc2b953ed838e068a27ec02502d213f29aed35d0d254f7e134829ea7b7412c0a64fb3a20e147c3964fad8216241a7b0c22d27b53d6614a83e89eaf2f0428f8bb49ea3099c9ef43a380be01841d14f0f9bb23d8414b8f5691b33eb446c8f509c073c3c1444df780c600926eecddd1f66380c14c8f649bbb377414a829b1bed37766ee82971eb14fae173828ca7d30b9c17685d0a7cf))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec42f4e8ba2de506a744c1fd0a953a1e100854e9d0719341b84e7f864639f6134838a9c8f176c721c55f0ba138fe31f93369c73154c2f08f1c9b7f44349e84dbb8392070c7c24d7387964cb4727908f074e35ca3a7c3210c7e08fc90a85810e9e1ca26b9d40b263935c62af85eb0ba1355e1db901507d2099c7db4d538cce40ea6a7c50f08b9351e1e58404917f146c45f85149a770fa4471c5df11c50d7631785a9214e0d7269ccd31086a3dc21aec2f506ba093a69bc5eb19d534be2ee93749a2f17742b94d0d9ae23f9a685c49d0c09341e24a94089a0717ac7f34c8b892a123491545a58c9217ac2d247f799161fdc69b4c8b9916097412d8f6899173d3c12f8f8a98cf09646a34b8f806a02ec169808e834f19b40d349df804200741d58e928e470d1c12f872293a312fc194816f1e4927067f391df211d26d606e81b1229126961568314907b12d473e48258bb60a041d0839d0c5603d46f385d4904301841798948903f061c0be8dba8f2318949dd475d88fe322a392c0b100991bb60d980c10d751a662fc84950cf91a2617982908c0318fc11f92528aaf40541db8698888f151c06a854a888b366471c817f1c8d110e23f8b8e883b208405643478056341a19cc02b009504260f180758de21c92035c1d728a213242a7854b090e343c68589b50cde41b40eb80b328760d1ca28833907ca079c37790d90dda1aa468b87911a060424264854f0a96121c375869f24a222fc3008c67098e146c3788d0d08161074019807500d6440411a856f20be269431a8379103e20946a782d504ba2df203ac5d50ac6041c741406b816601d40eb840b00661324083837306f23a0c104806a80eb01d403789bd1382009c2248d2e80d701946ee8f0f00d601c401391d11a4d01ae873805500d6111451089e7144609a4223844309d2109c7aa44458cca1124222883d145a277c4e885570d1218c431d84bd0eb934361f88152883b15d435480b303ae0f942058467083a454c11a856f20be18d41bc89a5103e20948e48d4e904b209469c49a59a1a3e2a40fc29700ea26f49a493131385119e12a825106b6429a20ec6a90166207c69d829705a601d44de89a5228a107422484669a773b5474d8f41218d342e4da906d03ae514468b87910992153c2a5848724a2131c01981071a164b8c6878671282d107605980551da63d240d7841c9a1f025c255441d807610743584d0b80c20092633c4c923f6054a300d25123da00bc03782932312015463386011a1e342c6ab8d551aee039420792db1a75180614c8293045201943008d771bba10d47d749b58212340c3c88d1707ca0d1c05981e70dda1aa4377869f03ae5144264854f0a96121ca1d866d23da10241e589b498cf3ac467b84351d5526d6264854b0cda153c24391ed0812131c45f851b136926de013806e936b319c24384ab01220f3c33a89b50ace4ee24dac9b5125a18ba4dac06506660f7482f92e3214e17742ec856b136a37744db91890c02343a4dbcd37086a3dd24dac07500de270c4da89bd269226dc01786311f6504260eb94510992153c2a5848700ca04241d78d090cde47b46df81cf0a660f2c39c4d0383ae5144264903d0a9d278e07281148f23075ca2884c90a9e40f405983e5068e079c377869f28aa1e4419c81d728a21324a1d89e302a6042c1bc8a0493c7132407d815306e6042c4ea89c70c76194c68187ef0ad61cac928907313c5340e6818d8d1c1635f268bd4510992075c2a5854f0a6640fa686c0b31a1a009c0248d731d66448c77c4d0d9aa6342c8918cf6904b009c03782971ef9207e74e8f5d1dae448c7a14601805e5154024913d102210d47c3433983ae5144264854b0a9e131c1a380b328760f9401f80e703a6079c37686a9024e0ce40318df71e96158c8ed92731f3a19b4317836508164fa48bd43398992152c0e9803f098e0ce49fe851b24e60e9c98643398992153c2a581d3007e126407d8d0d080e102c1d783a705f6345c2ef82ed22f620d440f88250cca18cc19186010fae1cac3d883390a3e50da68bc1d3265e3a7a686c4c91a19343e0179189216601ba686c54b03a60f3c74f4d09875e069a677d2e3051131ae246851308ad13be10e859104a10d1e1a39450881b13e40b94347868e0f2c277943b02f605fc1a381d70992152c45f840d07e2473c6358d0c99b74b8c83f4c6b82fe342421a8efc8e471c8c186440d83ae13242a5817b117e511c27780b3287605fc1a3848723da0f94337840d024e31ac0d881e50dde1a7c81e8cdb19de344266dccdb19df15ac68b4cdb804e01247798e7f04ba432c7714c6b8ad63a321a3d44703ae0d1c205945109923bea1a3c1d7068e23b2276c2d7217d106e2c5862e868f13bca23818702fe05eca1d853f068e132c81e8d891c7e336c21a8e42868f075ca23817b090e47b420483a7117e075ca2384ef287605fc24391ed08120eb4336853f0066062c1f28347083613b49f285731d16156482244ed824e0eb43368e830aba15cc88084291a223a247798f03102a3b8a20dc3e5287605fc0c584ef288e14fc24391ed068e049ca23817f016650ec1f2841b0dde07949b381b31d0d106e2b7869f207a39fa1a3c0b3082a345c2b7812719de106c0d8800503ca1bbc34f90d90f223a3c21a84d318d6343c08b84ed068e4442747cd151dee) (ReplayFast.packedGroup 6 0x47746d794c5085e368a8eec0a9012a029c2c891ef063617e497483ad23b953160d682e508fe531426d8dab039e364c94d94c780ae434aa62ce151cba0164a61c0111b36109c2ba92e8a98315bc6d654bf868e365aa5ed43300b2366aa5dc2a7062d52de0728057035a029c35a51d1867a093a343c0bd229d043e10e8d9b00b208546cb8d91296e0bd426d8dab03aa08242ba94b91b5e11fc34391d11b4a043c6d392ad01ae36546ce825f100d474604c821d043e15847698d4f8a1e4abc6a746879b2e36442698da909b636ac1048021003a02b4243848d1b4e369408791d11985043e207803b005645443478761021e1a1aa5cd489233a525c6d154b7843a366c10a8d970042007416f8daf292641646d584db1f5e368aa49c2df1b5e0b4c6ce9489292552d60e88120a6674ccc6cd54b3a30a50caa58c2d705ca36746d780d709124582a57d4331b3552b626981131b5206c40a38d94a30b033c17491851b3d52ae17492e704aa51a46cb54a981a64602a53c2f7092617e2a52c00d0225343ea528da70156343aa52c2e91b3a0bdc9fe54a38702058a124c1bd006e0d0c8df876321ee1bf40098248a37f003400791bea9430b4417482eb1b3236841088343264309243669320a93f0f9c35886eb0d721d3419e8359245a46646c8837d1b26434c84480db28f152760d881b329373644a4cc3611b41525e26d94958cee36aa9e6c361024203c49e6549381ae369ca4894952926368aa4ac0d31b2a033c66181b100b200d406b8da7015e10cc3f484db067236ac34d869f0d6251bc16f945d1b41524e04c9042a92311bc238948f9b4a4a246d1548d89b650daa28c1bf036a36446ca812b28a2330aa45d329202652262c88daca90f16bc148528f8b2e4a3c8215485807a033c0565483867a0d848638d90a903366ca3fc2a7062951f621984351b4e14fc6d4547b86fa51e60bd8170a8ef1e24252547583660b5c358546f80b20b743b1546ba8d651d4a37812d1b3d51d609a8d9ea8d704cca35516985aa0b6c6ce91691b3551ae09594731b4e51ac6d0903d1b4611fc8b682f91b5d51ce238846f28e3368c82e8da4a8df11b40aa83551b4251ac6d38dad08e211d46d191c11b5d51ae6ca8da928d6035c0688d9d198605541f3835906e60ddc6cc825d14e629ac2748a68a8d7047401f833d1b52448c661815506b23664a35946da07a368aa35c085011a11b421a847708fe36946d78063015a0bcc1768d9b1b3a084412e90b9848642e4027546984b6367c1ac8d98a8cf01041a38d9728cb085401254639b3e51861ac8d90a8bf17eca2ec6771b5d516e1b08d9889df0b4416982d505b2366c6cc84ef1b5d515e2189272a8a704cc6d45451a6ae3674061825f0056013434d875f287636bc24a848f1b563694a0d84db099e3644a23c12f1b5150ee2fd8d9ca4070a546cd47f3819a4ab4661935704be00ac9db424b8496087c10e8215058a0ea41ce9203043a08541d482cd0bb6087c83882c51b36092c12685750046008402081ab02e613e43f98da701ae45ec7a5841d1b56369424481211b5e36442d984db22cd1fce10e80231b2a0a4c6cd824d06fa082423880c10fe636bc16f943a8fe7087410a82c5049a1fcc6d6544387ee367aa1dc03b00b244a487586b3036250de0908d90a81702642145409a51e10a28b6c47d22da36aa9fec5fb1b5d4eee2fd8da6a76f02f402653758286367a9abc4330862330c0a28da8a66f0d646cf5333a8664ca61a98d9ea64f39541cc9313a18e364a986c09905e24d5a21ec0590879202e6cd92871b25105e0d681b5036606c40d78dab1b4236446c984870a7e00fc02f80ef0a7a19d4288909c848f091c40590c50006105a97fc25d19864b6e2fd90411b4d49fe2bd847f21ce1bf42118017020549ce6d491d18292367a8e4c0c305c609748bcc4330eb945b623b84711b4a369c0319178a2a7163c6d65149a256367a8a2d2e91b3544be6cf912d826204d466184351b5144ae0968d95035e4a346c951238262367a882d24d26f9042689583e7036604222c6c391076241fa2c3c58d0b0d44061d88077035543e674b927f242942ce26588eb24f13ece3318fb2a11302e40ee4fb780f20b127d9c6650cce2f127d7c4930b42410a7c5c1b109a6045a77bc0dd21a51bd602c8ef68d871b0c37a4f85816244b27bed2e925ce0b327bad0d71c2a3dc600a84209ebb07c42a54f4f81ea05c2527cdb1149d3d2625a92fe9e8318c481d4f25a76e0fa278ec6670cc62442789c06300c2017c1d2862d0a353c3e18385569e0f195484490149b7b09a4031805d00c2017c0368df31b7a11240ad89109e07256428f897a9dfb017403091049df3112499385049def0b748694ec7874e0e8a722c06300c24cca2d1c6270c56168a71bc06d08d51cfe1d683a70e7d214e4298e369b93372476381831c89372e25a8506999b018402f832920e1332e0c18dca9993332c77b8cc9052a333277bc2970532349a771c06100be0f648184edd82fe077a6a4c06100be0e9c1d04d258ffa45b46fd4ccb9996349414d8d489db30c6c1624ed78cc618cc25a84490f8e1f142db4ed58cc6148c3d84ed38c9244ba759c51b28861452758c52313d13aae14083a90d8a0b3406480789d370e6c31743258cc6433a07ec32501fa0cda747c48f0a293a36289905490bf)) (q (ReplayFast.packedGroup 6 0x4b7ca5f51318362036c002929b28f244c28a2c1bd0d3e00dc0d0946f1b361a6c3af800d002a1ac417082d71b323674a598cc325d215d42d087e11b453ebe0de8037034252dca62869b0d3e1d7c3638113001a0054a558daf1f5e368c23887e128de15d48a254c58342012c2198da3298336b4a5cc597085952de0de80370342000c00480050056044c6cb86d121b24b9c3b485750fc2368c2d08daf295711d41728762a94b00e46cd80590d361ac46cf946d9b4206f46c881b328d304b46ca531385ce4c4a276c3e709d950068208da70bf64f860288d9ca2070bb488153458172012a963d375198636649a2825b1b3e365c96382bd057219ba9a2c5df1b3215d46cf9049258e0b9c1498e471b361f4c2d98f4b1b4947ae9a281c1036a36846ca944323d54d1621981a108fe00ec16f8059011e1ac435d90650d361da49f093450af636649738ce11b2e0cf4015804d2956364426d8f7123654d1602c82df08fe00ec0d086bb0ed21ac434d843326894f8601d81a10d761da4358869b086615d49a2d3450fc1452e1748317063611c42468e151b4a45443b387ad2296366c16f91638b6617a28a5c2e9052612346d291510ec243ac8a587690d4a10cc1d681a1054e50cc10e82ad1b2e322ca00802b079201346d0946905ca36440de868ea2974ba41288f8b9b3608247bec2df27c138562ba8e151b320ba418d8317075a17747be4e158aea11c40d0803b014215ec6d7849505da17e433b85af1b421e548b280ad1b36017c108870d1b251e56170803f1b2206f41a1935907ca0f143a4874b21b2529404742219c2a10820d6d0b5124d02860508da3015210a20d0c0bd0182088208fc04b0012108a050c0a11b3206846c881d11b420b8408f8da7038a365406081ad198610cc238879512aa200e12d93328f2b06846c881d103a615d46d68e4f0b5906b60d08d910266047c6d381a11b2207140e98dab1b52152421884cf1819068608f8da708e202846cc81ad0f2a365406081a109b636ac0ea81cf1b42364c94d82e10686531a0d0c11f1b4e1e546ca847101821fa466181a124e51e5608f8da708e202846cc9375038607240e38cc31b2636ac6d080bd09b6200a0d0c11f1b4e11c40508d9909a606846ca93750386071c6618d931b4202f440141a189a6047c6d3843103421b443ca84ea834302846cc8f8b0342452a4b9d1231985047e08f88dba082330a08fd46d023e36840e68d9300ae071c6ca80b903aa36ac0e88d91253602846cc81ad014e11f426d83ed272634d48328d9d05b61a846cd913d2626365a08fcdad014236640d680a705c2047c6c881cb03a607146c98dab1b2a015c05c88db1b3a25cc8b180a11b3200e40d686b126ff120423e8daf16fb21846d1497387ca481246dc11f1b2207146ca80b9014236640d6825d07ce079408f8d91038a365405c81cb1b26015c0e98dab014236641708039035a1bac37886b116fa11f42ba89731b45047e0508d9906860b8405388db023e365405c8815271236746cf8d9724324dfc15e866e91b702846cc834305c206b405386cf0e9a42d446d825d1b3a4814a48c3e50789236e0508d99068606b4053937711b642bc05d8d971b363674989c2a72431479e9718290a3bb1a6c027514b8686368285ec29108ba0df48f3497388f24a246d24425817e02ec110cd9526ea330a0d0c1ad03a207340ea8d91253606846d5421f81760d1a08fc1c503864c4c6c840a18142109466140a18142087c0e28d950172072c6c981d11b42088404a80a700921a6c35190fd0e4e047c1279433041208546cd8d9712e609bc8a58d9c823f4cdc10f40a1843e029c050809b0056365c10a811f049d087e212821e900f4ca46d0421f9b22330c4038d95038e36840e48dab0386364c053821f049e532c19e8daf218e120417286cf296e1d3405d90bc843f36540e38da10386364c110821f043a366c1d2838103e2298a403ccc3044202e44038daf2996085410e8d971b3600ac024869b0d461b1c39394911b4225cc8ee5491835a0734a5c929b0229201e6619471100e00ac999d4c11b2d201e1108807017206b49998049001a42ea999c035044206b405c880721c243346c982e5039a3682110c221084b02548254221835a029c661842525be4ba412a8d97298a366c19e825f28d236bc02c82df1b3a36446cf94cd06a648141108da71b2a524405e81c32536434a212cdad198600d40d68095014e16442cb8daf1b4611fc2128d9103a2072c0e28da11b263654172805701721acc8759333049e50cc1048d9b04de0a4c18283171b394cce050809b049a047e08f8024884b36b42c88daf0b2e368c23f8cc3299e10946d581d503924ccaa67ccc3012a029c12782151b2e097c6ce831b299b330c6cf825f1b3a100c1fb933384423652212cda309b636bc2ba81ad067a045c3688769084a109c0238011002a434c17282df26663682a65c0a72913522412854c59b2e097c8eecdad23ba3672a38c47f08f651c285ed0bd1b39109626d8424900f0cf4a198d9b05be0164053824f042a365c12a80952096330c4038dad08fe165c6d142219b5a330c05c8da1035a029c01a94c5067a35b4127943304aa365c110821f1b36165c2ca85910c5e368c6d7847f28de1a7c19c94c9886a13146d454c59b5a330c05c8da1015253046cb825f1b3a) (q (ReplayFast.packedGroup 6 0xe0e2e382c086ab0d546cf4313837631cc63a840f0a0237ec229844f02c20e0c2da852322e214ba00bc33f1b42201c6cc803901de364c02b80f10dba036c00f8c7318ea02642368503002e366c28e85991b460c4c6d79193092a123c6d38dab1b4a06ec2809457081e023c3b186bb2192439c3ba8dfb02c21544a0d844f070615e42be871086274bfc6ce8d9f23e60fdc83883128b3314744038d990a06005c6cd821101320cfc6d080ef1b261b7406d84910916124c6d58da51b5e06ec28085b30db20df48258cc304ba367c8f98d9c8a3b140c00b8d9b01de364c07985991b46124424584931b5614746d28daf0a0216cc4cb8a948b3316646d388071b32140c00b8d9b042211b401c80ef1b26015c36e80db18e631d42e48daf092a123c6d58da503761404a2b840f011e1d8c35d880d2192439c3ba85790afa37ec0b0941b089e0e0c388c4d522d51726108846d01de364c36e81030af61c0c21e8769037615446d5840f091a36922ccc503002e366c2368099067e36844038d9901de364c36e801f090a464c2438da31b5e36ac2bd81bb0879140e4038d9901de364c07981a10eda369c6d78485090e120c6d18dab0a3a36942bd85010a06330c05d80b91b3a36540978da9099e4b1c6204503a6ea365405f93e0868b483c6cf4017867e368400b8d9f06aa44aa00bc46d01320cfc6d088071b3200e40778d9300ae1b7404786b90ec61aec86490b521ce1dd41a28daf0a06122c2418da31b4e15ec2a8801702064bfc6ce94430635154623684230fc210c4a298cc28a0703bc6c980570dba11b44038d990072023c86486bb0eea0d146d7876321ce036c0118da5132e0a441be8dfb1b5612446d1857b081e44bc211434588da036c0118493092a123c6d18dab1b4a14046fd840f290d0cfe4038d99007203bc6c9805701e21b7406d8023076a06e4388876d0b32432419f846d0926125424786bb1b4636ac6d287750a0237ec2078381291e114a19fc71101e603c492b859921921c443b680ef1b2606e41da88071b3203cc07880db00461bfca69833f1b4a4ebc99d905b1b3613e4a51433f8e22534c3b680ef1b2606e44038d9901e203cc37f85990e9643241da80db004631cc2e4933b1b3619c41c08dff0c5e058c1a2833f0aa2140a2e4c0390b5e19c431785c90f99534e388876d01de364c02b86dd0372201c6cc803901e203cc37f86bb0eea166486483b501b6008c6d594d31b4a14046fd83811b364cec2d794d588a6103c3b954d39b260b049d7c0390b5e172c3e6d3af1b351bfe37f8dab08fa1dce8ce8da28dff46746d194d308ee36922ccc7110eda03bc6c981b9100e366401c805701e603c436e808f0dfe11c42378da31b4a166494446ff81e203cc38880ef1b2606e402b86dd100e366401c876d011e007c00d80a108da02b43e68dab0dfe0ed40118da722f603446ce8cc304ba1dcc6d184771b4a534c2ba90d11b36172c99d54d38bf253462e390758ce218ba3e6c47d1b461dce2cc919c8edb006c00f80a1015e068405684891b4d1c460778d9303720ed44038d9901e21b7400d801f004602846d78711015e06840568da7090a121c2418da31b5636942bd850120ea1f343b9876d100a523e2d7933b1b3541d60d08da7090e36ac2418da50a0202143d5852a8e2336bc83a80ef1b26015c36e81b9100e366401c94890d721eb4a478dab0e2215ec2168da28e231b743b685af0e21523ea4491d51b46367c4038d990af600e40778d9300ae1b740dc87630d3e439c098912d023e330aa44c47f08f6523a83ac64929111c460778d9303720ed44038d99007203c436e80232676366c10883810e2209bc13a8d9f052616cc0988da5198641d421e825b27ca365aa44cdaf01de364c0dc83b5100e366401c805701e603c436e80db004618bc2af933b1b3608441c0871104ea16cc6d29075011e43240b184f920b61a0283ac46d08b11c4602b86dd01b61c4487590c90d66058c23f847b09f2368c83a8da4a6770a4499d828a900f4cdc403548788a60df4a4349a5a456176c4d283c90511201e011824e8dbb1b741688023049e1b74a448daf05ca201aa2bc43328ae330aa44c6dd05a2008ca44459f8b36167a8b4d33b10860e9236ec08305a2036c00d801f0142366417182e105aa0b6c6d78da11b3a366ca689485198645a41be8cf107320e446c986dd0f96365c33b85f91b56495c261845d1b4a44f49fa8dfaa4af161c6d646dd9b320b846d082e31b5e52546cc82db1b360b8c6d785cb1b4a16bc1708da122d20e646c9837d011a036c2808dfb0dba1dd4229840f2416368a8b4cd9905aa3674050801f05a25344a428cc305c2368400d8df11b2a02b48b48da705b6366c1718daf011a020c011829120fe0c441f1832d0cee533c2f58dab01e646746c892571b4553466cc82e31b5e123c6d284951b560b6c6cd82e11b42023404482d101b6008c2f8829106fa0e646c985011bf61b743d7852aa2d30b8c6d780a1091245a2a67c6730b9218baa66c6790c46173aa65c1c122560d546d054c78ade365a86ac32b21aa44da990c2e309b615ec990545b806e00e4a2d8d90a97f11d423f847b1b4e368c6d280630fd552ce17680ad0636125474243c59b2a06c419e80af0122367417b80a1008a03646cf83531b4252c41f383c51b5a1d242c8869f28f3) (ReplayFast.packedGroup 6 0x5c6c883131b3206e41a18da1083236bc28e8da308fa52520dccd9d02c60c4c6cc851d1b46005c6c8801b003e02840dc8da1095211b4238916d015a4ab466187e51b2912a66ce81b91b42109420c8daf002e36440db80570a3a368c36e80db292e43da0dcc163084a0c4c6cc857d0a3a368c00b8d910036007c050846d08e202b46d380d1255a330c40a8d9482c7109420c8daf0626366400b8d91036e14746d186dd01b602ac17c82f31b42366c1a18381037215f40b1847709f236942f9845c88330c4c6cc80171b2206dc28e8da30dba15ec23f84a90832367421292db0d9a330c1a185c91b41106625480ab0a3a368c1898d990af6005c6c881b701b6028417382eb1b36368410894a107020d0c99084d310021b346d58da90df6068436a8da70832058a254c51d1b460c4c6cc857b002e364406d801b003e028425486db015e0684212833f015a369c6ce8343090e120c6d08d9f1b5636941fb91a31a491b6e28e8da308fe0c4c6cc80171b2206dc02b80370dba1ae485a86db1b3a4bfc96d81031986001c86646db802e36441898d990d9a367c1a18da10a3a368c23f81b70dba015c01b86bb0ed21ae43d686b30daa12a42bd80db01420fdc1f1837d0bd2058c2d784f91226330c18d92050132369c22e91511b4912a628e8da308fe0c4c6cc857b002e36440db80570dba036c19e90d3067f14746d180171b22036c00d801f014202bc0d080ad1b4e121c2418dab1c0a3692189c023067e0c4c21284a91b390c4e19f86db00460c4c2be46ff890e14fc29e46db8a3a368c00b8d910036007c01180a108da11fc23e84711b5e36ac6d382f7129245ec12b80ad01a20f14661433f80460cfc17a86d9a652093a19fc01702ae4fec011833f034210946d38d9d22260ba40289205065a0dac66184030172365219fc5751b4236b42c88daf0b160cfc366c51d1b4611fc2bec0171b22015c0db855181b61b74869433f8a3a368c6d7847f002e36440db8057006e1b7406d8023067a0cfc6ce8425049e50cc35986b90156366c36a87ad0702058c27c92af08ba458c6d2451d802e364428e81bf239e36aa28ec0171b221474a608d991b3e0d0c6d09409198615f42168575067a00dc36e801b003e02842e485511b3a1fac1fb8da707c606843248cf10d9a096c6d68d970b12163c3178daf01ee364c02b86b90f5a17a42d7831507521f2a366c01f002e364428e83431b421b7421685750afa502466185c9067a02846cf85511b3a0fdc3f58da7034210f46cd92871b26015c406820b1b2e4c342144551a41636bc2fd85508b930bac1788d9d1b36109412e843c8b330d0c2c9c6771b4115f623684288af3005c6c8801b003e02848ef80d71b4245841a18d988a3b10a42488dab002e364423681bf090a369c0d080db0dba122c6d2805b21a5140e2178dac88370134003824287871b34493433f85d2008c8e84313867a094a0dcc6db0e9a1c4c36b86fd04220d0c13782430606466200bc3131b5e0cfc3b98017062636bc1768d9d05ee366420d80ef1b260be46d082f31b360e0421281b90dba367c0988cc3225a04b40278d950d360f9c3a383c2883709744b9433f862636bc07980f124ad0c4e0dc801701de364c02b80f301e21b741898d9d05d20cfc20d9123198636b428185931b45140e6cc803908fe1acc0d080b91b4e4b1c6ca441b867e005c1898d9d05d2366401c80ef1b2606e402b86dd29121acc8918d9f198602e4a34433f81de364c00b83131b3a0bac6d082e71b360e041748d99042206e405586dd01b643ac36a827502c616bc2d984f908ba3692189c3131b32008c07880f31b5a367c1ac82530b2a106a189d2ff28e210940dc803901de364c02b86dd0ec6005c05584291b4644bc93f41b9802e02ac04b80ef1b2603cc07886dd0036007c04081bb035e06e46d58d951b4241649ba8df105ea36bc6618d9d1b32097428e8da30eba4724a3e84af1b4d005e00f801b0142005c05683131b2a4ab419f8daf295250ea189c5031b460cfc6d7831308ea154681e8da6862703bc6c981af0af215446d2833f1b5e0c4c00f801b0142005c05680af100e366401c80570dba036c011808f0d7243243d6843d0bd2366c2d790bc8af3140c6d185511b4a15d49444503867e36bc189801f0036028400b80ad015e201c6cc80ef1b261b742bd847f0a05154619f8daf0626007c00d80a1002e02b405788071b3203bc6c986dd08f615446d1857b0a0715e46ca81af0a0515e60579375255a4d5c3ae8cc28aa3005c07980f10a3b410c324862f0b1236b2281d12f28610cfe189801f0036028400b80ad015e0cfc6d088071b3200e40778d9300ae03cc07886dd01b6008c33986770c5e36ac0dd83831b4a11e4280808f0d7643243ba8dfb06fa140c1488d9b087a15d42fc45038b5e157ca6a4313802e03cc0788dad062610ac6d14313803e006c0508017015a02bc19f8da1100e366401c80ef1b26015c36e80db062636bc2bd92ff08fe3674a428df101ae330c6ca8da7035e367c04786b90d1e47cc86487ad1b4a0df40b184f90bd216bc22e4313802e36b419f8da10626366c07880f30b0e533c2fc431381de03c40798017003e006c05080ad100e36646d685870dfe02bc19f8da10072364c02b86dd01b619cc31786771b5606ec04786bb21921eac3ba83131b4a)))) (q (q (ReplayFast.packedGroup 6 0x366428e8da3002e364436e823902320c4c6d7857b0492368417582f11b3a366c97f85fb21a2369c381876925ae40fc6d241198156081c1b58d99067e36ac28e8da3002e364406d8081034210946d38d9d0af20bb417381191b5e366c367857b03590c4e103836b1b32005c6c886dd01b60be41798da11b3606f41a191728473081c1b58d99067e36ac0b18d93002e364436e80db0a26369402d8239062636bc17c8da1037a4562189c23902c6364c19f8dab0a26369427c820706d6366428e8da3002e364436e857b0492459c6d085b305e2366a11cc0ab040e0cfc6d580171b22036c04081a1084a369c6ce857905da0b9c08c8daf1b361b243b884a8840f0dac6cc833f1b5614746d180171b2202842698da9040e068421283631b4e3674055853f0af20bb4173853d1b5e366c2bd892726f212a2103c51d1b46005c6c884d31b520dac6cc833f1b56058c6c980db0036007c11c81b1037a04446ca8da126ea150433b8cc308ce36bc6d2857b081e081c9188da70fc21d9483294ad1b3d081e2a08097015641541e8816b040d08e61b58d990a3a368c2a88da104720bac17882f91b3a366c6d78059042215ec97f9342847308e420c85991b5d08e600b8d9106d636642cf8d9f067a15446d0851d1b46134c6d4833f1b56058c6c980370dba028435990eb0b9210f411c83131b3a0fdc94383e31b360df4894829306290c4e12e8312887b0dac6cc81631b26005c6c880370dba008c21e880d1b36082c1cc9285250e365c95e829307ca1c846ce45c98af651722cfc5511b420cfc6d5859f28b9154600b8d9106d6366436e80db068615442cf8daf0832434a2cfc0171b221b7406d90d30b3314746d1836b1b3215ec2ef833f1b56058c6c9805900b620ec6cd8da5091a144c22e85cd1d7d15461b58d99067e36ac0b18d930a3a368c055855100b2016c6cd8da505e6144c22e8daf0b9a15ec75f883a8aa3005c2a88d9086d7343c1b544a982c6364c28e8da309f2144c4028da4878706f42c9436b86d60cfc6d5836302c6364c07b80f5002e364436e80db00460f0c66193751b2a06c42548daf0b3e106412b833d21a512a6011824f230a50ea1e1c0171b220cfc6d583630dba036c01183c30d6a06f46d080230db1119e2468e8c87870cfc6d581631b26016c6358da486d70cfc6d5836302c6364c28e8da3002e364436e80db0036007c01180a11b4e48c42438d95015a06c40688cc306d6134c6d4853f0a7a144c6d2805b0d690dae19f8dab02c6364c00b8d910dba036c86b805b1b4a144c81f43638036007c05080af034202b42438da6867f008c1e18d9906d60bd48e883c31b320dac17a80171b2206fc28e8da309b6058c6c980f701ea1b7406d802323661b443b4833f21ee016402d80111b36369421383990aea395412b85cd06c618ba19fc023067d0dae1e18d99004612a41b584251b3a0ba419fc33f0aea09421b5cda108ce14746d180db002e364425491b30da21da486c83c31b3206fc26d81631b2603d401b86dd004643dca3780111b36109c177857504ae192c1b544678a3a368c06d80171b2212a48d986d10ed243641e18d99037e136c01b86dd08ce43dca3794c288cf058c6c980f7084a367417484670aea0cfa254c3c31b320cf401183f19a1e093a1e1c0171b220f0c1a185991b410f0e1f88d9d0a3a368c2548daf0af60f0c00b8d91037e136c36e80db067e46fc87b45998b3236541f88d9d0a3a368c2548daf0af60f0c0b18d93002e364436e80db067a367c1fb92871b3601642e480b91226330a2e4c1bf09b6435a2ccc3f11b3a14746d184a91b5e15ec2cc83c38a3a368c00b8d9101b60b9c1758d9b1b420d0c1e191b28b33005c6c8859903420cfc6d38343068b0d146d045998a3a368c2548daf0af60fc46ce80171b22136c36e857d849236846cf83f7223912a61f88d9d002e36440df851d1b46136c36e80db05da1db486b841982c6364c011805900b6366c20c8da487e3005c6c881bf0a3a368c26d86dd01b610941f88cc326ea36542be8daf21ae008c02c805b1b36369425485cb0d1115f621280171b2206fc28e8da309b61b74297c57b25fe06e2254c1631b2614746d180171b22036c1be83991b420d0c8d9912124590fc621280171b2206fc28e8da309b6058c6c986dd004609740dc857b1b5e0fc402c805b1b3636941798419891e172c148816f08b90fc600b8d910dba06fc28e8da309b6036c86b41b9a47a50bc21341638372058a189c149198506e620c8daf0626366400b8d91036e015c28e8da30dba036c00d801f01420bb43b681b9015a035c6d384711a6a434c2cc8daa837310646d780171b2206dc02b851d1b4600dc36e846d091e125424486bb1b4a36ac6d387690371058e20c8daf002e36440db80570a3a368c01b86dd1b3a109425486bb0ed2058c2478495091236946d58da70373103c26d94570841058e6ce8425002e36440db86dd00ae00dc25486bb0f5e1acc87583131b3206e46cf83431b420cf40b184191b5e19dc6d5857d1b360c4c6cc82110a3a368c00b8d9109b610646d781b70dba028429784f90a02369422e85af0b7e09d41be83e307e219ba2bec51d1b46005c6c884191b5e36740dc83131b320d0c6d086771b56136c21281b70dba015c01b84a90d761ebc29784f90a0236942e5845c8953) (ReplayFast.packedGroup 6 0x452c24b40a5885e11b405580a5013e02840dc917b090636bc18b8dab1b4a0a4c90281171b3213546cb93131b3616cc3e94117881e106c21387610eca43ac832874b06c20cf41248239022e36421b0d11328663e2a11cc24904720d841728da08837005c050841a89ab0a4c99c820b0df643ac7be906d055a366a21ec433276d0fee1fd8da0885f10f48a18daf085e36642bd8da30aea10b2254d0431b4510f62178d99087a369c2ba8dad0b5a12a46d18e152886393a254cdad0aea16b4821849121ea124c6d7443d8aea06e46d7857b208a368a217c57505d24b9c974842f1b4e481418b83ad260510be2ba92e91b3602842178daf085a368c1a38cc323d638546d5442f85d23d4c04f8ce1008252ca20dcd9f09b65184a46441989221a021fed46329190fee1fd8d94868f0d1c6d643c59b3a365c1bfc2e729750dae16c876286c70c5c1498f7c868f50046d78b7d00a2367427791231b2241046d393751b2a0684939822188e206c421884d3044200447ba4221886208821a2c1711b2508860d884d30441081e6d18d9905aa00ec0d0846d0132005c05085fb1b5e123c24a8da51b56016c2079457040e1ae43588763216a1a6c8738421291a0cf420d904b1985081e0da81bf1b2a36449ba82071986506c3b486a5009d0a5617d8daf091e369424a8dab28ae103c02d8209007606842368017014231cc63a8237042a08746cb8d9b05a60a54a2886b90ec60e4c38990e72522108421185b5291a136426a84db0f4236441bf9498849306fc0e0949a806f367c1a28d9d05d20b7402c949d01720cf402080a106b209246c88da7006e397437a929b00be460c3f59018806f035c17480a108da52fc8b080371b5d0d1616e826700b2527405c8041006a005c05082fb068a097c6cf8dad1b2e527c10a846d1bee10bc6d284771b450d16a4e833d1b3a109400b80a1265236841f38347068a367c1ac8d9128ce44c485d43479b42366c02f8d9320620e0442b4345867a109400b837d245a1d2434f946684eb367c124c33d06b20d4c6c88faf1b41013601582d9084a1d740268d990d36010487e80a105b24a443ae8d9b283a36620dcc1b901a2330c1248d9d1b5a367c13a83451b32097416a842506c615d42b78d9704160914862869b068d0d8e0dc80d1198609246ce8dad0912367c13a83451b3209746ca836306de29f42d68379029a0ddc5348a43021a29441f38321066e18fc86f436386c616b432d8da8868b025c2c8825506b20f146c841b9891236b405083450492367416a8dad06d6367c13a8d95084a12241fe8da90cb612bc2d6853f0aea163c6d58da326fe06d40dc84db026a36421fecdad1b3e09246ce836b2096330c13a8d95084a12241b1804f0d421bc42128489014221749e380ad05f236841e1c1b301090dae24480a1067e366412e88da84eb1224050937501aa330c13a825d068b366419fc2f70b223d4a13ac3c11b5203542128489067e0dac6cd869b21fa0d146cc82f704e90f0606a848922990dae9ba8cc30912013c1b1c4352382368a1a2c0a1218a43448578575025a36441a18da105f20fe42fc85af1d5d0cfe9ba8cc301aa1224050806105e620848c08043006636446d183fd1b52134c027916f28363694189c5cb1e9509d605080410b22507496f85f91b36365c2d79290849312248f64239867a0d8490294911b41081e2679446835b051c6cf416385d21b6208cc1631b360464a5c8da282c70bd4363847b0bbe10fc10e81631b3a50cc974833d06c226949938d9082c7087403082f500b6005c17d842502c64b7c809836128b6364435881b71b264b3c1cc92850b1a0a442ed82ce82c70bd4020875f00b602842ba85970b1616546d1803b081e1ac421193cd1b221ff40d88dab1b2a4d5c9188da682330bd43b790fd08f616cc08c92911b2e058c96f411988f61d6c2d9880509f21dbc6ce811902c715d42f441198b660bd436390fd002e02846708251041209d41be87392906364a07bc1b525a502161f381e4803f035c881401b9b2a330c00d801f1b3a0d14042808d008236646cf80a301260d0c9c48d97062e0af466e401b806e028400d82ed22f500de00b802100c636946d684771b46163c99a401f8082007c6cc401b9b2a330c6ce801b08da0284056801f1b3219dc1e28da107ce330c00d8085011a35b46d68d970b221c8c8099202803f20542c9401b85ee0be46cc88151b41005e28e8da302c6364c07a80f7002e11b423f847d08ee36bc6d58da50a26534422e401782c6364c00b8d910dba036c00d801f01420cfc6d58207023206b46d78419092a02b401b8da7255a460c6ca83c11b3900de01b82391b2900de28e8da326ae06b46d7833f1b5609249ba8cc3002e364436e8037040e04641b18419078646da124c1ad1b5e0dac6cc833f1b56006c00f82391b2a4dd46838cc304ba367211cc119035a36bc20c833f1b560d8c10380171b221b7406d81b121ad06b619f8dab02320d8c10381631b2614746d180171b221b7406d801b003e02840d68d9d2306369c11c8d9503621fa46619485091a369402d90d68473046419f8dab035a367410380171b220dac6cc83630dba14746d1857b0af906b628e8da306d636642bd833f1b5604641b18207002e364436e801b003e4bfc0dc81b11b2a4dd49188cc32392369a08cc20706d6)) (q (ReplayFast.packedGroup 6 0x4641aa8da08233005c0508121067a04646cc801d015e0d1c66182e1023f4e249994119802e028499b8120811736bc8a99042806f10a46d1401d806e368c214808b1b4e00dc6d1801d09264ff2081c1b11b29022e01b92bf1b45013682e8da2806f005c05080370116040ca358120806f005c050815d067a50dc08f83471986007401b8d9904ba0b540268da7023210944aa84351b5206c40d68d948343120c255415d806e36640268da702320d1c661801d04ba0b5408f842512aa10d46d493891b2e105c6ca812f1b2206fc8ca8daa823f00dc6cc804d1b4e046400e82d5068e330c12e8425002e02840818121067a091a08cc57b022d040e0268da70206045e0dc8dae82070d1c661801d006e36646c8804d1b4e0b5412e84250eba11fc297843509b636a46d580a58a7e4132026c415003a00dc6cc82d5068e330c12e842501424724103843308e236bc0268d9b00c20bcc056803f1b22040c40780a4820706f408b8da0809b00dc6cc83471986007412e91c91b5e1054103804d1b420be408181171b2247f402f8d930376525208bc1bf2929040e01b8d9900b211c41a38cc30866007416a825d084a029601a80a4809b00dc6cc821100b211c41a38cc30866007416a825d084a00d402680a58d624772026c347198610cc00e80371b320b5412e8425217206f41244037803a00dc17b8daf277636b402691971b45013601b82ef05ee01346d294131e95013601b82ef1b360bdc6d785b305ea3684055801d084a0bec1a38cc3020615bc6cb943f009a0f9c0528d9482070d1c661825f298d00de020801d084a0d1c6618035014200dc6d390dd1b4a016c08b8da3020611dc207825f1b5a06e46cb8d9f1b5e4b7c8658d6d06b20d441ad82d90aea162c6d08d910c5e06f43b190e72992108a08bc0371b4e465c6d64103806e369c02080a1020636ac24380ad090e0d1c66184af28fa2172081c0371b4e00741a38cc3020610d40dc8da91b5e045c0da81bf1b2a04bc6c8411785b2103c23b805b084a0d1c6618035002e02843b190e7022e1ff41fe8426822f0b642128347198600d491c869b0aea51e2081c47700b600dc6d3801d084a0d1c6618dad037236bc16c81030d16453c2ba802b25be365a081c347198607046d0811923b900de6d6801d006e16449fe4037a972368c00e82fb014250ec12882951ea500766ce8dad003a00dca5c8d98806f00dc6d38d9d003a010c0508117020611d42378daf1b4a0bb403180ac8207057408b81031b360b6c02c83471986367c01b8da70342367400e8043085e00d405087630dfa249c19e811f1b5e0bb48a180ad0fa20fdc6a4411f9b3a10bc0818d9b05b600dc6d381a1068e330c01a815d00b21d8c37e8927067a045c00e8043002e028411c8da500c602b4175811f1b4108e66ce842f0206366c16d80371b4e06841a38cc3006a057402c86bb0f9e458a0aecd9f1b3a4784a3641178206366c10882db068e330c6cf80371b4e06846ce801d006a02ac23684910916124c6d58da51b5e045ca6581bf1b21045e02c86b90e260d8a081c3471986040c12d83c4820700dc6d381a11b3a0074021842f0142367c08b9165020611b4248848b0926365c6d58da51b5e082c02d933905c642d411c880c822f367c01b8da70342367400e8043085e36b41a38cc3006a02846cd805905b6434437e90b502ba045c056846d09221ae46d58239a9964c7c6c841179b36018c43a81171b4905766cd805903420d1c661803505da0bac6d78da128da52aa08bc5890b1e175c6d785b310ed040e1bf8d9c806f36746fa801d803a00dc25540a5868e330c21a84af0a8a36a200ec0371b4610bc0508da7003a369408b8d9b00c245948b08d99014a00fc6c883471986057434782e1020505760d881bd07f5045e6d1842f068e330c6d3801d1b4a45443b390b5047205746cc82db124e045c3478249867a45246c8415d8472099c6d1842f068e330c6d3801d1b4a45443b08771006e36b4050804109ba0ba420e833f22c2175c7dc8daf00be0b7c2d988051b261a3c0ae8910847300746d28da31b4e08e488c8d98847310bc1a38cc322a21d84875821105b61a3c8a18d9f1b5e51b47be82eb227100766d18da708e20d1c66181a1006e00d400b80a100c645846cc801d014a366c18d91431b3e0bac6d78da128da51bc37e8801067a047e1a19436814b02849ac9164803b00dc050806322c236646d18471034210bc1a38cc3006a02946d782ed015a007401f8d91022e366c2e5829107961e546d0411788e20d1c66181a1006a367c1fb8da128da0d0ca3786fd124d02962388347198610cc0d0842f006a0b8c052825b1b2e367c20183f71b2a36840d9837f1b365294a3790e7023d040ea218da0814b0d1c66181a122f100de6d180ab014a0c5c23680ab068e330c01a801701420a4c081866d06360ab415e8d9b1b2e0164106825b1b32367c82483f71b2a06ac6d080b9036600dc16e86b919c2444c389824b04de0d12081c0ab049102962178da3068e330c0528da7020647bc8a1848f1b4a45443b486a5087a00ac6cb82bd0471040e2368da3068e330c21780a51b4e06842198685246602ac6d781031b32045c6d2848d1b5647ac6cd933104930c6c11cd1fb1b3d045e2368da3085e0d1c66180a51b4e10cc0d092330d0a36bc0818d99087e) (q (ReplayFast.packedGroup 6 0xa5c46c42bd85ea478a154c0c700f90a56324867c84eb456c33e426f88f24a9a128c2110d9609ba127c2691a55092e0748172838703a40e1817284930e6447242458c6640ea0dec6530612449a0dcc639187e06160dc86390c76184c31a86310cf219ec5c0896712d614d429b83b507be0f641e78bbb17d206f418483e90ea61cf41c2838704ce504c621826915c6354c9838a13030206145b58b3a8487148c33542398762069210ec5230f4506e631c81b9047230fc31c8c43043a17d42fb85df0c7218ec3188b8112ce25ac5f483cf1d0a14dc0568373040a04642058a1305f617fc3eb8ed5184908762fa85f70bbe18e431d86350c1e0874121867d0a6e2e044b3896b17760ca405682450cae139c100854f093217f43eb87c30b723c8413384c12062091e725839c848b1fbc3fa87c30d2a16e42ff8267060e0e741d48ae2848718e431d8b8107b22eea10ec5f50bee177c31c863b0c6a1834307863106fa087424c92fd0bfa1f5c3e185b904d2090c5c0896712d62b8c1f093091426148c61242438cfa14dc4b3896b15c64c246128ed5142508762fa85f70bbe18e410e853712ce25ac056824309ce3a1a121c6390c1a183c31886570d7a1fbc3fa87c30d2a16dc2fe845f1849087631a867d0a8e15341da84e7043908e631c8637188108760eb9310837b18e454441b98c7218dc2f58c40835b018c24692c282c719b4202415d839e4caa08fd3c50ba104661d7898a822f0ebc1d38170821f0104a324103853a03668c68334814317842fe408d8bbe504a045c72d2355021e23981c10d6100de17c92c8803b02fc1b5401b875e102200bc1cd27d9003606091fe800b003419e80371b3204646c88005003a005c8548d97292652ba00bc3470036001400b801c801b0d1c00d8005003a003400bcd9d01b20b6408b400d806e366400281191b2200740458da1001a366ca498d97042a058a006c08b1b4200dc6cc800d023236441a38cc3003600740578017043a021c6c990e10056365c15382348117007406b8da7006e366400681191b220d1c6618005011a022405782e5296e36bc024869b228a4dba043d2cf22024a1201bcd9f023236441a38cc30036007405780371b2e00ac00282e11b420b546ce83f705b6366c0068017062a0aa46d6804d067a43846c981ab259d01361bd865b029900de00282e11b420b546ce83f705b65202006c005068e330c0068d9905aa0b8416d825b1b3a36846cd8d971b3e0fdca3f400d800a023400e8091068e330c050800d1b420b5ca588d9d1b4e09d40de400d800a0234006401b800a00740698d9d05ae36841698d9b05b236bc16a948b1b31001600e8005003651cc956401b800a0d1c043801d01b2006c6d280370099006e08c8d91068e11ec23c801a810f001401b8da3003a026404b80a1297e022a01bc1191b2200741a3847108fe11f46d392ad003736bc00d8daa800b047c0ae8d99000a003699481191b2200740578097068e330c12782552156365c12f8d9d1b5a035c06985971b4e36546d1810f0fd1001608c8d91000a040c00281191b2206fc6d5811f02ba366400680371b3a0074a2f92ac800b047c0ae8d99001a04646c8801d015e0d1c6618035219a001401590d31b2e0cf411c400d8232364400e80af012e0d1c66180170142016402b8087000600346cd8d93009208741cc92cf0d364a1472a86c70bb6044c88094152395057608f81191b22007405781b907ca057435082430de24d9c6ca415d835a0074057834719860124122800302b9090e1fc8d9e837306e46ce81ad023e090c0ae801d023236440d88d95255a06fc6d5945f023d091600e81191b2206c46ca92ad037e36ac05783471986013c9ab91cf1b4505760dc8d9d035a04646c8801d015e02641a38cc3006a1ac43b190cd27261a6c37e8007009e091420f815c848704646c8801d015e0d1c661805900ae021c6cd8d9306da1c020dcc1ad023e04646c8801d015e0d1c66180d31b2a06c43808d9f067a0fdc01b805900ae202a01bc1191b2200740698d950362035c6d380af01320d1c66180350d621a6c01b804e835b0d1c4018cc2806f10cc01b411f8232364400e80af068e330c6d081ad1b320d0c08f41ad837236740d68da1037b0d1c66190a91b2e00ac00e81191b22035c6d381bd015e00d4a198d9b28de1a7ca6241b9835a0d1c66181b904be09741238d97042a36620dcc01d015e0d1c66181191b2236840de81b926ee36620dcc1ad068e330c0dc802b1b2e08e610a83f0837304646c88da1037a0d1c6618035003a02bc86681ad1b4204646c8801d012e0164001800f1b3606e46cb8217048e08e434d90c5048635b46cc42438686090a123c01d012e0d1c661825d049e366211cc01d015e0d1c0248cc2837306b408c8d911b420d1c661825f037236641a18850837352f40d6cda1035a36640dc801700b2366c10e805b1b4a00740498df6840f150423341b9867a04646c881bd003a02bc1a38cc3006a1ac43b186eb21b206e408c8d91037a00740578347198600d400b80a11b4e4ab406b8d951b3a431c1f3906b1b2651ec84441b9823236440de8347198600d400e80af0d621a6c04c80930122005c24c81b91b3a0364a328d970fe6140c6d141b9868e09d466141ad867a00740578347023e330a0aec5750951046600b80a10242) (ReplayFast.packedGroup 6 0xc242ef939b0849028e0c7809306ee3c5c019885b115e028c2d68033045a221c2ee82291232010401f803d0d9a345c6af862b0c46251c1b8863722fd028e0c78093115e0ddc78b803301461b844a38fe10fde1cac8838e7911f11b86326934e814724640c78093115e0ddc78b803310b616b4184864d01460cd439987f92736194a051c041007e0c7c309935c812700cc370895110b6235c0518093008200f4390884f06361fda427c03311ae1c84457832110b608a47ee92290e52251c39a863f047e0d2c1da86431c9e12c44274721806624dc0c7865b0066216c48c80a30126010c020803f06360c249148721128d24c62f0842491e71994479476186421d82414c08100951c8611f8ea11f02134c7c346e18e42063a209c1b503bd06562a0935a831f24647fc89a5136e075c01f804106ce0ed478b8631006624dc0c7841309ce256a0c7c1d70066246407d810b115e20a449883eb0a461d4c370872b1daa06540c79073066e252c036815711f20c7c4cd8886936f00fc01e898b02a526964c5803311ae00fc01e815101f63fe478b863b26a622ba4c5c4f3128525ce2f58ebe92d7097c6a14967897e40724aad22320a64a324a4c62f073633ba1acc3a7079613ec1ac49278a7221ca489d40705f1244631b863b14b1168e31586270c5a169c97a85a2882700f420948db8b9e17541798cee8df70bc437d48d9995e49b2464c5eb1a1923169a087d58faa17fa448c0cd209521fe9dc84c7213921d62ae82150ae51f7623087dc90a721d4429487782b638ca43acdc9030e05f46dc48579c1e061c798485180aa016c6e3483d8a1e50a2412c3a9073901ce2378461094a446c039482180b2015402d8df28987130c01248158c724442407ca3d060e29ca2a3c02d03064aa201bc67d0a9600dc2a3480d8c6e38e216dcb2918424a2c9ca421184220b6c138480b8b924fd43df48078bb6158c13f85d0848f091c1d24805891e4fba401c16f01f3130c07c480180ba0b14448477f80c21dfa3fec05721c51fce0e683971e9d1fae2b181068fd3322432847e587961f4e1d3839c8f9b04140d147cb9fde50847cc45c38c52170c28d47c78cf6341c33e47bf805202e402447bd80b20b4c3b147af8796006a3d6d10d04c91e96140941286c3056c1b047738452441a3a3c3b114221dcc1d489eb0cce274c31983ad13ee1d1c502849d0c0a49b43ef851f0eb2288c1f483b713c20ed43d0c64b0a6619f23cac52720691e3613f82268eeb0f7c89d4773876228a23b7c6670c661ec2300c3b723ee18023b6c1cf02e91d9e1db909b0e051d8631d93948ebb18c473d474b8bd648aa348c0b70d211d2602e82c48e8f0c244d945ef8bde48aa392c15b270641ca389c7130ddd1c86327837a80eb02fc186807503c91c4e86c85508e2302c48e3469188c211bc34847098cce0edc8724703876e5112380c18719190b8617082dd1ef5095e809825705ee504a37ed3010a291bee313862d23cd1bd607894b48dbb127461646db88521244216920b1d51041e08380248af306bc2bc43c58abe0f1201bc0d5006d088606082208db30ea441241f9875e07e2367c51f10791b3612f8c668d9701645c746bd8406512a35ac02320c5161605385848d1711dc6a245a18b42529a342c0d723e116962af85a48c0702c4a2a45cd804e1c922e4c17d28310f36020941c83870dcc1e64197832e070a2dac055288105e60e581788b67032c03c430b87b60c2a2cfc03d21390a0e19782828b33199463b44fd875613f22cbc63325a9165631892548b2718e4800458d8c8a39ba2c5c10b2769162631987c68b0b0f449514583874e42122bec32b226d144e06380788683031c1a0415d8a2605722bcc0b31db915460db89e28a8b07bc205452f852e26da28ec399012a025c9f38e0301d24402281c2f30b964922277c52b0f4a1baa17ac2f504a9098e1318b4e89ab1ffc8799444885f191475a934d1abe0bdc6b643dd897e23aa1a8c24d044d098e596842f16ae13545a08a4b09de10bc5ab864109ee0f7432e8b1f04c60c242ef908f076a0fa43aa87370f7216ac2c18b5284c70d442998b49096a292c277842f16ae149c58f84b104c616ac5a94263861208fc28187bf0f7a1ee4384878d0fb2098c27084370c05140e320841f0b0913be217864316ad1376671860489b3190c1ee44d5a0422c12257c4f1099512a68108120892f13c4810848ba636476c2654119875e49ec08c448390fe1942236c4f311d5119e290815b243d10be1a8853316922d0431c8d190c62194c3f787b10a3e2cda212d2b30ca5107607d936886a313cc2a5835104062c7a1a8c54709320d442a3854b088e23144648037083a3f9c5ab441d91922314223854b0a8e00dc33c86351d4e107201bc489006d10767ff854a86a3393c33e867f16ae18d42ef835088370f7c99744178a663f9a20ac447080712ac2a343fd8c5a0ca4195817127ed0fee2a7904102990fc60368523204a0a921e2c5eb2456175c2ed8d76870b0eac0b6909486ff44fc2a7436d879617ac847436b86ee3fe215fc211057d0d8e1848fc086c3112480f85b685f30be433e435987960be49314355874e351a1a8d2e50bf90d1e0d581a307564fc21a2c1b103bd0d0e2c88f2e867f192429a85f50cf10be620384051a0e19ea177c17102ee073c28a42e980ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1536a26854c969f1dfc33d4b3791ca2cdc33e4b498a6e17e433f4b418a6e19f259bc8c327cd2cb61d5832907b205949c6937086ff042c0fb84f306fe06aa493c16d242e249c1b68458963f177c9974b058c8600dc7f3401784ea005c33e4abd8c5239ba52cca5903da45d4056409388da042c27981f70a9e152c472809294d336240b9833124d1251e299894690ff032403e4033806621fa3bfc0330efd244e019891286b300cc1ac4037806600da52dc03321391f1e01987c6820f00cc08343fd80660ff208cc03302310be601982f8835b00cc0d64a59806649f200fc033003d292e01993d4925b00cc49649c1806627024fbc0331d2527ae0198a5a93c700cca0349b78066341a27ec03309f926960198ecc933700cc9ec498d806637da4c5c033277925f60198f9c92b700cc9834951806633c2435c03310d525360199190929700cc650493d80664b12401c033253d1fae0198df08fab00cc91b41ed806607b23dbc03324611cde01990588d2f00cc8ef40ad806602b2012c033004916a6019901a8a4b1f0c3db44178a66105a28cd05d0b510fae90e851883030c9c38183b70d2e42641f580e5030205843698524882b14cc35d84150c4a3c02344c4f703ee153a148c2910d120bc433d46698abe4ffa32ac527115d185e0ad806d032518563128457107a47d22e8c5f11fcd171632491ae8b2b032c25544e3a7d244ca0cac1952141105e4c693250b8a2532171c5650c5d0b6e01987d50e6e0b8c25f940d214213d427388f5082e156c678862f0c960b6c610865516e10b6e39b82e3214213d416d85d118250b6e019841705b60b8c47a8737214213d43ea84bf0ab633c4317864b06f6138c2ec940d09ce19a44ff8b29180a165c1148eab00fe165456c45d180661fb43c582e311ea1cdc20b8cf10faa428427386170c1a174414380251f46200c2938e688ba300cc20b82db05c623d439b90a109ea1f5425f855b19e218bc325837b0bb217443388fc3251a185464347d58e6e0b8c25f940d12951cde17184170cc61cdc3e78c1f0066190c25f88f50fd633c431747cf8c8613c435d473785c61cdc201c4bf0a6613cc2238f0108051cde019841705c623d416d894b0fd612fc0838cf11da618bc32585ad06f632da35dc0330a6638ec01b83da8c2b32d446184db20ba32c22f4c6190c1a4e522e0c5eb24850f6e299867886db176c92d42e38cca305433282e30c86306c1ed85df06d90f6e17186230cca198c60c841707b602ac14292ae87b700cc33286631832105c1718623244e2b5c16d8bd70c86306c3258b6f0c92305c49f893d128218342f485c10cfe14dc05680af060e0f6c1b6865315720b941de85e30fde1fe435d86b10e2e1d643c486eb07de12942ec85d104ce0a8403681de8b8319943318c19082e0b8c311922715ae0b6c5eb86430b82306a2f4c6650cc6306420b82e30c46489c56b82db17ae190c60d85350cfe17061da83da8b2b01b464043db8c1a3c7a171c6650cc6306420b835505c614d48fa435587b60d2e2f9867a85c719942ca8c1b05c619943318c190bd6305c2ef90210cca0b6c5eb8b6f14f2185418487d51c7d0b8e01986650b2a306c4a08fe7211e14dc05680af0cca105c1ec8b6f076a302c16d8bd706aa199416d8bd7127e24f433186190c1a0fa43aa87570e6e1a541a6834b0bfe181408882e308ea1aec53c87cf047e17a22cac66505b62f5c3318c19082e183432987f90eb20db42ef86790cf60ed41f4830715ae176c14094290ba50db6306866505b62f5c2128355861229e216dc033082e198c3068665074e0f2c6a485c105b614cc29b853518320d5460d836d0cf6177c2f980ad084a08146c7436d8b820b6c29983550cca105c313864b0c921f945b78c17202629e42d6823f193d0b6e33282db18290d5601986650cc630642e084170796352430a8d7306da423c1ba8b27182e177c53c8b6f0e9e2b5c47e86d885b7170420b853912960d541bc82da86ab00cc1e58d4906b20d5498e8627258a0a143f242db8c320dcc2ca84e7214203ec16d459580660dcc20b83a7079635242e085390a76252c334895108120bec52d895b0b2a1ccc5b88ad9165246ac53d495b8c322cbc5408adb242a08b4397871b0d2a3c6c2ff808d84ce02324a8c03303fe051c0568cc1227616b24a5c663183d170620b83cb0cfe0e9c6d986630cca49442e08c19128f394c46146c1879e1b0220bc667082e2c2249bc5330a95105e4a38667126e105c5d849478cce2eb249bc6650cce2eac33484bf126e39842738bad128714cc7da8f5d216524de3328667175603ec4838bac882f00cc3328667175614cc47d8643082e13c401b493187560ec455e44c3806625344be827d098524662f58ea891f3148490f48d78a662f62457c665206501061cc8174807f194495888a6806700cc0208379131600fa443c5531ce100fe01f8942909f0c8407d9394807b0ebc87440339e2e500c31c8943008200f442786bd06e603ec01988af26a6235a42dcd411a6209646ac41e78c762ae20f0c305157102060f3808103c1213e279803f808200fc01e820302a51c862ec866e8dc3096c75046cd8bc2436a0d1c4f908ad063e2ee903881470edc7ac9014812706946e881a2808718dc4984041831e024c1bb80331232010c0208f1710b6028c32685590b52) (ReplayFast.packedGroup 6 0x1cf4331863111d642842598f571bae1f8c1db8703202a494c2aa8e9301be0afa1a6c4e70c76194c3f7873d10be08a42ee87f90eb20ec46ab872b1b6203ec19087ed0e6a198c47590a112be20947ab91108303193c2d64101820206040d284f30c76194c3f786630c62444420a834d08d7272428f89cc869b3b5470141818202225c331846b0c76194c3fa86950f761fbc39e86632222445459488f50cbe055c0b68703177a0d3458541018c76225c32987f90eb21fb439a87ef0e7a1cac33186310642217c6d8822901f61b0c0d28907281a3ccc4fc81011daa14840c48dcd03022ecc25b882515b90406312885f04520c8431d86530fda1cd43fa86950fe218c40808835105a27944128d3b137520d6479849d106a279c80b882513791b0e31d88970ca61fbc31886c319962d4c532863b0ca61fbc3fc87590fea1eec39e8631110e341c32488391daa14844ac8181176a253461648398c76194c3f88631020220e450589e911e628744a6c4bf0cbe05bc4a64a65942a3b5461346c3912e05ec08086c3177a063c1dd46c3912e18ec329817b0202332c3fa86950f7629941dd8f57175a23d43614a658c76194c0bd810119961fd434a87bb0bba29949928f5694cb0ec44af865f02da2eb4361cbb5069b221c4538bc90bbe1924532410190be18ec32987ef0e5636c401883210fda1cd439e8d91076e1c0c7838e93069a039410682310d86040258ac37f012504461de8111069924ae3248d970c5d225e753892b0c76194c3f78bd3162a13a458b89f1112e2f8258ac63b0ca61fc43f7863119962c5425f8d311daa14845f14d3193de23cc4f9415189e605444488d30962b1caca068b1501f63b546d889c497a72c4c4f6889717a52c56a0680fb1b622c520a8c4f3099605540a884c103e20482753c92b0c76404432887ef0cc618c483e87b0925724ac0d2c1a51cf30eac04941a583ee042c27981a5251a3e249ed492ba02218ec3288bd917ca24ac3fa86950fde1cf43f8863111e62fcc35a865f02ae05b40128ba5064e0e2c1338269159a0ec42ee8233058e2b0617d8d0a8cbf12fc32f4a65897e1ad436d8025214e3b12412c5a90c5a39e413e82371dfe2092051cfdd01463a4c8d58ac0814728ec0518a649d2718ec7ee869304b23ab2746c30515913a1e331890c9cf7148c22fc06d08bd11ae83b931888bf127423540a19216117c0504e798b5209f499f4e71831212da501c7f50ed61fc421c82db14061e8a6e3c4f31b8d225e3198ed48987225c261480180c220022a3c0b70a8d14be058852e9a9f12346a743838c520e0a71cc0c11c7138560608e149b2f189c6cb4041839a0102428c66304c51bee02b88508deb0e5437d435f86be1bd2737c66708cd39a633192ea87fb00d4866432d865a0ff26f1c5231bc50c2e053830a85070084141442f8b5610ba174c2fb05d1397605f9474801b06d40064109817e0422729d3f12165392e28f8ef89c77176c755472381761c8a71cc471285938560da81e2916b199c45a4e058bb24f224fbc4fb13ed221e31e888695830edc5604e038a422cca6ffc6251579338e6188a0e917f22fc22c80a924f2338a6cbc62d1b2e3ed26fdc4c70c5d37de781890c9beb183432892dd269234ee3fc87590fea1a541838d3b21b537c66188a210a3e283a618c5210a4630c26e8ca270a4630da4a1c9431f6537260fe93f301d234225afc6670cc62d7a6e3c10b210e410435e431d85760c72529c63b14a536e63328663152a36be32486ba9b5b0f2c14a4dab8cca198c5104da99b4e26b428f89ae9b4f148c2908a82999718ec192481f82aa039c0a941d183a6074433e4445888a207c6658ec89b4b27742918b7a9b4741e45424a258a4628926d0c3b127ad367e28f8c528dfb188c37e4d9d845a29da6cdcad30a3e2b5a6cccb230a3e2c9a6cbc5330fe619f24a3c3a70c920f2c2c1894724c619ec534c1cf14d13656291852116f1364e1168d049b2309a4783413b827605042034d8fa34a3492678c56919e11bf631485330dfa0f6a6b9c6390c6e2cfa6a3d19d23aa19e26a2d41323a617c422b49eb8c6e30a2102c9eb040a0eb42044d3586e60da252fc559242526a64d48a5f02b629b2082c64b171e19ec17b837081f3041407c4d198b523462698d43902a934962ac8cb09a33041ca064d0f8a42148c617411fa5d2047a683ca250a4630d2678c4c50c5d2d062ae810687c3192c1f08b4099c721cc24688be8ba7505c2e94cdd89e6445a661d04b029522fe25f88be99830ebc0d54cb7897e18ba65ac15b24b132c62d48a4a99430da4098837087af0f7c05643d587aa0f5c0564c9f83aa02b2644ce85092a33aa360c3730d81301e25a87258a421c9207cc16b01f117de2fb85f50159300e1e78c0296af25f4317418b83160a924fccb5713f227f2501cc070a46280a44dc7351d5906560ca889a990313cc6404c8783fa006a08cc1fd11d204647444c8183ee06ac0d2931502f2053228cc519245531d6290826918e931de971828e98eb112425a815b1e2a142a639c5371eb90dfe1d5837e8f2f1e5c2854c678a663f7a61fc3cf19d60dcc00f840a9807192c1b982f8971f1a6433d4b7d861229da225c64b08952dae2d484ca806f00dc33c4943897e250a5abc5210a46300a4fcc51f13f127564ea852116dd2d4e4ff85231809)) (q (ReplayFast.packedGroup 6 0x27f42748a1294431fc43f7863111e63b5460c84e9188526068ec89810f6102860508a24807f19443f890cf13f200fc67189bd1d2a275a01fc6310a4623cc01f8a1f0bc228820f7c1ef03fe3a7a764c537015901d616b83e700e917b613f880723a617b422b4d239a4617ca75fc2db16a62432234c52308d13abe0518ebf18d2309e59b85f292e7156c757897295cb20d46d8846a942b1834985445f8ca61fbc3bb911105b613a46138a1508be2b9275fc0a3030306046344eb18a463f5a3c6cb370f193abe2c79047132d373e184804287ef4ae41fb839c94333ac45da41f183e23d740e983fa901f373c4074a079426286481a8a06890718e4241444789e6111a1a5c091013a0c6c77e4227844e18ba147c34b051d3ab6030805d0122027476c4227844e16a2755c5eb28253a7e98785f0930702a422c4211a15e43b410842a98552260c2a74e7d828650e2734c489090e19fa6aac9b3150e01b451e4d3f902234fc12c8d548a33157c28c4dcf86123a7a2f9c55b0bb219242f58518853f0a7c9c38e968be317cc2f880ac9b9319242ec85eb0e9641743344327864e39f2471c2690e73373c4718e68834f07f46e48739034d0a46971829087a30f4489d4ea78892380a74fc30515a13a4e21f91d2925712fc37e892a94a7294c511851f1421294e29185211865276631c8a5288cf18c430886390c764e2c5ad846713b1382631892fa86c3154c1b04e03921614949a04df582b6285a6ebcdd7171218f45cd4dd78c7e19046274dcd8bb2094c59b88749b7b16b46344d9f860a10925a4c0a902e10f4e05380a907a62d226c8c585257535ae845917c90e321c42fc4d659456148c61d4599889216626adc49d141517562ea85cf0be64aea6abc6670cc62f422a6c54d02e5350e81690b10cf535061f18b8e8a9b073c2a6434b851241fc1a54739a7ce1ce40e7867e9a6705d40e681cf0cf934c62f885ce887b00ac21e46af88ae50a461b468d80e21a3435743eb8f420f84299889707be49041f54d238bd6192448c82bd0cf534866118c090892306a68dc52300da359266bd289233a173a665d3c31d3d17be2af85ef257617520d4c1a900f6025439c4c5f860e0fc2624d00b184130de2f8867e986b19943338bc6859f0b1416785db23cd12b68af84ac98633bec2a74c05890e12aa5fdc06d05492f4e24e8a849767356c7e784331f91280e5018fea96ef41748ce8996966f50cc1a1941294e329c469e4b0b84d22032567c687229e02c47044a65a0ba482c2eb42d5a01238bc7ea90031f563cfc0da847300aa0b5401c8a6494e33e3c2198f9292d741742c78996929f0bcc144494192823fc4699825d1ec925067c3896b1e9924ce6998f7708663dca445cf6b08663db2415c94f126623ec445882b1b7a2502532c0b3217d0a667a28de105323dea513ca271a8210c469f4a27886a10dc7cf42a79a863e842198fa482bf0a9c0af4a0f8052009c0024a0d81720792501cecf1ad527ce06b921a80d7348c0358cd693df35ac7f484331fc527a68ea919d1fcd279e17685f893cb348c68d8d2093af30942908a069393130459b49c79b3e30d24decd0f1419263e4c789bb8a3e148c50e498f941626062908c2c92bf221c613446b88d6148c701495992b2148c28f89bc92b326ec2908adc929b2534291851f13cd25365d9852113c9249e31c81850a42147c50345558aaa2f8c29089ee91bf0f84325889b0a660f6c1f5848f08b1226e1ec87a0912f192c1ed418ba24a0c0c116818a8d77148428f8a0a8203097c1fe40a3814604040ac86ba90d7069435dc0a3172a04060518101034a1aec20188359b2a275c28f89da8d77028c08084f30cc618c488886110c6a18e435d88df16ee2e043ca80368ddb51dc3764101814604046d292070cbe055c0b6900f170618e432887ef0e7a1cac6d28b7b16062dc45ae924b1cfe441c1338ab7045217741d882c7093a3ff2080c663020105be807890c820318c43d187f12516194a051c10104c60c840b7863b272a03ec32987f1014618c40d28907186221aa0b7d3190cca040413183210c7605bc9ca80fb0146241ca0682db188618942748df4814720d4080816f04c618ec32987ef0e561fe43ac87ed0e6a1cf40518acf235629c241ac10102de0eec6e881010c7605bc32987ef07761ddc98c8af505b6289c22f8c36904b018402e92f882df05bc31d86530fde1cac08082631b6203ec42f8229064220d43f687350fe218c42798907281a21ac61893190cca250c4c0882490d7283c4798a2082df040461b81010c76194c3f788350fe218c44798a270a46393498c82db1e46263c6248c55179612fc32f895102de280c4358c5e906b069441a81010bba18ec32987f90eb21fbc39e87f10762098c42f82291aae30dc31888f31796249c62a4839893a4a8241ac101034a2fea416d3151a791f8e114885e8d87226c3f645558a46147c4f9434d876e442a0a8c8f51e0504060a881010c760afc32987ef0c6206941a68ed5139613a44e3434d966213a459142bfa1262ca20a8c101057e0d3431d86530fde1cac6d880fb0c9e0dec0a8434d8c76194c3f7872b1b6203ec27390a1069a18ec32987f10fde18c476a88f314390d3660284e9184d0afe44b8101034a139c331834d07764c6431d86530fde1cac6d880fb10be00c419087ed0e6a) (q (ReplayFast.packedGroup 6 0x12fc44b87a10a66090428a83df091e07b2120c8970f4209041ef922480e702dc03941c38a621154461403f807e139c0c082f303860d4a179c0490c963b8c179835383020d4c7b3803d06d241f46e889c71b9e368a1b4d1110c7218dc6234353807e139c0c0804911be0f84082894306a63064888863913d50d4e31880a10ca6184431c8637030a285c5df8cb51899028631887f1144223cc4fe403f807e195c3fa86950f761fbc3e181810c620d4c05083690cc624345a9895f1a0d0da66e88e4d176d02860508dd1121a199c5e54353807e195c0c080490c963b8c17983530fe218c467188f318a90bce19489d1048f24b465b403f8092060446f83e109e604144a1890d124e00fa082c64b06520f649978105171e046c179824686cf18bc5a084ca86a718c432b83530fdd028633180a112190d5e7918c1e86a726045054351907a173a192c5cf107a1a020f0c8111a7e34b20e1c8bf214100f602486c1007906a61938d24807b00f40d48049064a070c18880790bba0eb416680610ab219340b1897d1caa07820e1c3250ab200f40d4804903864fac19392ef1a490cb64298dc3198a14b42224325807a06a402483cf0c9633ac176869882c709f4658403d809200f41e78ceb064a102c0b18d5f0b220d9c3c8812f0246132a195c8f51e3a37da193c32b06a10a363268843051a40b463b80ab1579070e326832907923ee47e5884312aa3a0a01ec1c3031e070c1d781a9009200f41dd83cf0c9633ac5c7866f1a86027417b897d064d00f61d7803d11d2321c1a783c906ae0d4c858866f064f159c11341c3864a06a402481c3079e192c6758e8519122e3c17c840b05ee41541968368864b0dcc02442f984060dcc20541f9937630620f0c3f323f60da20d4c1810092069e634855b261e25ac65885eb21a905be1e7864b05f10126024872310d64c140f087230092069c1dd8b5f0352481c0b741a983c21c8c02481a716060eec80786570cbe1fbc0ab873d16ba2e5473f8ab6834f1c8c024886b206e07e420a81a703fa0ebc2b384c9098a42549f981a9227e4a0499e8d69190e19d431741f980921c8c192886a83cf25444c585a9004a13246d041e183ce1ebc0f080490e4607e431d83bb1f664dec88841f980921c8c43587af03c218ec1dd86530fde1cf432f8157206e0c9c9a980fb03ea330403d928103f20ed44048a62864f098c51f8327145d069e7449087090e07f461884ab190e032c33b81a6882b01243fb841510d51fde32787f6909f099ca0941e180920784391886b0f5e213c982863b0c62194c3f787f10e5646ac40d484f83c218ec43f84e7109e428243fc0490e461ebc43581e1260a364c43583bb157e18ec1d78def01f642540ab866f10120ed40fa84092502330240dcaeb11e62b7a391c64f18d2309c2d643258e4640da0f0c049064a21ac982863b0f5e2cd438581e115551ebe0d28048882b07f420a824113e600f40a0913f27e51c8e0fe83af07961ebc618813b27e64b4406487e5062e189ca0243258092193c63487230b5a0c9447e8d22864b193c3fb82bf06491fde63485ad08cf17642334723809217ce2ec9036864b0c945944467867e17ac324874b07b6115a1b7ce8704c5012602481e78bba41b4757406b85b64c62024c06b094e01241b785f310fe0bec0f38467156e2dec4ee8b71045a12740368dda88cf139c31d86530fde1cac8d5891083cf2cd4581870b03cd0dbe03587230092119c1b7881a8e47119c024806b0e45119e035846700911c8e32b90a30e4517ce024806b0be61fdc40d88d9122326fc55b8adf0a4618ec9a9931901f619948508aea91b301ac2538305045a3d6c7b18c9311b22dc45a9931891b3324c24e84371d2a349c09e90a09037129c32b87ef0e561c8c4df8ab715b22b7c29191a9093a32f23fbc4a70c6241dc59a870b11b20c14555470b893a2ca22f9c06b0092139c32b87ef0e561c2c391836f89ce195c3f7806b094e18c44df8ab715b22b7c2918ed52632127457a8cb3197e2cdc2f9836e8e4708b48d58da50b2d1c2e27384679d7e0c965558b35093a48ea024c04900d6368c52483250cca183430c939501f642845484325a632295a024c06b09ce119c4ec81490cae1fd434a84a71b463abc1f2864f0e4616b42ba8a491cc2165c4868ebf064a00c45e985fd18e2181405d80490e161a6c65290c528664ce464e4723894e368c4868ebf17a632fa233c4a71b46243475f8bd31965095659d815b139501ae7578fdf19ba121c25580d7019634bc7578cdd1fbe121c25580d10d7a03ec29384f31d9a01ac6d789471f66119c572406b9d9a3abc66e8fdf090e12ac04b80d101ae1c8c35e80fb019602bc24c82030c9e16b412a87f700d624443298ab90fde1fd439587770d2a269c2fe935306760b64a129389198d1c8e7578cdd1fbe121c25580d109e61af407d80cb01ae12641f2864f0cae1fd434a8a4f132217f416c87230b5a24ac40d8daf128e3ecc4a6890c9257214449547239ef238bc6c6829b0e45293e32b87ef0eee1cac7578c690bb22cdc9288941134e206c5274ae58ca61fbc3958ae522213b36757864f1b9331a42ec8dc8925724ac73dcaff08d6433a6e4c5ad24a237224d3ca45145e290c73d89a69d2b30b45bd86bb2631338e3f888f30fde3b5450e4c1993ae289627489f893fb) (ReplayFast.packedGroup 6 0x177c2ff83db0bbe2c942d18a770b56304c0868ad5061217d69828bd48b4f1cbc34a85ff061241b45ea410d9b3e043492245a3964a1464326855907b617d42f585a312660ca41ec84291e42169c42191690656362479e493395aa0f6c2f5891198222ea453b86c3860a24322d1c5191276363a28cc51915aa29dc3618911182624cc5ea8b25045a2db48d5872f0e363c6c133830507b617d42f58c11121a2ea43f284290b4524ce56a8a77060a19145b683db05b62c942588633045a46ac9d4872f0e661cac5d4871b0cd61d4c2f583bb031627ea488c51915aa0f6c2ef944f1b3e29da361c51915aa0f6c2ef85ab14ee304ca278d9e8a332db428c85ab18264e3c3f7872b0d8608a47ee8b248d8714642d5803d182514665b6855907b6345c8d28229164a217c60986451fea297a1edcb2512222b541ed85d92826099c361864d0a3229dc11b822d060a3c6c9e887050e3124461ed89330c922442499c3db100e24ec69247cd934a1f32488c5db1c8e50cc28c43db94ee0f6c5ea8ceb0d871b0c3248ec5239e19e2361cb6d164a08dc3248d0d0cf6304c1da86c3271d0f6e18483e512760b6c3248d0d1826028c4888ad511f23aa4606853525260f6c1f08775076a302c4ad8f410a4227ea495c62f04fa16a2488c64918222c9448688f91751243611693df231a4f3a47cc3d90cf523a6219886491bf24cc69c8437086234b246ccfe51cd922fe68a84311a21226e78484351e21225e6938f5f086a3d9243fc5ab0ef121c619f83e10eea02b2435c23300492196507804a90a718bc82f882b81ea2632027c0b9009d206e01d805b08ee1d8a408c5ab1a2d1a661a186989013316c5c8823f152d1fde21687f69003096c12c8d6300a23eea3fbcb9b16ea2e2420f83ad06f616b47f147af821639e40fb81aa8f2f025c04a83e2816b02d43de46e1845200f21cbc397253111f6363875f09b611f47b883ec8bd317a4370879704b234fc2698cf48f2f34b42698cf28dc3204412f825d1d31071e0e381c91c9d17a62f484d31d3a1b8467b475d9c9e423c29b85f08eab0c244dc47498b1e1c8e9b684288dfb1adc519830714d51ade1848e8c853f0c0c14f46b58bd6146234cd08f057a3f9a340c0ab22a9155e5b68557175119a6175908e8bdb10c46ac45e99a7e3d7a2bec6430afa35022c8c2f51e5e423a2bec0a90a6e14b22b9ce3d0675159e24a86b68ac33e3c23e8f968aab18cc9e9454d84fa357213bc27d04ed14c629380368a5b21c47f345259ab627fa082c3e111360412241c64b0aca120a28ec9670496503228ac5531c95143e287853c89fb14942dc44c5897e4792249c69524890d9e9769244842b12fc4be8366823f085408f4483898a2d5a22fc3a92389111629193ac883b17ac33444198a4e39ba0b7c3ad02dd0f2632583c887e70ca41ec924e87af39e497943c987b23402030c0610e910e0e24884930cfd0dfe839841d26f90a1e14384fc86e337a42bd8e1c850f0a1c4fb436987c2192c2f88679265e14d41eb43538c621d4c3aa8a150f610cb6332866318850c9e4a68a19056b1bf46cb8cb6851b18e458b428389f2411a140c5e90eb909de2b08326849b18a46a74205891e0e0a0fcc66511f106a60488204834f14843cb40418a3a010209dc3af210e04ec9f94177a082337208ec2810db236ca08cc1472141043630987d70e564852024c4f30091028618282a48093042c08c80490d79006e0fa801a80934fe409e93f2807b027c0c78049007e156404f803d1d5a3494193826714960fcc050811d1f6604344c7890d049a193431882bf06ae44443d9866b0c1e18e43e087450b722ef42ef91cd21aa2af41da8418821b00fc2ac809f009200f47568d2500460fcc08e817714961314259832704ee09342ee897d0c9a37ec0508fb3067a18c41f0833f0cde00dc0568abd056a149c05782010cee0fec650810d065a281c31c84830ca6145488741638216320208ec55902c606a2050c55907e617b4692409f809200fc2ac81a706a60284146832709ce11147d9803d062a18c46928091013e412c255811d1e061e8c88890830c720afc5de8801279e219208ec09f162a0ecc41584290cde15ac26f40a180923b8c1ec803f0ab211140d386311a4a0c9c13380a106ae07e41dd8f6708be1ecc30787c1163e16e2050c04907b200fc3268ee31a4a0934680832906e204b408e8ca11e4215646fd84c109ce11140d3833d162a0cfc949854d00fe02842a782830bbe12640578369065a36aa1a9c049007e069c1a9837f1f660a3401e86570fde1cac3f883150792243458a84f312b201fc6ee437f8092111401f4353809200fc3268559065232dc7908ee307b2195c3fc87590fea1a540d3803d062a34946fd84c5049a32844a0852d121a0d4c1bf937a8a5b36e47b34515812602820fcc3bb03f1028660c89270142194a222c8f5097e10562be8d2487e723d425f8a4a86a70c544fc855512b211ac80b8307096e127472f8f65031208b44d6432b875646d201fc03f031e06041a9803f07760124325864f0b5a0cac273824708b6042c47586290ae619b44e49094848f23d44be8246865706041a9803f07760124325865706561fbc3f8872b12fa091c7d983c8848f1ad412343c98c6224347ab911510364f3c9bd43698c624bf21a9c03f05e7063c58a424191ea)))) (q (q (ReplayFast.packedGroup 6 0x35c7bf82d90bbe034469e80cb1bc2009c02a80af05d20dfc1fe83bd8ade4efa1c0c4c91cad0dfe02a8d3d004e35441fe42e981aa3c640658de101ae3dfc0688095012e06d40d981af03623e5c7c68ee11d4614fc37f815d251a14441b291d702520f6491181ab220219b467785690ba60ba44418d5114750b3643a8ff4850b190c7f391e30cf5090637580bb06120792107c6472765066e322865c82df200c5a7416591b233a203bc1b30d61006603b8bcf003201261d49270803300646b28a9d16aa18cc57c8019145601245ff8303045a059489281d718c213cc49b8c5b0cca0fc461d416595f22d5431987530e56485430c87b0803331845aa8241059a316c332863300ee2f3c1d58c4f096a05bc00c91c51e7a055c293921e803309041668c5b02de0ed462784b50cca01245ff863300ee2f3c1d5817b133220ec4ce8b9b1bae0ef4190819b073e0e740b28157041e0a14830801901f6149c61b8a58841f319492c8c3a833709040248bff17360ef41da8dd7059a316c62784b500ee05ec4cc883b0c4e19f4293816f00330c843328633033619ac3ff9061115e1044399908b066a141c107803100310b361da8077179e50443169274848301245ff863300ee2f3c0b7824118b60b3495a8af90a66130a166c077179e198c20b8c64848319940248bff02de09141848a9c82df0b3461d407780922ffc5aa841900ee2e6c1db816f0762318461d8241059b147c7d68c5a848318cc33387ff21ca19ac87981d707a505be6308a2b00922ffc03b8b9b1aca0b34381815702b6316c299887280ef0df403b816f145609042908c6107d6316a120c16f145601dc632864b16aa0c8c31986671876418407d8c61056a503462d81a7896632d20b7c077187605bc630851f0482316a0b7c04917fe10641d88b550c66199c33587330e8a05bc1bf90e482df199c03b8c6518762d5431987ff2116192c1da8c6107ee24e433e40778d8228ac03b83b50832176c5aa899d18c20da410084f3126e111c627867718b630ec6b281a680ef01dc3608b550646199c515816f0e5a0b34925815702b6316c6e290610ef6060c25f851b087e11a461d42cd96aa18cc33391b880ef01dc3608a2b02df31843258b550f4219f46278c5b0a4e12d4290815b02de141a03bc2670832176c5aa899d07021cb446783b1116a08a463082cd00ee0da2467c64b18c228ac5aa863307ee19f462d8c4f0a4e12d40fc472d8d8228ac2908c6107ee316a360d3a50833106457c872d16a9106657c8b5500922ffc1838c3b18c2147c62d8533097e145c0ab8f2507ef01245ff83b5076e1e845cd437f83ae0dfa1e9c73306fd069e0ad84b526fa1d0c3ce90230a0e142c6328527087e5332024d305009105be846937c809331840b7925118ce316c62784b5009228ac5aa8633179e10647ef40a1a35608b4397871b014105be6338c5b189e12d40b78b9b16aa0c8457c8049145619b42ec8c651876112403683d318ea2f3c1fb858303ae055c0d343f7a63a160c1e581730812008c19883f680930124630416f8d8205ba396c911116905be4868bcf16aa18cc6b286670e5a05bc57c890d179e2d5419188ce9273149c62d86cf189d24d61338e930a1524ce1168f1a82df26741b9816e922308b454e490d8c963ee49749052919f485454e47db817246c212ecfa51f9e09746c245e98bd225023d2ca87167208b4570474f890e327a39dcb1b060e2aaa376c05923d10a9e51382a68db30e9c1948ec718051a4e8a38ea48beb18c4335902b2221178e76090728b7323f471d45a78ab216ac32292131ada02ac17b84291d69155e11f8556823b0ea408e8b8e8aaf46ac1818dbe892717641dd43db8c860dd41ac418b964a062c5ea83db16da192c2498ba906e60d62249c18b17aa0f6c5b6837314ee062c5ea83db16da33ac2ef893b02de2b549e784930e5d0f6e2ab83db15a9155e0c585f4823b23f408e43db87b6303c53b8519860a08fc6df91aa88c70c0c486418b94ee169c2318c1107b6303c2ab8ad5060e010c60986430bc2154c31982db06ce1d3c2ff8b6d0fae1f7c19483d90e2e1d645c7818b0a324a522d3c55715aa118c48845578aae29da2d1c0a3237620322abc5dd08c630441ed8c0f0bc218cc16d83090bfe1f5c3ef90390e561ec43ac89fb26c6062492d90731751118e1ed8c0f08c6155c60986370ca61fbc3fa872b0d2a436c56a85ad18d208a442f910716da0fcc5d4455796fa29dc2ab826708c618cc16d85a315aa36741b390db0fae1f7c38b872b0eb246ac883818b16da2ea419589fa8b470f6c607836d175218041b58b6c8aaf118c53b83090aae1f6c3ab45578bb2168c56a8a7720720c241f483b51c9e1b642ab90211819168e2318d9d201a1c7c3ef90da88c717641ed8c0f127224d416d85df2826099c2f285e30b462b5418384631826423c1da83e90ea619bc39e8391239a2ea2231c3070c6e194c888869315721fbc3fc87170eb20a8425b80b308c61bb22d1c7a51752504c13383db181e29dc2d183b5211e304c2d68fe118d21fbc11488ce8b471cec8e64519875627ea1edc3db0bbe146459285a314ee16ac609810d15aa24cc3eb87d90f861fc4329860f0bd630442dc82670b4e2ea41d491b48b4f168c2d58c1307b6177c53b8b25021a2b542ee85a712b71b84883493387b6) (ReplayFast.packedGroup 6 0x4a410d9345009e000c0aa803503663974120421b83c637840638f1901923dfc00680af0d421bc433b83c31f19078e10d80910132003404b81e31e3224f47bf80091a7a092e0948f8505363d142b78f988437024404c800d012e078c78c893d08163dfa0f1c0091a7a009c006812900663e4c9a2869d0d421a9435486f10f1215e477081e308c209c20f1c12900663e4c0578095087601c42528e5708de0c32072c3131cad00260198f9300123e3c06783fe801303146f08055019a3c640678f7f001a00cc7c980af001211847c8942918d613e4770817f035e078c2e481611cae039413741e388e200ec86486d3011e1bac18081e2801300cc7c98471019a3c640628de104363e5400681291c721e143c190e70ee21aa421d8e5704960024210841189a609be0928ea2849703146f080cd1e3210ec72b80af012a01c4137817b02fe13e410fc24b1dc1086e10f80cf1efe00cc7c9940b1f1e17ec7cd821b1f31087e10f8de128163e3c69e841100663e4c2388129015e45043014411801a087c0488099012e502c7c783bd1e3224f47bf821f1bc2102e0198f93001a11847c8883d0bf63e6c9809074877b378469e80331f2611c409480af08d21bbc3c284a50af20e0623082fd9dc209c66358f9084df02bc04a843b00e21a2c1de421f825202bc0628d3d043e012c0148380843f1a6c006940b018e3c640648f7f00663e4c7c78471007604a42fd8f9b02aa03561da83e71cba102c48d400d80663e4c7cb84730252502c7c780d51bc2003478c80cd01a634f47bf8027016a3e44230808700e60bf471540b5882e034c7bf80cd1a7a00cc7c98473025202644028f7b08b216bc05a84470e1d02d614b82d3007609c494882091e8a263410f80b5037606fc77080ef1d45087e34f856f0821003620b8055007600cc7c98473025202bc04c81b504de00343b186b30f0211a487584a51a7a11840678f911efe087c7cc426f882e00cc7c984730252106469e80cf1efe0b5c1698f8d1ef6127c3c2878321ce1dc44028f91081e1184a0d826f089e136c77084f91d460e640bc449f825200cc7c980af094a118423fc8051f2110660da80331f2611cc09480af013211a43c287a9094a118420c8f90882f00cc7c98473025202bc7cd84171efe033c69e847f1f22118425284690f0911fe7cd84171efe034c78c81b5019e34f40198f9308e6026423487a9083111a609484478d3e180a20bc0330bf63e4a06ad40b1f1e3e5c0198f9301923dfc20b80d5087b17ec7cd40d59f2e3e440638f19036a03247bf80c51a7a00cc7c98099012e03547bd82d30d1e15d48e985f881ab3e440638f1901923dfc06280331f26025c06a80f7056249242b78e0481ef34f46a8843d1e8903560da803b015e1a6c35080d501ed105e0638f19036a03247bf803b00663e4c23980af088e1a7c3de85fb082d111e0638f19036a03247bf803b00663e4c23980af0bf63e6c4028f7b0f7a11a4873844688d3031c78c80c51a7a04a40049344888f00cc7c980c91efe17ec7cd8473018e3c640da80c51a7a02643f0857512da3dec36587ab0833068c29544179f3620147bd4411a77e17321ffcf7f0bf63e6c4308f98810f34f401380351efe01540198f9308e604a4057809708c201cc2528e2b05260a5c3c08d511ef61ff404392bb1dc20e647c643fd88c241747c8412980663e4c04c81291f2a10c41fbc4291f1d0ef672b830d86263e42094d40b02510ba60c390c1170d04a60198f93015e29c47c780cf018a033401d84711efe378478c8f9900aa04a4354821b1f360b6435981b102663a8a10fc80508b23dec2d7856f25223d12094c1290701086e0628de100aa033478c80cf1efe00cc7c98471007604fc0998e571d46037409486ab0d4e436472e83ed043504a624f856f1e890356378830103c900ce06b80cb01a23dfc6f08d3d0066087c38883bd1e8900ce0198f9b01a234f406a8f1901963784057812905d20d947ca830d07010d9621a8f9910c23e3a094c0331f36035478c82e902510c4e0bd817f1dc203a41ff412981ae3dfc0658de101a234f434e86a906ca4174094869f006a035478c80af103e0c4c7bd87bd0a5e15840bd817f1bce3b82189c03306263e6a1f5cf8509ae0a4c14b8f450a063dea1b2cf9106ca0dfe81e8f8e86cb04a47ca869b0ebe00cc7cd80d11a7a00d40658de100aa035478c80d71efe11dca0d8e5d099e086a094c0331f36035478c80cb1bc202bc174830d1cae04a41bf8f9106ca0f4e8e78f9686ff02bc0658de101aa3c640198f9b05d20c3472b905d02510d9606a8f1900663e6c17480af01ae3dfc0658de101a234f41868e570d421bc434d8035012a03dc16b82d31f1a3dec1b281dd02f605fc77080e925990d9606b83011efd0c3635086f1030e077a174c1b50366086e7cb81558cee3e32094cf8f0d421bc40198f9b01a234f401a80d51e32032c6f080d71efe02bc09484770ac23e4429f867702ba3e3477083e7240104a634d80551cba3e3433b8f9708fa04a4751403381ae3dfc16c80d11a7a00d40658de1004e015406a8f19015e40f47c7847f05d23e5421a93450d361a743518e5d0d621aa43938f8d035e06c47708ea300663d148c4829b03b23544186403381a203540aa80ef01a2035404a809113120d94012821b00650ba681e8f8f08fe)) (q (ReplayFast.packedGroup 6 0xe2648f95000634f40928ea3010a40f47c980730315000e001903d1f25000e0758de101ca0ff42648f95086e180c35287890d421bc434e86a90162042c252847308ea11bc7cb8f9b1f22379c03183eb1dc23dfc2bc80031e3103960728de101d7042c000807881cb039c75180e91dc206dc07680eb01b613247ca8085022a436483286ef0d4215e478c81371a7a180c21b8f931f32121421540d5a08234f2038c0b10c0601c43508f970de2104a062c1b70d8e1b4c35890c7254a0b441df833d06fa0f8c7c640b58c0602c48fc40898dd60bfc0f24087892a02b200ac75f0d8e108400a811480e30304301869d0d421aa437892ab0af20bf2027c0fb094e3e4c2648f95009e3e3c0388ea300e601d469e80bd0216054c59489ff03ae0214275878f0f261b1c35085510c060ce472c818c810b13441e940758002412a039c001086e412c69e407189923e542538f9300e210dc0928d3c80e3013c7c791cf021641747c88f971186305475e9422809f13247ca84a71f2610c407d818b099e134c2668f971d46042c0e991db128a2ca44ff804f0c960852027cc1507921c945d640338c061a8435286f10f1200cc26784d31f2e3a8c0918f190af20e0471c40338c061a843c984ea805f10d400e4027886a134c00ece8b0c0500261f28d3d017a015c00e941508023e347bf82d70d0e00249e0401d80020b0c7a2807b25020adc7bf8d51287a3dea006c5e51f35001e176848f2301000e23a84731f3626dc7cb4001803a37840628d3d006a03247bf80011f2e003478c81b500663e4c0038473000604a40578095005e3dec01382930562354402780750d361a847c686f1072e079477083010ff900be01a81b508e61b2c3de86f10d3e0794184804e804f00746f080c51a7a00d40648f7f00023e5c0068f19036a00cc7c98473000618ac313862d015e025c111828912920e547708f8d00ae13b200ec0011f2e003478c81b500663e4c2398129015e007425287870de2077c0138e57001a3c64003809502f605fc10f402780663e4c0008f97001a3c642398129015e00b40c3801d270a01c200ec00700663e4c04c8461004d00360008f970006026404a80970faa034c6f08f7f001a395c00e86d7005e0a4c14b81e31ef63b840dd82230512060c06f91a0805f00743558095012e02643ea8de1019a34f400380331f261f74013c4571f21007604a809701321f546f080cd08d234f2006c0cd01a6001c0008f97032e3b840dd800d003a15bc9e0401d8006003410c8095012e02643ea8de100aa033469e802701a63dfc0198f9300023e5c23981290b9a2b3c34e82d705b20b4c3548f8d1f363dec37a83950512172c14987dd1f21003604a809701321f546f08055019a34f401380d31efe00cc7c980011f2e11cc0948d511e8a1734567829b0d3a0b6416986a91f363dec3ee847e800f000427c8873000e05ec0198f9300023e5c2398003012a03d43f981711f1a0e6c0e08f7b001a378406280c9018e34f47bf8f190d960f9c3788a0c801b000c003817b0fe63e3407a809502e20e6c7bd80011f2e07040198f9308e602bc0068f7f019e34f401a846928dd0036001800702f603d404a817107363dec02c87f31f1a0b840008f97038202bc17d8297001a34f40668f19003a0212006c0331f2600047cb8473000618ac313862d0252011401a80270d0e1a446a888531f21001e0178f1901a603340038de100023e5c00680892816021c7c780b51f21003605780331f2604a40008f9708e6001c6f0802f1e32033469e80d31efe0354001852900e63a8c1af8f8d05ae003206ac0270f521e9c34f86a90b9a0c14037407380023e5c04c84db07ed00be0008f97036a02bc0ef801d80023e5c0da80331f2611cc277400780663e4c0008f9708e6000c09480c50192031c69e8f7f1e3200d4003835f1f1a0f9c70a80d50dd5001e0198f9300023e5c0638f1901923dfc0628129015e026475183450dde1bac34f847d02aa3e3c2fd90430b1e3e6a000c01d1a7a03146f080cf1efe000c1208f1901ee04a40198f93015e0254017817b02fe03947708f9103c63d3c237807306fa0e6c000800707263dea017c01d1a7a00bc1208f19000603dc00e8d3d018a37840678f7f043638a207bc1b303623e341af8ea2805f03146f080030c4e18b4048802f005a3d1472b80eb0b3d03960c380e4803b090478c81211d4606c40228035000600cc7c980af239e3e3c23883bd01923dfc07b869f0f7a3dec111801d00b6015c7c8882b1dc1007602282411e32473c7c783bd01923dfc01a81211d4606c40198f9308e203dc34f824b1f1a007433b8f9a81ef011401980f71f25092e02282411e32473c7c783bd01923dfc0198f9308e200d472e869b01ef03dc2b781548243000c04a80f1024202444be42418122026404b893d1efe02543ea8de1019a34f400186270c5a04a40198f930c061a6c87e824b08c23e4463590051dc216bc10d87fb0306395c075802514b6088c7a292911ef5086e001809701220a4c14d82971e8a3dec10c89510511078e001862b0c4e18b404b8293052e25247bd41559a7a04a4301804f1bc203249e0400d9a7a009c7bf8055025202bc8a793bf001315bc6a8400383c637840198f9301923dfc21e80331f26502c7c7847103c637840048d3d018e3c640648f7f001a) (q (ReplayFast.packedGroup 6 0x3a8c0048f9300ca3e447c78477001a3c640018e570b66066477081b7009e3dfc8208d3d005202ec02f92111f29017e21a84d30096005434d404f8b6600d66db920c8013000c72b80dd00ca3e447c7840f0076003478c805b000211846f0851300f60d040bd8ee1036e002405e80c31a7a3dfc0a282ab05763e547bd8f4509a641a410691bc801306dc0018e5701ba3e3c0068f1900ca3e4400486c921b21b5440d816105a214047cb81c90faa12547cd82d905be3dfc1558f7a801306dc24c80031cae03740328f911f1e11dc01d800d1e32016c9f183ed09a63e5c7ca81c9028a34f4538802900960024062869a801b003401a8f93018201cc6f0800100f205ec03d805d0a4e075c03280031cae230c11c804f1d4626d4014882c809f05e4077895103ce21ac2a64035801a06d40018e57009e017c751806f170e436483286ef0d4200d4168808303ba0f948208d3d00c61efa037c4db06fd017e820806f1dc2075c02f803580ca3e448208d3d006a013c0068479036a016c3ed405f81de072c02f800300020b4405684891f360b6417282df1efe3e347bd9205259e0ebc96881aa80df34f405c80031cae00d402780651f22003423c81b500b6140440585c921921b4c04786eb05a207741f2806385fe48147bf404f8006395c0bd8187002716cc6f0400d80ca3e447cb800d08ee0292006c00d1f2e004c02780b51f25013e0378f9b001a3e54009836501a9004e0378f9b00263e340d98f9700ca3e4402d80031cae00040318d3d005202e49a280b70d420b84378804f0efd018e0378f9b00263e340068f9703ae000c00080b3017e018c17080770efd02fe7cb803b014902ce7cb800d03ae000c06080b3017e3e4c6f08f7f00ba007c03bc1d3029d018e0378f9b00263e340d980651f22016c35986a90d621bac03b81b30006395c0c380731bd6018c0ee82931efe0f94342406f80263e340d980651f22016c0018e5705ca01bc6f0802d016601cc06d80d5016f00d405b40db801a3e547cb80db1a7a10d405240db80de37848208072816f42b49a2406f80263e341728f970002473c7c7803b00de30147c9406f836601947c8805b0002030411d91b0802702dc06a80b7001a3e54009843506fd004e05c80031cae00a47cb81d5000202dc24388031ef64d1434e86a9002637840c3806f0a5e0a4c7bf82eb2431004e34e90b70d3643f434f80b90006395c014803503aa000424388031ef60ed40328f9100ba44fc2d987370e9e1a5c149817b1f36220c1688f7f1efa1bb41399291002606bc07f40b7801a3e547cb80651f22000c72b80011f2601cc6f0805d0e6e3e6c05b8d3d005210dc9a2869b0bf643f47bf807b25a20c741498f7b1e8a08347be40b780e601da05acf95086202968e78f8e801b3e5c8e7800d014a01cc03b8a70814b3e5c042c001014901de98a8de0801b3e5c00080a50006395c7cb80751a7a00a405c804b0d361b4c36380651f22473c7c784770076016c0398de100ee3a8c06e81b102261ac400681cf03aa3b847c683bf231d01de7cb80731bc201740c591cf1f1e01947c88477081e000c72b80751a7a00a405c804b0d361d7c211863d0076139c02d80011932326c0e9800d035e06cc7708f8d01de1cdc7cd8577004a082434180e101c6188425c400d80ba01947c88477081e1d7c211803b00b6000435882d1015a125400640738006395c0c3800680cb01cc0018e5700ee378482e8f8f00ca3e4c00380b7030e060c78c8ee1028a34f453888650d3604bc751847d040e3e5a03bc00100f2063c03d40738006039c0398f971f2a3e3c26780031af63e4c072818a80e720f4038c0030995019600081a080173a2c025400780e601d469e80071efe002c9e0882f052603b2005c56f00e5001e03a80650526001c538915f0851001e03a8065052634f403980031cae01dc06f8ee100be0374751800b01b63e4c05b802d000202d430184610d3e3e444c68c6b042e3e5c7bd847300e23c6400392091f363e340e086ec80e701d403980eb00cb34f40018e5700ee037475180df1dc23e4c03287fb14e210dc7ca842d08524a34097864d22be1a044aa83b1035501de7c980031cae00b403b8f95010a039403a8d3d0d7e180a076c297226a3dea075c29300ca000403992c10531039e850904681cb10c482e8f8e810b3e4c05b80031cae00b47c8846126d501de7c980b70006395c01680771a7a02147c890fb2555021603b8d3d1f2602dc0018e57005a019482e8f8f0d7e23a203bcf93016e000c72b81451e3204cc751802d136901ce69e8f451efe35449cb40718006395c0c3807080c702fc8bb404f8006395c0e981c9039e3a8c78c8ee102fa0d12019c7130af1000e2648f950216013c00080031f1e00ec0198f930b66378402a80731f2211dc04280631a7a180c058802f0d361a8426784d30de23e5c75184870a86074c78c8ccb0af23b8402f9279015a0f5416880771f19018e04280031f1e13240318f94810b000c7c780331f2613247ca843501a901ce0198f9300063e3c2648f95208234f421a80331f26410469e810b0b6637840018f8f0c061a84378879309923e540858e0b09d63a8c26780e702463e5c6f380728067000c01940739dc215e478c40339f1e01cc69e84c91f2a10c407580331bc101ce7c784c91f2a10c4031c4110315) (ReplayFast.packedGroup 6 0x2cc000823f160615bc7d340c595560c14003809f16a2036c7b480d5018a2cda06dc0b3095a014406080070bb2335c4458d2881ab2aac18280c1169a027c5a88f43047e2c0c062c3751eb50306003809f11922d42059c09f06f22d42003c007013e2d440598b1b06f23582003c0c1155629241318b4d018a011c12787c3000d03165248b4d013e2d440598b1b0182098c55583db1606030e9a087b90fb24912059c0c11556292413180c3169a154c36687d90f7238fc0598b0281872aac524809f16a216ac1f28315060a2cd42538b29093a3f4a060c263013e2d442ef85e11a1a2d32059c09f06d62d4204fc0b3139e027c5a686371556194c3f78717166a00f4036822919be0a92059c09f169a18dc55580b30bb200f481b8229163602fe32987ef0fea1c5c05ec695016f403404690da8167027c5a68aab04c60eec5858046813f02cc01a80b70bb235c41338aab017a08a404f40358bd619246768034817b2c0c31d8b1b201a461c32940b7816e02cc2f58d37163629241a98ce5221502de05985d91ae2099c3248aab017a00f481b8229018102ce3248aab04c6214405983bb008e02fc05b803c81832c6c80687190fe202c205fc2690c62444430786130e7102ce32480b3017b43bc262803c816f131488a40b384c6198c05940b18162194a05ac41f167902ce88880b18c722cf2034cd0d0b5617741668a5e80cf11240ad8441220a41cc0d9872f0e521cc43e0908b21e61b9c81185092496064c30d84bb097a09ac136806900ce16dc24090c2814b06b41e28566811f4424367408b9b123a6a042c68123d9020e182822d0f5a485203bce630cb639ca023c085179a1b845d68a63010a2f34041807701162f2431b86510fea1c1c0528265008e098411e8b0f0fda1e2c3f7872b066a0cec30e861f0c6e0cf44848bbd083e13840478592814b02942ee8a6320da0c245d240a5961e02145e68bad14c6020c03b808b17922afc18286370ca21fbc3958abf242a187c30e833b0fda1e2c3fa87bb0e0e0cf4484826104ca08f40238bbd083e13842bf808f89ca12040df8ef6811702145e680830cae1fbc3958b0f010a2f3404186570fe202145e68559007a08a403b864d066a0c7c65b8bc10c6223cc5da4077810a2f340418b5d0c7619443f7872b00ed02160428fd1174902161b58a6316ba21fc5e4823f06122eb40418bb5094e127430287d90f724d045e58dcd09ea3e92041c083179a0dac5878083179a021450c93811ead02160418bcd10fe2d745318bb50c662eb45e484a70a322afc04293051749021624e8a6316ba2f2411f8309275a164464e4083975a13a45de407780ee00f203cc7e3007901de1148fdd161d01d61bd800080e70dc471840718b56066a037c66b24da1d6424c939880cb190c258402180420b2c11a406389b60ba202fc55309fa15fa02ed1351905013e2ec9250806b17ac1e889190c9200d2025c23f000100d62ec8eab191635dc6ff8cee8013457c004402f8cce4eb2014c5db1a61009e319808a803b18cc1168367011a409a009c5e106122312006c307060a2902005ca9b17fa318c57b8bcd08c62d42004c31713c64e72003c7d72489000e7d490070af63fea000c0010852482c216800109223aa2000c00d1e320024095800d1e3200247c78d3d000210d40978f948003000c72b800b000e00040328f911f1e003478c801d283637843b486a526a202ec01a8f7e8017002c0068f19001204ac538400b801a3c647c98009001602f4027400b80ca3e440008f8f28361da4352800d1e3200240018e5726a2013a003c00100123e3c0068f1900ca3e440018e57000e3e4c0958d3d14e200a405e800a800f00040068f19001201947c88f8f025634f40978f95005e004a000c00d1e323e3c00180071f2a133c7cb80011f26428482b4001800e00240068f1900060714000931b099500067c780071f2a00240068f19000204ac69e84350006395c01480bd00961a6c34e86a90eb6046c013800d1e3200240e28f8f00ca3e440018e570a8e1184770840d0d15013e0958d3c804f144c6f04007801a3c6409780088003003478c8009025e3e3c7ca84cf1f2e009c69e8f8f1f2a10d40068f1900120714038931b001203cc0018e57005205ec0068f1900ca3e447c7840f0076016c3c880011bc201740cc80071dc23e4c06f80bd00961a6c34182090049001e1ef87b68003003478c80651f223e3c20784770002001c301848720ae1a6c4a584f90cee1d6c4418452804f003478c812b001301d47518f8f00ca3e440018e571a7a00a40278009004e506a004c04f0006395c69e802900123a8c06e80651f223e3c20784770076003478c805b14e210d47ca83c11f36017c7cb81bf07da46f436486d104121dc43b48451084e16bc44185e721ae02ec0588f7f1bc20aac95c405f801a465478c404f9a7a00247518f8f001a3c6426d84d31f2e3e54027919514e1013e0068f190a8207240018e57005201947c88f8f081e11dc0428f93017a012c34d875f0eb6516434584510bc213e494b8f9a804f1d943b490650d4a20a49f140099d4600247c98f8f001a3c64000804f1bc2413c7cb81bf001a3c640138d3d028a3e5426980031cae01947c88477007600049f190d900a23dfc2558e1109123e6a013c0651f22017c0138f9480bf00349088f18809f))))) (q (q (q (ReplayFast.packedGroup 6 0x11642df815d1fcd04260cc8109039a4fc49af41098332063c084864300ae016c02c8eef19b6073c7f3807b097e41ba0e7c05b00ae0164777818f033241fc10b8edb044a35dc77286431a86042481784e31dea09644364199831e0424321805700b6016484781991dde3c146bb8d43129e40bc6bf8ee5042e48342718edb1da23bd412c83e710b1066672788e526bd0426321805b00aa01646f986fb1a860424727908f11ca40bc6bf88da8213190c02a805b00b237cc6a186fb19b609247118d031c0e351c4098e17062a36d426d8e010d6e218a02fc05500b20ddc6f6401191ee20fc456400f837e015c02d805900be0ec4337800f056e077477784f10331003e9d2800f1042100c748400f89e2014c582805500b6077437d83b10cde0acc6ec82ad1c020a4c0bd81cf0022384c0078e1703be04246e981fb0a861dfc70f85fb1c4d077e02d805504b2097c6f28cd1251e3892007c6fb039e015402d8e2102f6003c6f281f71ba6466c2a78109079a097c0688cd0801f05ec02d805504b2003c0848dd28023092417892870732191c167400f8df6073c008800f00b601540fd85430efe387c7138431088507769d29005274a3d2c478405f837e017a0ccc1990a9e466c2ca405f80be1ed473c866e8397015402c849d24c20c1c935860480bf13c473c866f0632072c337805500b207742ec8071115620ec02f891d12ba498492f8d2a80bf016428f893f12d225fc20f863d0bc2017a0eec5d9111a22ac28f8894839713c40ee81cb11ee499c38f871b0fbe1d5c18384b703ae13720eec05300ae016c4478881107e07143a180fb0f3a49dc26588950c4a14c463d41cb80ae015402c883f1cea1d04116871b24c221620e0c71b24c106fe0df84d9039621140f188a103be26840ee805724a2233448a81c11cfd078e0ee906c8393072428541dd8396077442241df919a072c422939f1142077433783a7122a20fc0e0c7410ef607020eec3190a46258a0e5cdc7037d072625a8974838b493441f40739076071402a80591bf225b403941c580b6015471241c180b63ac44b141bf9fa2264a0ddc925080624a20a2c145016106de46f82a704b2096c4a085ed03c106d62ed856304fe4e9a0d7c8f9052106b619a80b080d301a40d5d107008d021e0e48086835350cc67082c6834310b426f419b89f61f420cbd3732489063622c8eb283070c145fd417d85ea338420241798fd61f1a0b0c0a319ba410405186bd01f600f411480a31b8e337410189f30146055420193550cae3ecc3f7872b067639ea0aac03d02c205e40aa84e7074e05f44a1810f045244442fa8afe82fb0554273816102f20e9c4a1810f19d60f3c2ef82f905f638220bcc15502c23f7c66e848702f20244255417999ba080c82086bd1fbe346473284090cea00f4263905e82c3028c0bc810f02c222e477189030dc222d20b0c17902aa100c196815509ce028c32580370a4e100c0bc810f0c6244443f386110c6e06143ce850702ae05f443882011ade032c3d7803d02c208a422f85f504aa2c320bec105177e024c6fa417989d2043c16d881482c717d41314161807a08a431885f513962cc458b8c5f154d05560aa80fb021e0a04058415589ce42847b3810f007a08a42fa82be829f00f42b8866e821f043c0a783d708da130401e886b1629053e0a7815502c2284c28f89d682c3148c2908c2482ab28940a7c403021f043c4c784e711ea428407d80b10ec2403c01e8215045218d42b9410f89ce0f74273835711d612cc3128629098202c40a8803d10d615bc08783bb2426011c7e289c6828b41cc023413785da19a2097c0dd060a4972095ce4908b104a631d930a8247420c3f88e81066904862d3875082370d0c16641158a4638da089c51f264504462ac8810820329a43b640ff8aba1e32015c02b020103de312832481eb39e40b140f38d5e116a077c9730b4903b6493898e81d7190408840e5812a06a206eca7b01ba024c07040dd81c2037c06e8a5120422cb206ec0eb14fe037c53a8a430316037453e855301ca1f3c53c94251dad03ae07080e78bb24c92072c0e101c7063c249932480cb16ac03240e194f6037c42380df06f2290c06f864301c2217481084f70962294406e859101c636c407d940d03e22c1473e86290c5a4c6c29a804d044e08040b740e381be18cc3e78a79210623cc53a40e19356037c16d8229148618cc07080e314a23f748418a7b0f9e29e429087a281c70ddc06f40e181be414427a80df95021b845218a8105b617d453a851f14f2100c53d40dd8b5619142588a7a81b72f7c1838ada81ab0eac1ce40c589ea4282060d3ab172d02d62a98f468163001c982806981662d340038649016201a405880b3169a001c46085dd0ea208cc69240b1966a2c6c5a880b114921fd418486950e161812059cb350166011c5948b1b093a02d45a88a4906122ca424e86050fbe1d641f483b706d62c0a05acb1b0c6e2e6452440b38092001e003855b165202cc04f8b510c861cec0608b4d167a351c20f80b509ce41441bb8a49062a1644581823f1f0102d60608b4d167a107c04f8b510c86351c39d84f5062a3f22059ca491652027c5a88379000e02cc634809f16a2230405a8b370906427a05ac001000e02cc06285d90182335c5a680b5100102ce0608b4d000e027c5a885d9023e) (ReplayFast.packedGroup 6 0x23d433f851705da4a340288055019e04fc66140558296451c93c405180aa145c946805102a5015629c853b290a332a029cd4911a5010618f80d4802f2ce44e9806d155d0046235836e801f017c00780170fde00443298637107617ac31c875325260ed48858862802f014c02f805507e6010400780170ca50156020873d001e194c31c88b7107e2402020c05302560104454804100ae016439e801107120ed438188a50c961fd434a884d1bbe4d92029c0410e2e004402a805924c221ea020c0410e7a20fc007872b00be014c084888100b60cd47ee831f11a2156c01e82330b52192c317405b8dc2003a020c12b001e00f4007872b0e2e017c02982290ad20cec19a8fdd01f60c7c2ec81290212222444784e900b601ec03f80c707560e1484a828700824e9a02dc56f00b601540458e251c5e383c82e891f00e60d6c6784129825221f2095c36d00bd042602a81090021017e0c8883b02561fbc39e800f00b20674406805e833b064441d812b0fde1c5c007801100aa0164930880d113a361c92d419986520cac1d28d890529064609587ef0f861c5c007801107ca028c029815503223c8401e84c1045221ac007801100b6015402c926110f622747938eb68323003c0aa812b0fde1cf400883e50146015c02c831f065200f41148eb7071622a20c4c6630f61005e0c4800e8023003c0088017031318ec31c88dc802f003c00b86528023003c00b8011020634dc32986371075022e02d805500b238944028df8802f1fbc0088017011606241498d8720d906263e1805b00b216f469589710c36187441d85df0f321cf402b805b00b21924754867b0a4e0ed41e5850d071a2414201804681171fbc00786e10e561c5c094808b10f904a602a80590545022e7ee887a802f005c008405f84c620fc48740178fde1c5c02a805900be2134982801710f5017e3f7873d107e1fd434a86d919d6177c42a9245260a2202008c8ad0022221402a805903121fbc38b805f0545004604581290021022e0c88827001e24bc331892101162052094c3f3025100460c487ef0e7a00420c8c1890fde1cf41d88129001e014c008832907e60cac49785a304fa20ec2d48f208313003c3298639124104a646a800f00aa01640c4888502521c6437082a28313003c46a863b0146194c3f7873d06da0042095c00f0207055432b408b8a4206ea00bc3050541003e00781bf10b2003c0df88ad002e2354045888500aa028200bc36b0331003e04580171132066400b808b001e06fc029805709ee212418a83090c86100c01b8c73111e01c48ea851d111220ec20f8ef2802f015402c80170206075c436812b03821b92095c191001e015c02a840310ce04ac29090a482070c1c8d3805500b233e200bc017045a22c40e588b2802f0c0c0c8805500b20a740c480170205062638d87572249040e0c8830300aa016414e871d0dce003c02b81d70162100c0d7819c802f18cc183805500b2498438d875707de1c648418103067618640c48016832306640c884f1037e003c413808b1032014c02b805b00aa016493087152116073c4198643006e20c42938c7a8323003c41b408b801e064441b8191011625e42908319032202c402b805b12de12d4285879f0e8a20fc92d80468323022c0078191033e06be45d85211039067e02981990c86064427880370a4e022c007819f0092208c2908904833f066400781bf00ae016c41f81c50e8603ec3ce84af09661434419892503121d9c81088e083230664321808b001e014c02b805b00aa0c64278925b006e149c0cf879f0a1220cc45d8905107e07143a180fb0dce06440eb812a833f0c640cc925b0116003c0df80570dd21d14008819f107e1c0c81088a4833f015c02a8823033e0642045c08b018b100c058408b8332100c04581cf00ae01540d787310dce03146b38192835f03146d8408b839a066400784030c86011c47383a9238a46d41ec832907e63cf4288808b04f206bc107859b171d073e0078403106d07360cc840301620714062c0fb0189072629187fe8333066420189928333003c422805700aa261429081990322264c0cfc1d7033b064c07d812a8333003c422852100ae016c36f908b039104ae6b784f3281a16cc81f854b1b121bea007c12b0806003c4b1805b00aa26140cc851f1baa1e6a0ccc00f00ae016c4ba84b50a16147c4b1412b801e264a00bc05500b24d2a007c1bf001e04ac4bc801712ae147c18c932482bb3f6479583e71f7904ae00b816d031e0eec1d580530c8619bc2e18951196d042602c871724c1017e1168858802f063c32181091c92005c02f8fe7040a04ac0ae8f2d058105762da805700b216fc2718ee712520c1c44c412b8b96350a02fc0170212063c02f812b211e401402c80571dd616d42df85c7241a138c7658ee707ce24a2095c017031e042402f812b0cee075472486430a7a50ac126805700b218bc0ae834f1dd1057602c80571de20af476f858d10764a242bd8eec825704240c7801700be19dc126805900ae3bc42da864300a604ac317807b12fa1e5a095c05700b2157c2b1883b25123bb42bd93dd1dbd017e72486431a86172c84781d50a1e336a00bc1090c86063c00b8d430b963f9c847824919b5005e09581090332190c337819d02ba017c00b412b821205747f385bf02550666724819f0cde)) (q (ReplayFast.packedGroup 6 0x462022c045015e063c50b40af9852148c0c580af17da2cfc31980450bba2a3418493ad0cce496c5df4045815e2fb45738c47060e043c27b9021170a2a3418a8b3f13d23b0c022818a821f043c00c40af9fa2006459f80af260a2b9a087cb3f015f0a4c0a78079170a03b408787ef0e5600fc1149107177e02bc1dd414f942e30a40a5c03d0a4608a4033410f81da1fbc39587f10c66052c033910706762efc07d814f032a043c620414f942e148c614414b845a2a3209fc229022104ae11688b4821b156c913827b0509008630983351ae5003600685590c9a0ca4317810d199a00842d4410d801a03d401e40f792b2019a07ac5590c9a0ca431780f707b21dd49248198804308cc13b400d801a156432680ed0fde1cac01e822900420cd418f8cb701da1fbc3958229220e0432010c0f5076200f4119800d01da1fbc3958229220e1fd434a8d2511f623fc560802081eb03d401e864d0bb217bc82e841c81eb055400680ed0fde1cac01e8229220e1934123859701ea3d5a086c94d00cd003600680b11a6e03b43fa869519d6177c2ff82fb02aa0f3c2018c8700210036058800d08ce0554086818f154a2a84517883915450436201801081ef17ac2ec855906520f6407b8f2081db194c31c8637021a03b459f410d8cae055408684670ca6043420181850c6e18e4318803d0452048c087c8f31851043632986370c72311c076c65702aa17ac7558e45007a085c69240c38e9a04aa057c293226a0a4c32584c51a89027e08681230bbe1c64061400d813e02c4006864b0c6202bc69d83530ca60fa430683b51bbe48d2057c4030c622c64332910f051a194a04fc293013e100c09f810f007a08a405784e9162e02fc58a80ec815f100c057851f164504fe149809f0806192c32b8d3b1632148458a89c480cf17d4306861921e1003e00780668057003c0154133801e46c2095c00f0d7104a61f48bde8187030ca0941258a6a05ba08cc52121e6422c0ad89352495045e64281a881b316a408384ca810708b40c1402f8c86071c29b85490cb612c200fc4d90c86033427b9021096201c44f48591003e03640178081022e020c5368a47152618cc20f8cab034a26bc6d3806e810703347fb8aed168e0116190822d010601142b78896822f13640178081204213dc0388643096203345808a55171a2ad420f822d0ade3d7a017d02109ee01c4066818f005e2d9c5808a55171a276c3198309083e32ac6ca93ad16f100be81084f700e2164432184b1019a045c0178a4702322d1a017c0cd09ee190c81084b100e21644017811794da2fd411f841f17c612747cf90410ade0782017c18f204213dc0388591019a18cc2ee81170612046450f925b185e343c0178bc28233107c08441178c6617744d7925b1b522a0c530849d0cce0edc7c1870121c9042611f83091f01036659d8a8917d22e0462085570612004c571860118862eec2b786c4803f190c26c911f0d024bdc0bc8d6f003e2702068cd790cb635f2067c32311c5022e1e5818f0115033606680cf01a2305206ac6530fde1cac0d540d1964e06140248bab0646194c3f7872b0dc20cd202ac56f00a9033e0448c1a819b02240578c1a818f036480640af95ae2c9c057808901be08b4086885f0bbe4e445b740c384ce24ca057cbab164e022460d86e106460cd439987f90372194a045c5f3190e057c4ef8234811302247e88bd6811302240708b270c660b6c04489f906123054278806e8113063c58a8c148103491c8ae8aca80c70a5c14d8f54807747ec18a4015a09602642148fe3209603447f48471019a3cc40678fc1015e4c5401d8feb0862037403181251d72134c11081b1002a0222031cf311f82383c73380c310ae37ac35686f10612020201dc00f209603447f484710076033479880cf1f8202bc98a8e0f026604fc75c8e670362018c7f680c3011637ac1f386a71fb61ac433b82d91fdd030e7e08e0f05260a6c6e091351edd018e0d8806281174c5409f8e0f256e0b24733407382e6045c029405f93c226cc28c89c280a701cc9cf80730c96015c32480530c4a022c02f830f062217e4056853b0cfd022e29c8e8f0cfd01ee05893b1035901ce0a787210c92190c00c84030c9601ec54d807301162c1c0618aae81172bdc28c8b9680f7006403d85e100e501ee2f08a9e80e72e74131851915f5017e204805b8272046202bc0570c92192c0be8407080a034c32186270c4a4c14337831722be0b9c17687d303ea176402c803d0032410c2b587ca80b34f940c64057880e080c324864b02fa000420282fb0c8618d402b85270cfe177c21280c080af190c02d80590c96101c202864902fa4c140eb80570002202425a80d300be355403e89b31c1a38b40ad90550ce212340ab8a67132e160a02cc6490c9605f4000930500b208fc321805b0c96101c202864902fa4c1455d81d700ae000440484b501a62dfc02f89e100fa01b47068e2d20aa19c4246815702b6265c2c18b6080bf40dc0f585d922be279c40b405b8c92192c0be930500b2016c000823f171602c455b8665045a481c2fa405b8c96295c0588a910cca18c401e937b04523f3202cc64b0c922e4c0038a990c92190c00c863510d22bca02bc17d00ae00645468ae7167e2e14116885e80af0004545823f1705015632186490c4616b468b4051897e) (q (ReplayFast.packedGroup 6 0x62c06e8089013e100c066925b18e612d413a8527014a0c24037863315fa180458440bd836a0362052cb1313da2e7c3198e6e813f01ac5ec8041010615d406e864306122dc400986010162016c1da8c1f008e0d5408e408989ea0102041c06b00e60b6c0448083011201ac02080730aea0b6c06e8591025e0c543bc823f0002325c32d8f87268e2a8c02d83b5013e3a840c589e909a6042204fce4f024e51240e990a1281a4dc2044c06b008201cc16d8afd16c62ac431992b50f620ed43eb908f0bbe02fa041cb1301062b12039c0411fa202240c780728113022404f8d9a811302246cc84031651022605e804101ba027433780a501b62e7c79e83ab13da148446b808881b7027436193cf17ba1cbc2ad871b0d2a24cc7a89244814b010406e864701b6037c3eb80a50e560c7c90a40df845a491436685df0cf60ed47b0829f109e2eba06dc04101ba0ca41ec80a5211e177c92240a5845a0c0c3ec87df0e0a1d6474b83b5014902f604e80dd01b62ac457e8b63045a19bc06f83ab16b21b0c9e78b730e5e1c6c05e40df96e2100c4ea40db81ba0274337812f01b614645628601126201ca06dc09d0cde2c4c3008b09075601ca05cc0b90265029602080a504c102fe92280dc814b08dc107409f88062b6204ecb450081020e01380dc80e701043218b53056a27e2035cfd10081016603680a08083010431882db00b201ac03980830f624c643f780ed02b101ce03582f300d6100c4fc406b965201cc02c806b0082027401e81510316055411482330c721fa40f38bac813b2d4c035407380b201ac020807301da1fbc39580b116a60eec01e8773175901ce02c8051008101ae02c80410c620b6c041806b00e62dca041c63103121fbc08140598082016404180ed0fea1a543f78717007a08a406e808da48a023478d408b845a027a041c08b0ab60164041804101da1fbc39587f10c62192c01e8229066a0c7c65b8ad711e62b4a045c04100b2156c987805c8107010402c855b261e2a8c02ec64b007a08cc2d48b5680b3010402e80830c76016401e8229017d0166020803d0452017404185d90cde016442f8aa280b30f942ec82b901ba0dec02c83628107176457e803d289e08a405f865315621fbc92d872b12b62d6202ec04100ba020c03c8b128107006c020405d80362d8a020cb2f0082177404190391409010602e80db15b6022c0418a0500ba2f7c31982db013a19ac45a92b5204e1ccc5d883b504ce010419a409d9812147c04e408b845a037a041c0830c660b6c052808b184630842018c1b031612d408c87fe81173084041832305b6029483080fb181218cc201940d034e306a041cbb100922b6c02e82db0c662f7c6108c090a46378c07984031a41017602e8bb1260a2b6c0458a05165e302406e93cf231a020a02ec08b140a0174052c521013b306c2018c2080bb4c1456d8b2f05b649bc38d809d00ba2dd204ed30515b62cbc7dc826712660372045cdc71841021e064813a80bb009c06f405b8c7e442c84b909080af003457640558cca183458c80bf1551014e0a4801480a3006c051400380064d52011d31d0007000c011805b06b1008e1e58003074e014a001c3cb1a920e9c60181ff03ea080c6dd8fd10006006c02886270c921f946c580190b0a05cc0568023070639a41458057028e050c02a84df184603746908e0316e901461e58d49074e498c33d830b010d00fe5e980dc8007000c0ff86490bd619ec1fc83f50796391448c855f07a202944894003800607bc84783f50e41000e10184a70ab6176400d8019189216b4634811f085a07bc001401ba60a006a01dc6650dc5006e01f803b007a006c02885d90ab6175430a905f051e3512028c03d0252055401d801b1f66017401e822901160144867408b88d6341441a405d801a0f3c644803d007e00ec045805d171d022e67583cf013a0bdc4be8d3480e7443c076401b807e00f4039808b07760d541e592630076006c8378316811700f401f83cb0cf6498c6a483a7007604046c5907b06620092039c03f079619ec93183a70076022c080804f0b0500fe01e8623007600fc2ec9135274d00fe32581610c9200fc0c0803b00e636446a2407382ba00fc3248627074e0f2c6c5818127ca1a4c039415d8be600fe0aa8635007e433c325864900761994331885126924b6462c8519152900fe324803b007e15c481b898e81cb19f424a867a81c303ec0bb86bc819f00544f7407b867e0f441e58dad1a9203947644059966e16b432486b480a318c430786350c7218ec57f816316b6033c559403b807a01442b7803a80a315c4928403ba60a00f4094803b097e4f9402c8b490cbd00ee01e8129260a01fc20184a7045212fc2ec855b006a2ddc8f293e5226a047c325941300a2177c33881ef007621cc0b880952096038427386570fde1cac03d40e187ca428416a84df01f60afc56c819701c101460949305097e47949f29135282619c433981ef10e601442a28072825315c481b40f3860e0f940ae815f246a1ec493685df0ea6265c0948c49076a100c079415f8c662cba0aec30702ba48d493685df2016265c20192b5076a03ca0aec5d90ab6181c30486331672127480b87d70fb21ddc3dc922f087e1d2c2e780190bbe15fc20f8b4282a706ac058414f88920572087c03d045235cc05f40af896a) (ReplayFast.packedGroup 6 0xc401c8045117e344a022c0130cca26a402b84311a9a360467e8c6f0089015e3328d4b1aea33ec636804589fe094487240398026199421b843511363f1c65c8ff31d7626a405d84ff00c900c61058039176605940188045017644f434e86f3046101160688d831b0a33fc68a840f08ee128c109402d97c22c5c02b8bef005a248c5f584f100e201142f0806b89e2100c58280130a4e02d428a87c50966187c8418f0d095d015e58b8057005a29ac2ec8751008a248c1b58b650a322b245f584030179015e016856f0ef100b65f88b17005a27c40a58be0805b00b43fa86950fde1cac0208b1717e2248c5f08015007a15a41149107093a2e8430280730df900b65f880ed0059014e33280438806004a00ac03d00a60144021930f0b5243fc2b780148087014401e82170aba1764a0993a700a600f410c864f097e010c2c385ac80a7006c02984a7007a0104327856f0db60dec4f74053807a15bc2b485710c9e13cc00d80a300a6070c1bd842900ae3faa029d30f274e085c68c402d80a24c3c01e856f00d6262c029803d00a2069403580810ade129c02080790ade007c0164081a61e00942ec855b27d20c744cd92bd23a6504c9d3848f02d61f3203cd30f131616a401281a50bb2156c9f280791fd24f045e940798762051c09a858b267a03e415893a680d700f42b781a5094e01442ad864f0082085c53280cf00360dea02bc04109ce280c021c01b0c9e0dec00a402d8bb221d412b401f8bb2046c0354013805a007c02b8013034a2fca016c02d10f2004a00fc01f008602c200fc01300ae007c0d28b8a803f00b400f802d09ea3b0c06680130c660f94038818f0ad6020418a86dd094e4c94657926d1eae4dec30089c680af0dac0164043803e00b604e8013005a00f405283b10bba209403c80a30ad20172016c08b00f2029404f80cd0102004c04e80a5014603b43f7872b220e02dc3fa86950c6205ec3028043093a128c02b872b0e2e0a940c4833b005a1a3205bc09d014a028c07687f90eb21fbc38b801317ee2bbc5e292cb201a0eac1949282813f1b8404e408b813a029403c80a301da1fe43ac87f50d2a2c641318aa925961b3486d83b5168e177c9494079813a022c04f8a5500f2291a04fc09d0116029404f8b67271e1fbc39580a5013a004c58c91ab159623f401e82290171027e04e808b007a08a404f863b10be06f411b823f01de2d1a04fc013013a00f411485d91602048c38c87d9016e40e455a408b8026029404583b10696027407687ef0e5623f401e81b50452027c05cc0a51632441c5d1409f813a03b43f7872b007a08a405c8309013d02e6523910714c1027e04e80ed0fea1a5405c809f166502e604e803d045203b43f7872b066a184c68c80d481170294040808b146a027407687f90eb2029456583e926c606cc44987f50d2a1c1c009817b007a2b7411486050bfe099424d82e50171022e04e80ed0fea1a543f78717011600f411480b68117029404e8b19011629b2052c01b0139027e68580cc813b02742ee90390025027662b809d0126004a04ec01301ce004c02dcb150775004e05f805b013a02944c38a230026027c61980bd15e201fc036806e817b13cc05e40bf8026027402d80bf014a2e449708c5d0c66294c6198f830f461f9c3d880cd01f61df43eb940d188a12cc2c4922f0b62229a061c49d0081029604e805b152e033404e805b1866127452980bf0c6602941848d0b24da1f5c30c92e1186a1cac90a83f315e102fe04e8013003e2d2a052c09f013a016c5fc409d813e004c0dc809d0ca61fc43f7803d045213cc45e89cd0c6211ac5998189043a098c05e8054813b06e4052809d0ca61fd43b58a13001a01042748a1f08722822052c0a5007a08a411980bf0a46019a05fc01312a63462052c09f0c6200f411480a501da1fbc3fc87f10e561d6419d83350c32087407b80671ce22f8a052c03d045201e46ca8066813b02744e6405b803e004e058809f0026011c3338bf30c66287402d8b8b019a029462980bf15d60c1c2228c2c817f2a44184836b12f6315c02e80430ab63152052c575013e2fcc0588013008e016c5c580bf014a315a05fc3771ac1016e19183b700f2315c548830900b643e48e18c53027e2baa009c0c3017e2a4404f8bf3016203647ee91ab04522bac2dc811118aa004c62940d9813e2fcc184872f0e561a543a99265221502fe05f8b8a818702fc5c58c5700f202c205fc0bf06d6315a05fc09f017e0fcc1d48c550b46029205fc37d013e2bac5f980cd01da1fe43ac87f50d2a0cf480b90db096e4b2c23a84a305ca06cc1e389770185027e7e8801b013d02960068c52813f02941d689871806027a052caf11696027c06686d9178e029469b8c5d0d862a5a052c09f00323a1462291d50b5a107c1b98fe2813f3f4400d8b4b1722288c9828af1152e02840368c32813b01e44ed40899fba1ccc121407387520ca4325892b236901be18a880f06f637f2035d4331c8501961a490e480830194319809d00de010416d807301ba02242018c1700d62f6c18481a514021484041408980e60222032c041013a01bc0328b2a813b01cc0208643013a027c2178d0d119216ac2d08a5e813f01bc60e408980820274090406f80e601ba041d19f207501ce1b5804080df01ac020864300e6027416d8083031e)))) (q (q (ReplayFast.packedGroup 6 0x4141978165003e210c94e83a082cb354482080c31f7d04161cf83b5018623ba03ac32902b2006c00c816100ba18cc79084b30086039c1ec8f390f2a008200dc15902c215d400d806b01ce041200dc57502b2015c0b1833d047e006c03a41639b8e05860ac809082bf01f428c809682bb123c09d4159875649c20aac06b00da033a0a9c0a300e6301c03241518186032a0a6c48d0275029e727932d171e029c2ce414b8022132a062c51f0171023e07680550526012404f866701964c1405087a31c9a1ee43a9808f018a02c42d78667039243cc021891902b60064381809d0c963ce433c83b50bbe442c1c38389042218743098580818b032c02a8049013e199c0e4908b01da149c058804302b6372c06a408f80aa032c13180c50092027c0478cb4808310c40204149886601020a3c4350081050e21b8040827f107c020413b89f2117209ac4f902e9004e28b80128267146c009412f88aa004a096c1670025048e0b68012817708cc05d407b80f6048a00fc01f1b9903fe39f819a817703fc634402b817600aa091c123128d04a633384d4811f12d406a40078526040401080cb000e192c201801301aa40a404787c90a4e1d6433e8e85076a4b2c05041258a3e03160628012824717ac3248cec8243147c2cc40fd845a025a076c0ed080603f208fc62906a10476794865b1e6d046e0d080408223026c7899370821f40ec05e406f82d6004a006c00d00dd030600680c0802f003400b405f801a017a005c00d001500660068018821300343d24107801a1fda081c00d1aa9040600693ca81fb003452940f9801a312207bc00d1aad03ce006880e81e300343a340ef801a4e82076c00d2101037e006896481bb003446540db801a227a06cc00d1329035e0068c4a81ab00345a140d3801a2e9a068c00d17f9033e0068b7e819b003457040cb801a2ce205fc00d185502f60068be68173003461c40b7801a258205ac00d136502ce0068a10814b003451440a3801a270a050c00d1641027e0068b10813b00345834097801a2a6a048c00d15ed022e0068ad081030034451407d801a2e5a03cc00d177101ce0068ac280e3003448b406b801a2aea034c00d14cd019e0068a8680cb00345744063801a2a3a02ec00d155d015e0068a3c80ab00344e94051801a2932022c00d14e500f60068a5c8077003450d4031801a2782010c00d18c600340188c01260a003454f8afb006230041018021145a098c4d18cdd1fbe14dc61e8c3f00da02845ce4031801a318c00684030026314425a8021145a098c0188633133e30f4022804915f500c60068c63001a100c0098c51096a00340108a2d0806004c2908bd102b6098c1918d570c6600dc73790f30a4e1c0c1c3844b1739008600682f318c50056006867d1e923142008c4bf00250036008800d002a192c2ec855b007a44d426293a6801b00349d28010803750cc12982f513bd0036008855b261e003402e8014801b0034008801b030208a401d803102461f6438c808d0042019a018c01b001a00440188b1d021e2ab2018c00d003600440c08229007618c47f087ef0fea1fc438b8695011a00843d180b308060152010d1352826177c2ff87550612148c563400d801a0052008c05100ae00f4114800d0042100c008402180a2008401e822901da1fbc395801b006201a2008c0130cca055402880ed0fde1cac3258631020a004488383270f61008602b803d0452014432584c502aa0044028800d01da1fbc395802100261fd43dd804100c6147c4eb8df1110e26f2031c0130cca3cca02bc05100b6015c01e405b86520f64771940f02d224b4039805a80af08a407687ef0e56024c0a940319dc600c201dc057002a03b43f88631007602c40318a44807700f4114801501da1fbc39587f10c620cd419d861901f6087454289070075015e02b801501da1fc431889b1135a018e479804280af063c58a805680c30eac8d6405780ae005405880ed0fde1cac01e822902a60cec03380fb070a4dea02bc86f002a03b43f7872b007a08a411981e702a500ee01d8012808b199428f87a3210603f4335871f00761d4c0368307256a498425b83f105ba08340eb81db03b208bc47688410ca900de31987fe806315a4039402f89e201946b7806300ca23c433b803126c219843449051005e01047618343062a177c02b80370c86050c10081b700fa0114030884b145e17dc3ae8a39147601ac518406580c612248c586611d86190c2a5853700ca12a498d80f105c501960318ec3006241049b08643029a019458a83b319b1019626384890956024491f810680c71984038859100823f9c29b908f00ae00dc761905126c200c43218b15092e39f42b2856b062a19bc15483b3071e0e446fd822707f6150c0db941f00c337746648437086a38640318fc680af3b0c4308722807318cc9d140378ade3b0a018c4f11d8615bc2788031006e035c069854e806f00c409b84f126c20c6a018c64300c200c41628039008a13c401b40458a6e049201cc4f100e240842789361012e018420185dd24b602f42be403189e2063c03084030c862c1429b8535007201140188040808b0ea418540398faa02b4065854e80634c548108061160a14d429b90511d864d8414984030c8634cc34c842908ae16cc2a781b7054e237c0eb8139040204b43ea816f05a2) (ReplayFast.packedGroup 6 0x18cc00680cd00ca12d465a809301450036003804300420034000804306fa147c03a400d800209a431986671b8a1dbc71985550cd61c6c3e08753076a1ccc00690290b7602dc05e844d0772498425b94270df1001e05080430042032c224800106fa0404092805d0cce3c3c04e864b07c2350c0078ca3000e05740a6800d08361bda007c8c7256a0ed40064009800600840008009016202443618096801b177c2f081230cf50026000802100860024134800d0196371c02a815b02410036000826901c2010c1be90730bc61cbc1da87c1049e006494985df205201d2004c0e10086000402e80cd01b6053c83984490a3e1cbc394800f0f82422c05185b70c361414285852702ae006a001c003001a036400a800901da042c2ad8025005201ba004c00d0162000472d80fb002a0364001855b005200240378024801300242ad800d000202c472d80150c66034406c80b90cce01c4008870900390056000800d016218cc0018667018a1ffc06b84b5023203c4938400d8006176c021800d0c9217ac2e2855f1d521d2c08f828306b9003600193a5008600041be8019001a023c02a815b01aa05445bb813f191e32e4a268134801b000c0049435001a4c3c1b48099008600041be8dbd03460aba006c001008603c40ad8633274a03b41bd800d008a00f41db8128801b006400f804b020d00269cf8003801a000c00a80d90122156c01a801900120044040815e80130034001801501220024000401580020df402180e120e61cbc39487310e361a5484586e7002a00642f980ed002e33ac74285df0a4e008c0a98617016a00ec182822d262e45f423082a4802f17cc02180010046017c00b8119096a0192011c0b3015e02fa00bc0ed01c2010c30b805e802b038402185eb067e17142af83b50bc6099c0d185d6800702c407080430196049402e80010be6015400b815b03261b943bd8002801b005400680b0802b0034068809100020054004c0c5001100562ad8091060e03f400a401d810201f200ac0d900024ea403e80110101003658a800106fa0ecc39040098256025a001c0c30229000600080690006042406680cb00ce002430c8663242a0084397871b0d2a0232004c003021201cc004932500620c54006837b1eb615b47e0400d81ce016a004c003019618cc0668067021201cc0768009021e009c00e9027076a033c00c826706523ce47908d892061002600180670196033436c8027019d000e00686d9006203b40018051007a00247c180e1012d00263328043012d000e006803100e6000c0048663009e0082004c6d90046002400a40238c6608b41f880228063371c071402381da009c01840158c660054051808900d50026116801500c1000e058800d0db2027401183cb01fe000c03980430012014c00c8ce11d4e08fc01080e700f201fc00b8c7900ad00360068b1501c50036039803900c6040c03f800c80c70c541bd8ca901da329c33587330eb201fc006801700c63f740aa406381da058c1168f830116028c0c383ee807301cc18a83d90072018c02e80a101aa014406e8055002e08ac058807b01da010c9978f39096a177c293806d00fe31f2036d0671a3648840fc90350942126c386406380720f6403983150c6601b41168063016a040c03d8d1b012e099c0218f39206212d4293815703f101ee03f8c7e80db01cc030866500860242030c63301da018201cc07301da0c5401c8c931922018202bc05d07e2015201cc3d9062a01cc07a807f003200e402e8055002e31f403640398c6600e402b806d016900e6076807b01160244021932f0cca177c01c407b8c6603b4036801d0cca010c0524009879619241e8807b00124864043407984523722039c2fb000603ca034c00100f2027c0398069022e031c00c80d3003b0c14319801d02ca0d9a069c6650259031e08b809f00e601a411683050c6603dc2f59413006a099c06980c70c32409a07bc09f00e601a4319811701ee0c14030c7b30d2a018208bc51f025900060008021009201e498280d3008e027c31986630086147c3d9869500d20306184806080e303b407c8c8d030e0292000c049008e000403c851f0cca027c31987e70efa01c40618d1908ca09fc74940018086176c09683f30752170408b939f06f60304000412d8086011a014c12f005101be0f981e9134a3a7c13d402584724404037812d1d3e201c01240e581ca16720b3c1471e6904ce4f28d1f00823472009c013026505560aa803081d303a4177898324f105962f0802082c701ac116803c82c3386c0a48cd482b3056466781431c310566020814719a504160828f0902863442082c041020901b6036831501e631fc1f8414f8086147c2ef815901c2053c00c8ea9252600d429383b50042112419185e3066e09a43948d6b00c90566021851f0bbe18cc1be8159004211242f080190c923aa49498d43029a0ed418a80f31aa63ec4134808a82b30df42ec866f01260eca0a7c5df0bc20084a098267008633ac2f9805f0a3e21da091c649003104160a38d128103192c5ab4075819a019c06586c300f1004e802801280c3030c302401b83fa342489f8d68802b0564066801b0032056402b8163011605840408309062a01d402e837b195201840ab81230a3e00dc122908b076a039c19f8649002a44ec0f6813b029d018618483ab00c2)) (q (ReplayFast.packedGroup 5 0x1aec02940238036008c47580110c5a18a4312810b0042013c015800f09160eec1d583a306aa42547c480ad0be200ec01c80510492175a015c01b004202540f481d120960132014c03d0152011200ec0570061006609e8018802b002404a8e530216149400a80c9001600fa00bc05b0286052402e4015802a05840bf8f0b0292345200ac15902fe0412005c00b002a2502005c25d03c2051c42d40059a3e059c79d40038036001409c8d6f000a006c0a08061000a006c09e8141001600b400280b1003604f40a0800b006a005c0938021085a01042b2856f005600a4263866f0c5e0c7c0138337008e00dc001872f0e56015434a87530bbe007497885e8803b00741a68b82805319bc0c783ab0052051402385e90e5600745c18753069900ae00d8005027a050400580350042002c2b293b90ade042c263866f0c5e009c01b8333001e4b8c04a80431f6d009e4a8838f00b1005e00d8005027205042a7813d0016005c319810b0042295c01389b115160c846d8872f0e521ccc3bd86950e6a03ac6d18a850ade119412185fd0c0a31c464a847b05b200aa030c01b000a04f42b5800a80bf04e400d4013802628da007c013001d0036009800c8003029c000405d823a000202dc13300010166088800080af04dc000405580260434000405381060002028c5d10001013e3bc8000809b004c026404b8002004c34c40458a5a0002021c013223d01062c88000807b004c13a403ba65a000201cce49000100de00983b2806b196400040338c860002018c013063500be00983e2805b16ac000402980260c52013c01314dd009632d8000804713d4000402186ee000200fc36b00010016000801b1cee196c03b801f1cd6051c6738891262a412c0988e51000a025471a84d30296132c1a384c1081a00cc720401f885a00043a48e76803b004c016401b9ff2000200cd0510001005e000802f0161005602081e080273f44000400f84ea03948ab859c801b2b3405889f514de2f9402c8b688017000432e8645023500260178000800f15bc08d4003802203a4009400180024c140034001800e000c00480430002199c0c780ed0016037c06580b31cb6056c01b80fb211613cca0680bf0c4a14c46e5400b831e03b40218001004211240058019067e04ec00686670f661dec0618112801b18cc0778cad02a2021465d400b8086112407680010cce178448587c11b8a1ecc02a860b06c100260588001001203446e286950172030404b400981a202e428f801101ae025c25380f9001210b400c85ad027e3fea004c0d9000203e447783b7082a01f2003c00300020df4004800b00020df40108043000e) (q (ReplayFast.packedGroup 2 0x6402f84a7000a000c003803f002a00740054001803e0044006802d001200cc0a584cb001e0004316809b01762daa009c01f015602a4017803a800300cc00f80290012003c0ea80008023009400d4005802e0012006c009003602c4319804f002615942b580350042008c337800d006e009c31780110cca) (ReplayFast.packedGroup 0 0x100920032000c009003e004c214804f002200b4000804b01f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35698 : (runProg 6 (evenMask 217) (s35698,get4 s35698 0) p35698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h54 h56 h64 h76 h84 h90 h98 h106 h107 h110 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u114 (R u106 (R u98 Z1746 98) 106) 114)
  have u100 := (R u114 (R u106 (R u98 Z1752 98) 106) 114)
  have u102 := (R u114 (R u106 (R u98 Z1755 98) 106) 114)
  have u66 := (R u114 (R u106 (R u98 Z1758 98) 106) 114)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,Z7843,(R u1 Z3 1)⟩,⟨(R u76 Z802 76),(R Z4997 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1646,Z5648,Z1646,Z1646⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6986,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4199,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R (R Z5136 u84 84) u100 100),Z1058,Z1058⟩,⟨(R u7 Z1997 7),(R Z6063 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7176,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4387 u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u56 Z1191 56),(R Z5319 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2310,Z6761,Z2310,Z2310⟩,⟨Z3505,(R Z7358 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z656,Z4636,Z656,Z656⟩,⟨Z1461,(R Z5473 u107 107),Z1461,Z1461⟩,⟨(R Z2635 u52 52),Z6869,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,Z7581,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z5032,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R (R Z5691 u48 48) u100 100),Z1787,Z1787⟩,⟨(R u57 Z2948 57),Z7023,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5195 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2046 56),(R Z6455 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3355,Z7216,Z3355,Z3355⟩⟩,⟨⟨(R Z545 u107 107),(R Z4435 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1239 57),(R Z5350 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2358 62),Z6789,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3545,Z7420,Z3545,Z3545⟩⟩,⟨⟨Z692,Z4715,Z692,Z692⟩,⟨(R Z1497 u125 125),(R Z5512 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2658,Z6892,Z2658,Z2658⟩,⟨Z3742,Z7614,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,(R (R Z5075 u84 84) u90 90),Z928,Z928⟩,⟨Z1873,(R Z5791 u107 107),Z1873,Z1873⟩,⟨(R u57 Z3034 57),Z7063,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4288 u48 48) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1119,Z5231,Z1119,Z1119⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6695 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3415,Z7283,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z588 76),(R Z4484 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1355,(R (R Z5386 u90 90) u107 107),Z1355,Z1355⟩,⟨Z2487,Z6813,Z2487,Z2487⟩,⟨Z3594,Z7489,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),Z4933,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z5559 u48 48),Z1574,Z1574⟩,⟨Z2749,(R Z6922 u28 28),Z2749,Z2749⟩,⟨Z3801,(R (R Z7695 u28 28) u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5107 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1928,(R Z5845 u48 48),Z1928,Z1928⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7130 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4339,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),(R Z5266 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z6738 u28 28),Z2210,Z2210⟩,⟨Z3452,(R Z7322 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z621,(R Z4545 u102 102),Z621,Z621⟩,⟨Z1384,Z5429,Z1384,Z1384⟩,⟨(R u121 Z2548 121),(R Z6839 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7516,Z3644,Z3644⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4964,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u127 Z1598 127),(R (R Z5599 u102 102) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u56 Z2826 56),(R Z6961 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3833,(R Z7751 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R Z7849 u52 52),(R u1 Z7 1)⟩,⟨Z811,(R Z5004 u102 102),Z811,Z811⟩,⟨(R Z1656 u128 128),(R (R Z5661 u100 100) u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2935 57),(R Z6996 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4207 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,(R (R Z5157 u84 84) u107 107),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6245,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,Z7181,Z3321,Z3321⟩⟩,⟨⟨(R u106 Z473 106),(R Z4395 u48 48),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u56 Z1200 56),(R (R Z5328 u90 90) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2319,Z6767,Z2319,Z2319⟩,⟨Z3515,Z7378,Z3515,Z3515⟩⟩,⟨⟨Z665,(R Z4654 u48 48),Z665,Z665⟩,⟨(R Z1471 u30 30),(R Z5479 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2642,(R Z6876 u52 52),Z2642,Z2642⟩,⟨Z3696,Z7585,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4074 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5040 u48 48),Z864,Z864⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R Z5720 u102 102) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,⟨(R u121 Z2961 121),Z7028,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4259 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1104,(R Z5200 u90 90),Z1104,Z1104⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6495 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3373,(R Z7238 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z576 76),(R Z4443 u48 48),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1274 121),(R (R (R Z5356 u48 48) u90 90) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2423 u48 48),(R Z6796 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3563,(R Z7446 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z703 u110 110),(R Z4908 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1535 126),(R (R Z5523 u100 100) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2665,Z6897,Z2665,Z2665⟩,⟨Z3753,(R Z7625 u52 52),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4123 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z943,(R (R (R Z5081 u48 48) u84 84) u90 90),Z943,Z943⟩,⟨Z1879,(R (R Z5798 u48 48) u107 107),Z1879,Z1879⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7070,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4300 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1125,(R Z5238 u107 107),Z1125,Z1125⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6717,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3424,Z7294,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z592 76),(R Z4495 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1361,(R Z5393 u90 90),Z1361,Z1361⟩,⟨(R Z2502 u110 110),Z6818,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3609,Z7494,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4941 u90 90) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,(R Z5567 u48 48),Z1580,Z1580⟩,⟨Z2758,Z6932,Z2758,Z2758⟩,⟨Z3809,Z7714,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z265,(R Z4160 u84 84),Z265,Z265⟩,⟨Z1032,(R (R Z5115 u84 84) u100 100),Z1032,Z1032⟩,⟨(R (R Z1949 u34 34) u54 54),Z5959,(R (R Z1949 u34 34) u54 54),(R (R Z1949 u34 34) u54 54)⟩,⟨(R u62 Z3182 62),Z7138,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4344 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R Z5283 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,Z6744,Z2250,Z2250⟩,⟨Z3458,(R Z7333 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z631,(R Z4591 u107 107),Z631,Z631⟩,⟨Z1389,(R Z5436 u48 48),Z1389,Z1389⟩,⟨(R u114 (R u98 Z2596 98) 114),(R Z6845 u28 28),(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,⟨Z3651,(R Z7520 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z785 76),(R Z4972 u48 48),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2851 u63 63),(R Z6969 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3840,(R (R Z7761 u28 28) u52 52),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3915,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5010 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1678 1),(R (R Z5676 u100 100) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2940 57),Z7002,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4220 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1075,(R (R Z5165 u48 48) u84 84),Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z6357,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,Z7189,Z3328,Z3328⟩⟩,⟨⟨Z512,Z4408,Z512,Z512⟩,⟨Z1222,(R Z5338 u90 90),Z1222,Z1222⟩,⟨Z2334,Z6772,Z2334,Z2334⟩,⟨Z3522,Z7388,Z3522,Z3522⟩⟩,⟨⟨(R Z676 u30 30),(R Z4666 u48 48),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1475,Z5486,Z1475,Z1475⟩,⟨Z2646,Z6884,Z2646,Z2646⟩,⟨Z3727,(R Z7591 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4087 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u50 50),(R (R Z5062 u84 84) u102 102),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1823,(R Z5728 u102 102),Z1823,Z1823⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7036 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4267 u90 90) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z5210 u100 100),Z1108,Z1108⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6543 u28 28),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z3382,Z7244,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4470 u100 100) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2429,Z6801,Z2429,Z2429⟩,⟨Z3569,(R (R Z7451 u28 28) u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4914 u48 48) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),(R Z5530 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2731,Z6905,Z2731,Z2731⟩,⟨Z3763,Z7637,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z4131 u84 84),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R (R Z5090 u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R Z5812 u107 107),Z1894,Z1894⟩,⟨(R (R Z3092 u52 52) u64 64),Z7077,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4315,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨Z2196,Z6725,Z2196,Z2196⟩,⟨Z3430,Z7301,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z596 76),(R Z4506 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1369,(R (R Z5401 u48 48) u90 90),Z1369,Z1369⟩,⟨Z2507,(R Z6829 u28 28),Z2507,Z2507⟩,⟨Z3614,(R Z7502 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R Z4948 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),Z5582,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2767 u125 125),Z6939,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3824,Z7724,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z269,(R Z4170 u84 84),Z269,Z269⟩,⟨Z1046,(R Z5123 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z6011,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z3254 127),(R Z7156 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4355,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5290,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2280 106),Z6749,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3472,Z7342,Z3472,Z3472⟩⟩,⟨⟨Z646,(R Z4603 u107 107),Z646,Z646⟩,⟨Z1393,(R (R Z5447 u48 48) u100 100),Z1393,Z1393⟩,⟨(R u114 (R u98 Z2605 98) 114),Z6852,(R u114 (R u98 Z2605 98) 114),(R u114 (R u98 Z2605 98) 114)⟩,⟨Z3663,Z7547,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z791 76),(R Z4982 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1633,(R Z5623 u107 107),Z1633,Z1633⟩,⟨(R u127 Z2865 127),Z6975,(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z3860,Z7787,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4055,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5025 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,(R Z5683 u100 100),Z1768,Z1768⟩,⟨(R u57 Z2944 57),Z7017,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4227 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R (R Z5173 u48 48) u84 84),Z1082,Z1082⟩,⟨Z2030,(R Z6409 u28 28),Z2030,Z2030⟩,⟨Z3341,Z7202,Z3341,Z3341⟩⟩,⟨⟨Z519,(R Z4422 u100 100),Z519,Z519⟩,⟨(R Z1232 u120 120),(R Z5344 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6780,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3530,(R Z7413 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z680,Z4701,Z680,Z680⟩,⟨Z1487,Z5499,Z1487,Z1487⟩,⟨Z2651,Z6888,Z2651,Z2651⟩,⟨Z3735,(R (R Z7595 u28 28) u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4096 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,(R Z5068 u84 84),Z919,Z919⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z5736 u48 48) u102 102),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u57 Z3021 57),Z7055,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4280 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1113,Z5218,Z1113,Z1113⟩,⟨(R u57 Z2099 57),Z6633,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3388,(R (R Z7255 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4479 u100 100) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1312 u28 28),(R (R Z5371 u90 90) u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u127 Z2441 127),Z6806,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3579,(R Z7472 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),Z4924,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,(R Z5540 u102 102),Z1555,Z1555⟩,⟨(R Z2741 u54 54),Z6918,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3787,(R Z7688 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,(R Z5097 u84 84),Z971,Z971⟩,⟨(R (R Z1920 u97 97) u102 102),Z5828,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z3106,Z7100,Z3106,Z3106⟩⟩,⟨⟨Z386,(R Z4328 u102 102),Z386,Z386⟩,⟨(R u7 Z1139 7),(R (R Z5251 u48 48) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2206,Z6731,Z2206,Z2206⟩,⟨Z3446,Z7313,Z3446,Z3446⟩⟩,⟨⟨Z603,(R (R Z4528 u48 48) u102 102),Z603,Z603⟩,⟨Z1375,(R Z5419 u100 100),Z1375,Z1375⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6834,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3619,Z7508,Z3619,Z3619⟩⟩,⟨⟨Z761,(R Z4957 u107 107),Z761,Z761⟩,⟨(R u127 Z1592 127),(R (R Z5591 u48 48) u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6953,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,⟨Z3828,(R Z7735 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R Z4184 u84 84),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1051,(R (R Z5130 u84 84) u100 100),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6049,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7168 u52 52),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z436,(R Z4374 u100 100),Z436,Z436⟩,⟨(R u71 Z1175 71),Z5305,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z6754 u28 28),Z2295,Z2295⟩,⟨Z3498,(R Z7351 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z651,(R Z4623 u48 48),Z651,Z651⟩,⟨(R u76 Z1439 76),(R Z5456 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2629,Z6865,Z2629,Z2629⟩,⟨Z3674,(R Z7562 u52 52),Z3674,Z3674⟩⟩,⟨⟨Z798,(R (R Z4991 u100 100) u102 102),Z798,Z798⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨(R Z2874 u120 120),(R Z6980 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3864,Z7824,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7844 u52 52),(R u1 Z4 1)⟩,⟨(R u76 Z803 76),(R Z4998 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1649,(R (R Z5655 u100 100) u102 102),Z1649,Z1649⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6988,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4200,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R (R Z5140 u84 84) u102 102),Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z6073,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,Z7177,Z3317,Z3317⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4388 u107 107),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1193,(R (R Z5320 u48 48) u90 90),Z1193,Z1193⟩,⟨Z2313,(R Z6762 u52 52),Z2313,Z2313⟩,⟨Z3506,Z7363,Z3506,Z3506⟩⟩,⟨⟨Z657,Z4642,Z657,Z657⟩,⟨Z1464,(R (R Z5474 u48 48) u107 107),Z1464,Z1464⟩,⟨(R Z2637 u52 52),Z6870,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3690,Z7582,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5703 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2955 121),Z7024,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5196 u90 90) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2049 56),Z6469,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z573 76),(R Z4436 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5352 u90 90) u100 100) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2368 62),(R Z6791 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3547,Z7427,Z3547,Z3547⟩⟩,⟨⟨(R Z700 u110 110),Z4716,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1498 u125 125),Z5513,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2660,Z6894,Z2660,Z2660⟩,⟨Z3749,(R Z7616 u52 52),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4114,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R (R (R Z5076 u84 84) u90 90) u100 100),Z938,Z938⟩,⟨Z1874,(R Z5792 u107 107),Z1874,Z1874⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7064,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4295 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1121,Z5233,Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z6713,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,Z7284,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4486 u48 48) u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1358,(R (R Z5388 u90 90) u107 107),Z1358,Z1358⟩,⟨Z2489,Z6814,Z2489,Z2489⟩,⟨Z3595,Z7490,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),Z4935,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),Z5561,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2751,Z6923,Z2751,Z2751⟩,⟨Z3803,Z7698,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4155 u84 84) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5108 u48 48) u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1939,(R Z5848 u48 48),Z1939,Z1939⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4340,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R Z5277 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6739,Z2212,Z2212⟩,⟨Z3454,Z7325,Z3454,Z3454⟩⟩,⟨⟨Z625,(R Z4547 u102 102),Z625,Z625⟩,⟨Z1385,(R Z5431 u100 100),Z1385,Z1385⟩,⟨(R u121 Z2551 121),(R Z6841 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,Z7517,Z3645,Z3645⟩⟩,⟨⟨(R Z782 u48 48),(R Z4967 u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1600,(R Z5600 u102 102),Z1600,Z1600⟩,⟨(R u56 Z2831 56),Z6964,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3835,(R (R Z7752 u28 28) u52 52),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z5005 u48 48) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),(R (R Z5672 u100 100) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2936 57),(R Z6997 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4208 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,(R (R (R Z5158 u48 48) u84 84) u107 107),Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6247,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,Z7184,Z3322,Z3322⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4396 u48 48),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u56 Z1202 56),(R (R Z5329 u90 90) u102 102),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2320,Z6768,Z2320,Z2320⟩,⟨Z3517,Z7379,Z3517,Z3517⟩⟩,⟨⟨Z667,(R Z4655 u48 48),Z667,Z667⟩,⟨(R Z1472 u30 30),(R Z5481 u48 48),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2643,Z6878,Z2643,Z2643⟩,⟨Z3716,(R Z7586 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4076 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z865,Z5049,Z865,Z865⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z5723 u102 102) u107 107),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u121 Z2962 121),(R Z7029 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4260 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R (R Z5201 u48 48) u90 90),Z1105,Z1105⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6507,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3375,Z7241,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z577 76),(R Z4444 u48 48),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1276 121),(R (R Z5358 u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6797,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3564,(R Z7447 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4909 u84 84) u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1536 126),(R Z5524 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u114 Z2694 114),Z6898,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3754,(R Z7628 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4124 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z956,(R (R Z5084 u84 84) u90 90),Z956,Z956⟩,⟨Z1883,(R (R Z5800 u48 48) u107 107),Z1883,Z1883⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7072 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4305 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1126,Z5239,Z1126,Z1126⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6719,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3425,Z7295,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z593 76),(R Z4498 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1363 u28 28),(R Z5395 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6822,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3610,Z7496,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4943 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1583 127),(R Z5568 u48 48),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2761,Z6933,Z2761,Z2761⟩,⟨Z3818,Z7715,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z266,(R (R Z4162 u48 48) u84 84),Z266,Z266⟩,⟨Z1038,(R (R Z5118 u84 84) u107 107),Z1038,Z1038⟩,⟨(R (R Z1950 u34 34) u54 54),Z5967,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z7153,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4351,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z5285 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6745,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3469,Z7334,Z3469,Z3469⟩⟩,⟨⟨Z632,(R Z4592 u107 107),Z632,Z632⟩,⟨Z1390,Z5439,Z1390,Z1390⟩,⟨(R u114 (R u98 Z2598 98) 114),(R (R Z6846 u28 28) u52 52),(R u114 (R u98 Z2598 98) 114),(R u114 (R u98 Z2598 98) 114)⟩,⟨Z3656,(R Z7524 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z787,Z4977,Z787,Z787⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5618 u48 48) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2862 127),Z6971,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3854,(R (R Z7764 u28 28) u52 52),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3939 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z5021 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1680 u34 34),(R (R Z5678 u100 100) u107 107),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u57 Z2941 57),Z7003,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4221,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R Z5167 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6359,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,Z7195,Z3333,Z3333⟩⟩,⟨⟨(R Z514 u12 12),Z4414,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1229 u84 84),(R (R Z5340 u90 90) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,Z6774,Z2336,Z2336⟩,⟨Z3524,(R Z7393 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z677 u30 30),(R Z4667 u48 48),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1476,(R Z5489 u48 48),Z1476,Z1476⟩,⟨Z2647,Z6885,Z2647,Z2647⟩,⟨Z3729,(R Z7592 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,⟨(R u114 Z897 114),(R (R Z5064 u84 84) u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1825,(R Z5730 u102 102),Z1825,Z1825⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7046,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4271 u90 90) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1109,(R Z5213 u107 107),Z1109,Z1109⟩,⟨Z2083,(R Z6551 u28 28),Z2083,Z2083⟩,⟨Z3384,(R Z7246 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4472 u100 100) u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1282 u90 90),(R (R Z5365 u90 90) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 Z2430 127),Z6802,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3570,Z7454,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R Z4919 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1547 u90 90),(R Z5534 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2735,Z6910,Z2735,Z2735⟩,⟨Z3765,Z7639,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z194,(R Z4132 u84 84),Z194,Z194⟩,⟨(R Z967 u84 84),(R (R Z5093 u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z5818 u48 48),Z1897,Z1897⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7088,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4316,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R (R Z5247 u100 100) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z6726,Z2198,Z2198⟩,⟨Z3441,Z7307,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z597 76),(R Z4524 u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1372,(R Z5408 u90 90),Z1372,Z1372⟩,⟨(R u57 Z2518 57),Z6830,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z7503,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R Z4950 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1589 127),(R (R Z5587 u100 100) u102 102),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2769 u125 125),Z6940,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3825,(R Z7725 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z270,(R Z4171 u84 84),Z270,Z270⟩,⟨Z1047,(R Z5125 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1986 7),Z6029,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3255 127),Z7163,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4356,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5293 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6750,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3489,Z7346,Z3489,Z3489⟩⟩,⟨⟨Z647,(R Z4614 u107 107),Z647,Z647⟩,⟨(R u76 Z1426 76),(R Z5450 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6854 u52 52),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3666,Z7548,Z3666,Z3666⟩⟩,⟨⟨(R u76 Z795 76),Z4983,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1634,(R Z5625 u48 48),Z1634,Z1634⟩,⟨(R u127 Z2866 127),Z6976,(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z3861,Z7818,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5027 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,(R Z5685 u100 100),Z1770,Z1770⟩,⟨(R u57 Z2945 57),Z7018,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4235,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,(R (R Z5176 u48 48) u84 84),Z1088,Z1088⟩,⟨(R u56 Z2033 56),(R Z6411 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z522 76),(R Z4423 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5345 u48 48) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6783 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3531,Z7416,Z3531,Z3531⟩⟩,⟨⟨Z681,Z4703,Z681,Z681⟩,⟨Z1490,Z5501,Z1490,Z1490⟩,⟨Z2652,Z6889,Z2652,Z2652⟩,⟨Z3738,(R Z7596 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4103,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z922,(R Z5069 u84 84),Z922,Z922⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5745 u102 102),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u57 Z3022 57),Z7056,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4283 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z6653,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,Z7273,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4480 u100 100) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5382 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u127 Z2443 127),Z6807,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3589,Z7479,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R Z4926 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1558,(R Z5551 u107 107),Z1558,Z1558⟩,⟨(R Z2743 u54 54),Z6919,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3789,(R Z7690 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4142 u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,(R Z5098 u84 84),Z973,Z973⟩,⟨(R (R Z1922 u97 97) u102 102),Z5830,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z3117,Z7102,Z3117,Z3117⟩⟩,⟨⟨Z387,(R Z4334 u107 107),Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z5256 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z6732,Z2207,Z2207⟩,⟨Z3447,Z7314,Z3447,Z3447⟩⟩,⟨⟨Z609,(R Z4535 u102 102),Z609,Z609⟩,⟨Z1376,(R Z5422 u107 107),Z1376,Z1376⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6835,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3620,(R Z7512 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z772,Z4958,Z772,Z772⟩,⟨(R u127 Z1594 127),(R Z5593 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2807 126),Z6954,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3829,(R (R Z7739 u28 28) u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R Z4191 u90 90),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1053,(R (R (R Z5131 u48 48) u84 84) u100 100),Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z6053,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7170 u52 52),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,(R Z4376 u100 100),Z440,Z440⟩,⟨Z1182,Z5308,Z1182,Z1182⟩,⟨Z2297,Z6757,Z2297,Z2297⟩,⟨Z3500,(R Z7353 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z652,(R Z4624 u48 48),Z652,Z652⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5457 u48 48) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2632,Z6866,Z2632,Z2632⟩,⟨Z3675,(R Z7568 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z799,(R (R Z4993 u100 100) u107 107),Z799,Z799⟩,⟨Z1640,(R Z5634 u48 48),Z1640,Z1640⟩,⟨(R u56 Z2888 56),Z6981,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3866,(R Z7825 u52 52),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,Z7845,(R u1 Z5 1)⟩,⟨Z804,(R Z5000 u100 100),Z804,Z804⟩,⟨(R Z1654 u128 128),(R (R (R Z5656 u48 48) u100 100) u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6994 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4203,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,(R (R (R Z5141 u48 48) u84 84) u102 102),Z1064,Z1064⟩,⟨(R u71 Z2010 71),Z6075,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,(R Z7178 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z467 76),Z4391,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u56 Z1195 56),(R Z5323 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2316,Z6764,Z2316,Z2316⟩,⟨Z3510,Z7364,Z3510,Z3510⟩⟩,⟨⟨Z659,Z4643,Z659,Z659⟩,⟨(R Z1469 u30 30),(R Z5476 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2638 u52 52),Z6874,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3691,Z7583,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4068,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z856 65),(R Z5037 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,(R (R Z5717 u102 102) u107 107),Z1790,Z1790⟩,⟨(R u121 Z2956 121),(R Z7025 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4255 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5197 u90 90) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2052 u48 48),Z6475,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z574 76),Z4439,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1245 57),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6794,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3548,(R Z7434 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z701 u110 110),(R Z4904 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1499 u125 125),(R Z5514 u48 48),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2661,Z6895,Z2661,Z2661⟩,⟨Z3750,Z7623,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,⟨Z940,(R (R (R Z5077 u84 84) u90 90) u102 102),Z940,Z940⟩,⟨Z1876,(R Z5794 u107 107),Z1876,Z1876⟩,⟨(R u121 Z3046 121),Z7068,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4298 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1123,(R Z5235 u100 100),Z1123,Z1123⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6715,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3418,(R Z7285 u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4488 u48 48) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1359,(R (R Z5390 u48 48) u90 90),Z1359,Z1359⟩,⟨Z2498,Z6815,Z2498,Z2498⟩,⟨Z3596,(R Z7491 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),(R Z4939 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),Z5562,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2755,Z6925,Z2755,Z2755⟩,⟨Z3805,(R Z7703 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4156 u84 84) u107 107),Z247,Z247⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5111 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5864,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4342 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R (R Z5278 u48 48) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z6741,Z2213,Z2213⟩,⟨Z3455,Z7326,Z3455,Z3455⟩⟩,⟨⟨Z628,(R Z4548 u102 102),Z628,Z628⟩,⟨Z1386,(R Z5434 u107 107),Z1386,Z1386⟩,⟨(R u114 (R u98 Z2589 98) 114),(R Z6843 u28 28),(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,⟨Z3647,Z7518,Z3647,Z3647⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z4968 u102 102),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1606,(R (R Z5601 u48 48) u102 102),Z1606,Z1606⟩,⟨(R u56 Z2832 56),Z6965,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3837,(R Z7759 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5007 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1658 u128 128),(R (R (R Z5673 u48 48) u100 100) u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2938 57),(R Z6998 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4211 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1073,(R (R Z5160 u84 84) u107 107),Z1073,Z1073⟩,⟨(R u71 Z2018 71),(R Z6255 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R Z7186 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z493,Z4403,Z493,Z493⟩,⟨Z1203,(R (R Z5331 u90 90) u107 107),Z1203,Z1203⟩,⟨Z2321,(R Z6769 u28 28),Z2321,Z2321⟩,⟨Z3519,Z7383,Z3519,Z3519⟩⟩,⟨⟨(R Z673 u30 30),(R Z4659 u48 48),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1473,Z5483,Z1473,Z1473⟩,⟨Z2644,(R Z6879 u52 52),Z2644,Z2644⟩,⟨Z3722,(R Z7588 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4080 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z875,Z5052,Z875,Z875⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R Z5725 u48 48) u102 102),(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,⟨(R u121 Z2963 121),Z7030,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4263 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1106,(R Z5203 u90 90),Z1106,Z1106⟩,⟨(R (R Z2080 u102 102) u120 120),Z6509,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3376,Z7242,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z578 76),Z4451,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1277 121),(R (R Z5359 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6799,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3566,(R Z7448 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z705,(R (R Z4910 u84 84) u102 102),Z705,Z705⟩,⟨(R u126 Z1541 126),(R (R Z5525 u48 48) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6899 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3756,(R Z7633 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4127 u84 84) u90 90),Z164,Z164⟩,⟨Z958,(R (R Z5086 u84 84) u90 90),Z958,Z958⟩,⟨Z1885,(R Z5807 u107 107),Z1885,Z1885⟩,⟨(R u121 Z3059 121),Z7073,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4307 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,(R Z5240 u48 48),Z1127,Z1127⟩,⟨Z2191,Z6720,Z2191,Z2191⟩,⟨Z3427,Z7298,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z594 76),(R Z4499 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1364 u28 28),(R (R Z5398 u48 48) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6824,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3611,Z7497,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R Z4944 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,(R Z5570 u48 48),Z1585,Z1585⟩,⟨Z2764,Z6934,Z2764,Z2764⟩,⟨Z3822,(R Z7716 u52 52),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4163 u48 48) u84 84),Z267,Z267⟩,⟨Z1041,(R Z5119 u84 84),Z1041,Z1041⟩,⟨Z1977,Z6001,Z1977,Z1977⟩,⟨(R u126 Z3208 126),Z7154,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4353,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5287,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2265 u12 12) u42 42) u48 48),(R Z6746 u52 52),(R (R (R Z2265 u12 12) u42 42) u48 48),(R (R (R Z2265 u12 12) u42 42) u48 48)⟩,⟨Z3470,Z7336,Z3470,Z3470⟩⟩,⟨⟨Z635,(R (R Z4594 u48 48) u107 107),Z635,Z635⟩,⟨Z1391,(R (R Z5445 u100 100) u107 107),Z1391,Z1391⟩,⟨(R u114 Z2599 114),(R Z6847 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3658,(R Z7526 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z788,(R Z4979 u100 100),Z788,Z788⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5620 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2863,(R Z6972 u28 28),Z2863,Z2863⟩,⟨Z3858,(R (R Z7766 u28 28) u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3947 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R (R Z5022 u48 48) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5680 u48 48) u100 100),Z1765,Z1765⟩,⟨(R u57 Z2942 57),Z7004,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4223,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,(R Z5168 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6383,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z7197,Z3335,Z3335⟩⟩,⟨⟨(R Z515 u12 12),Z4415,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5341 u90 90) u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6775,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3527,Z7404,Z3527,Z3527⟩⟩,⟨⟨(R Z678 u30 30),(R Z4668 u48 48),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1484,(R Z5490 u48 48),Z1484,Z1484⟩,⟨Z2648,Z6886,Z2648,Z2648⟩,⟨Z3732,(R Z7593 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5065 u84 84),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1827,(R (R Z5733 u48 48) u102 102),Z1827,Z1827⟩,⟨Z3018,Z7048,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4272 u90 90) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1110,Z5214,Z1110,Z1110⟩,⟨(R u57 Z2095 57),(R Z6559 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,(R Z7250 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4477 u100 100) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5366 u48 48) u90 90) u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u127 Z2435 127),Z6803,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3572,Z7469,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z4921 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R (R Z5535 u48 48) u102 102),Z1553,Z1553⟩,⟨Z2738,Z6911,Z2738,Z2738⟩,⟨Z3784,(R (R Z7650 u28 28) u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4135 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),(R Z5094 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1911,(R Z5819 u48 48),Z1911,Z1911⟩,⟨(R (R Z3094 u28 28) u64 64),Z7090,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4319,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R (R Z5249 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z6727,Z2200,Z2200⟩,⟨Z3443,Z7308,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4526 u48 48) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1373,(R Z5410 u90 90),Z1373,Z1373⟩,⟨(R u57 Z2524 57),Z6832,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3616,Z7505,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R Z4954 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,(R (R Z5589 u100 100) u107 107),Z1590,Z1590⟩,⟨(R Z2770 u125 125),Z6941,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3826,(R Z7728 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z271,(R Z4172 u84 84),Z271,Z271⟩,⟨Z1049,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6031,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z3256 127),Z7164,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5294 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6751,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3493,Z7347,Z3493,Z3493⟩⟩,⟨⟨Z649,(R Z4615 u107 107),Z649,Z649⟩,⟨Z1427,(R Z5452 u100 100),Z1427,Z1427⟩,⟨Z2613,Z6863,Z2613,Z2613⟩,⟨Z3670,(R Z7550 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z796 76),(R Z4984 u48 48),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1635,Z5627,Z1635,Z1635⟩,⟨(R u127 Z2868 127),Z6977,(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z3862,(R Z7821 u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4059 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5029 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R (R Z5688 u48 48) u100 100),Z1771,Z1771⟩,⟨(R u57 Z2946 57),(R Z7020 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4239,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1097 u30 30),(R Z5185 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2042 56),Z6431,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z525 76),(R Z4427 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5347 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),Z6786,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3533,Z7417,Z3533,Z3533⟩⟩,⟨⟨Z684,Z4704,Z684,Z684⟩,⟨(R Z1495 u125 125),Z5504,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2656,Z6890,Z2656,Z2656⟩,⟨Z3739,(R Z7603 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4105,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,(R Z5071 u84 84),Z924,Z924⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5748 u102 102),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u57 Z3032 57),Z7059,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4284 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1115,(R Z5223 u100 100),Z1115,Z1115⟩,⟨(R u57 Z2102 57),Z6675,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,Z7274,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z586 76),(R Z4481 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1341,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1341,Z1341⟩,⟨(R Z2449 u107 107),(R Z6808 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3591,(R Z7481 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),Z4929,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1559,(R (R Z5552 u48 48) u107 107),Z1559,Z1559⟩,⟨(R Z2744 u54 54),Z6920,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3791,(R Z7691 u28 28),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4144 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5100 u84 84),Z976,Z976⟩,⟨(R Z1923 u97 97),Z5833,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7121,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4335 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z5260 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2208,Z6733,Z2208,Z2208⟩,⟨Z3449,Z7316,Z3449,Z3449⟩⟩,⟨⟨Z615,(R Z4539 u102 102),Z615,Z615⟩,⟨Z1378,(R Z5424 u48 48),Z1378,Z1378⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6836,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3627,Z7513,Z3627,Z3627⟩⟩,⟨⟨(R Z779 u12 12),(R Z4959 u48 48),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1595 127),(R Z5594 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6955,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3830,(R Z7749 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z297 u102 102),Z4195,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1054,(R (R Z5133 u84 84) u100 100),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6057,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7174,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z446,(R Z4379 u102 102),Z446,Z446⟩,⟨Z1183,(R (R Z5315 u90 90) u100 100),Z1183,Z1183⟩,⟨Z2300,Z6759,Z2300,Z2300⟩,⟨Z3501,(R Z7355 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z653,Z4631,Z653,Z653⟩,⟨Z1447,(R Z5460 u102 102),Z1447,Z1447⟩,⟨Z2633,(R Z6867 u52 52),Z2633,Z2633⟩,⟨Z3677,(R Z7576 u52 52),Z3677,Z3677⟩⟩,⟨⟨Z800,(R Z4994 u100 100),Z800,Z800⟩,⟨Z1643,(R Z5636 u48 48),Z1643,Z1643⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6982 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z3868,(R Z7828 u52 52),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R Z7848 u52 52),(R u1 Z6 1)⟩,⟨Z808,(R (R Z5003 u102 102) u107 107),Z808,Z808⟩,⟨(R Z1655 u128 128),(R (R Z5659 u100 100) u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2933 57),(R Z6995 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4206 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,(R (R Z5146 u84 84) u102 102),Z1067,Z1067⟩,⟨(R u71 Z2012 71),(R Z6195 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,Z7179,Z3319,Z3319⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4392,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u56 Z1197 56),(R Z5325 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2318,Z6765,Z2318,Z2318⟩,⟨Z3512,Z7366,Z3512,Z3512⟩⟩,⟨⟨Z663,Z4644,Z663,Z663⟩,⟨(R Z1470 u30 30),(R Z5477 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2640,Z6875,Z2640,Z2640⟩,⟨Z3692,Z7584,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z5038 u48 48),Z859,Z859⟩,⟨Z1791,(R (R (R Z5718 u48 48) u102 102) u107 107),Z1791,Z1791⟩,⟨(R u121 Z2957 121),Z7026,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4256 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R (R Z5199 u90 90) u107 107),Z1103,Z1103⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z6493 u28 28),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z3372,Z7222,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z575 76),(R Z4442 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1248 57),(R (R Z5355 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,⟨Z3550,Z7437,Z3550,Z3550⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4905 u84 84) u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1530 126),Z5519,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2663,Z6896,Z2663,Z2663⟩,⟨Z3752,Z7624,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z160,Z4116,Z160,Z160⟩,⟨Z942,(R (R Z5080 u84 84) u90 90),Z942,Z942⟩,⟨Z1877,(R (R Z5797 u48 48) u107 107),Z1877,Z1877⟩,⟨(R u121 Z3048 121),Z7069,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4299 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1124,(R Z5236 u102 102),Z1124,Z1124⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6716,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3422,Z7293,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z591 76),(R Z4494 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1360,(R Z5392 u90 90),Z1360,Z1360⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6816 u52 52),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3606,Z7492,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4940 u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),Z5564,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2757,Z6926,Z2757,Z2757⟩,⟨Z3806,Z7713,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z262,(R Z4159 u84 84),Z262,Z262⟩,⟨Z1023,(R Z5113 u84 84),Z1023,Z1023⟩,⟨(R Z1948 u54 54),Z5957,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7135 u28 28) u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4343 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5280 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z6743,Z2242,Z2242⟩,⟨Z3456,Z7332,Z3456,Z3456⟩⟩,⟨⟨Z629,(R Z4590 u107 107),Z629,Z629⟩,⟨Z1388,Z5435,Z1388,Z1388⟩,⟨(R u114 (R u98 Z2592 98) 114),(R Z6844 u28 28),(R u114 (R u98 Z2592 98) 114),(R u114 (R u98 Z2592 98) 114)⟩,⟨Z3649,Z7519,Z3649,Z3649⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4971,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1614,(R Z5606 u102 102),Z1614,Z1614⟩,⟨Z2838,Z6966,Z2838,Z2838⟩,⟨Z3839,(R Z7760 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3903 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z821 1),(R Z5008 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1672 1),(R (R Z5675 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4219 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1074,(R (R Z5163 u84 84) u107 107),Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z6265,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z7187,Z3326,Z3326⟩⟩,⟨⟨Z506,Z4407,Z506,Z506⟩,⟨Z1210,(R (R Z5333 u48 48) u90 90),Z1210,Z1210⟩,⟨Z2332,Z6770,Z2332,Z2332⟩,⟨Z3521,Z7387,Z3521,Z3521⟩⟩,⟨⟨(R Z675 u30 30),(R Z4660 u48 48),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1474,Z5484,Z1474,Z1474⟩,⟨Z2645,Z6880,Z2645,Z2645⟩,⟨Z3725,(R Z7590 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z881,(R (R Z5057 u84 84) u90 90),Z881,Z881⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5727 u102 102),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7032 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4266 u90 90) u100 100),Z334,Z334⟩,⟨Z1107,(R Z5206 u90 90),Z1107,Z1107⟩,⟨(R (R Z2081 u100 100) u120 120),Z6515,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3380,Z7243,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z579 76),Z4455,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1279 121),(R (R Z5361 u90 90) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2427 u63 63),Z6800,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3568,(R Z7449 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R Z4913 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R Z5528 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2719,Z6900,Z2719,Z2719⟩,⟨Z3757,Z7636,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4130 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z964 u84 84),(R Z5088 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z5809 u107 107),Z1893,Z1893⟩,⟨Z3071,Z7075,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4308 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,Z5243,Z1128,Z1128⟩,⟨Z2194,Z6724,Z2194,Z2194⟩,⟨Z3428,Z7300,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z595 76),(R Z4500 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1368,(R (R Z5399 u48 48) u90 90),Z1368,Z1368⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6827 u52 52),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3613,(R Z7499 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4945 u48 48) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1586 127),Z5579,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2766 u125 125),Z6937,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3823,Z7723,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4164 u48 48) u84 84),Z268,Z268⟩,⟨Z1044,(R (R Z5120 u48 48) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6009,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),Z7155,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4354,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5288,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),Z6748,(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩,⟨⟨Z644,(R (R Z4595 u48 48) u107 107),Z644,Z644⟩,⟨Z1392,(R Z5446 u100 100),Z1392,Z1392⟩,⟨(R u114 (R u98 Z2602 98) 114),Z6849,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3661,(R (R Z7529 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z790 76),(R Z4980 u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5621 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2864,Z6973,Z2864,Z2864⟩,⟨Z3859,(R (R Z7768 u28 28) u52 52),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4052 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5024 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,(R Z5682 u100 100),Z1767,Z1767⟩,⟨(R u57 Z2943 57),Z7016,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4224,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5170 u84 84),Z1079,Z1079⟩,⟨Z2024,Z6405,Z2024,Z2024⟩,⟨Z3339,Z7201,Z3339,Z3339⟩⟩,⟨⟨(R Z518 u12 12),Z4416,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5343 u90 90) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6777 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3528,Z7406,Z3528,Z3528⟩⟩,⟨⟨Z679,Z4695,Z679,Z679⟩,⟨Z1485,(R Z5492 u48 48),Z1485,Z1485⟩,⟨Z2649,Z6887,Z2649,Z2649⟩,⟨Z3733,(R Z7594 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4095 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R Z5066 u48 48) u84 84),Z917,Z917⟩,⟨Z1836,(R (R Z5734 u48 48) u102 102),Z1836,Z1836⟩,⟨(R u57 Z3020 57),Z7054,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4279 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1112,(R Z5215 u48 48),Z1112,Z1112⟩,⟨(R u57 Z2097 57),(R (R Z6563 u28 28) u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3386,(R Z7252 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4478 u100 100) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5369 u90 90) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u127 Z2437 127),(R Z6804 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3575,Z7470,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),Z4923,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R Z5538 u102 102),Z1554,Z1554⟩,⟨(R Z2740 u54 54),Z6912,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3786,Z7673,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R (R Z5095 u48 48) u84 84),Z969,Z969⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5821 u48 48),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7097 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4322 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z5250 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z6729 u52 52),Z2204,Z2204⟩,⟨Z3445,Z7309,Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R Z4527 u48 48) u102 102),Z599,Z599⟩,⟨Z1374,(R Z5413 u90 90),Z1374,Z1374⟩,⟨(R Z2530 u50 50),Z6833,(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3617,Z7506,Z3617,Z3617⟩⟩,⟨⟨Z758,(R Z4955 u102 102),Z758,Z758⟩,⟨Z1591,(R Z5590 u100 100),Z1591,Z1591⟩,⟨(R Z2771 u125 125),Z6950,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3827,(R Z7734 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z287,(R Z4176 u84 84),Z287,Z287⟩,⟨Z1050,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z6039,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3257 127),(R Z7165 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5296 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2287 76),Z6753,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3495,Z7349,Z3495,Z3495⟩⟩,⟨⟨Z650,(R Z4621 u48 48),Z650,Z650⟩,⟨(R u76 Z1430 76),(R (R Z5455 u102 102) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2625,Z6864,Z2625,Z2625⟩,⟨Z3672,Z7557,Z3672,Z3672⟩⟩,⟨⟨(R u76 Z797 76),Z4989,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1637,Z5628,Z1637,Z1637⟩,⟨(R u127 Z2869 127),Z6978,(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z3863,Z7823,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4060 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z5031,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R (R Z5689 u48 48) u100 100),Z1773,Z1773⟩,⟨(R u57 Z2947 57),Z7022,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4245,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5188 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2043,(R Z6443 u52 52),Z2043,Z2043⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩,⟨⟨Z531,(R Z4434 u107 107),Z531,Z531⟩,⟨Z1235,(R Z5348 u90 90),Z1235,Z1235⟩,⟨(R u62 Z2356 62),Z6788,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3534,Z7418,Z3534,Z3534⟩⟩,⟨⟨Z686,Z4713,Z686,Z686⟩,⟨(R Z1496 u125 125),(R Z5509 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2657,(R Z6891 u28 28),Z2657,Z2657⟩,⟨Z3741,Z7613,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4107,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R (R Z5074 u84 84) u90 90),Z926,Z926⟩,⟨Z1871,(R (R Z5789 u48 48) u107 107),Z1871,Z1871⟩,⟨(R u57 Z3033 57),Z7061,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4286 u48 48) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,(R Z5228 u48 48),Z1118,Z1118⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6683 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3413,(R Z7276 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z587 76),(R Z4483 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1352,(R (R Z5385 u90 90) u107 107),Z1352,Z1352⟩,⟨Z2485,Z6811,Z2485,Z2485⟩,⟨Z3593,(R Z7484 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4930 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z5554 u107 107),Z1564,Z1564⟩,⟨Z2748,Z6921,Z2748,Z2748⟩,⟨Z3792,(R Z7692 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4148 u84 84) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,(R Z5102 u84 84),Z982,Z982⟩,⟨Z1926,(R Z5843 u48 48),Z1926,Z1926⟩,⟨(R (R Z3119 u122 122) u128 128),Z7124,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4336 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R Z5261 u48 48) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,Z6735,Z2209,Z2209⟩,⟨Z3451,Z7320,Z3451,Z3451⟩⟩,⟨⟨Z620,(R Z4540 u102 102),Z620,Z620⟩,⟨Z1379,Z5427,Z1379,Z1379⟩,⟨(R u121 Z2544 121),(R Z6837 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,Z7515,Z3642,Z3642⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4962,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u127 Z1597 127),(R Z5596 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2825,Z6959,Z2825,Z2825⟩,⟨Z3832,(R Z7750 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4196,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1056,(R (R Z5134 u84 84) u100 100),Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z6059,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7175,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4380 u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1187,(R (R Z5318 u90 90) u107 107),Z1187,Z1187⟩,⟨Z2304,Z6760,Z2304,Z2304⟩,⟨Z3503,(R Z7357 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z654,Z4635,Z654,Z654⟩,⟨Z1458,(R Z5462 u102 102),Z1458,Z1458⟩,⟨(R Z2634 u52 52),Z6868,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3679,(R Z7578 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4995 u48 48) u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1644,Z5645,Z1644,Z1644⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6985,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨Z3873,(R Z7830 u52 52),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35698 ok35698)
