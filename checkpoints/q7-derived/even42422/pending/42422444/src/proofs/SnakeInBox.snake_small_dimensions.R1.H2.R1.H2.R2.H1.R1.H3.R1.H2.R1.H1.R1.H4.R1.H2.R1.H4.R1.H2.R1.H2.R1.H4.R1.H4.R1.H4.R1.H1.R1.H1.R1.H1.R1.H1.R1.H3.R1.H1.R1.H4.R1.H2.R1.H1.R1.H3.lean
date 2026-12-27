import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870016523) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 704552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 16643981398) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 125351036780568) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 9150593986731289870426) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204243271870) (lf 972886382974910512) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 100066162565266) (lf 1144039658134208536) (lf 100066162565266) (lf 100066162565266)) (node (lf 104466222497946) (lf 119858981978166) (lf 104466222497946) (lf 104466222497946)) (node (lf 123709622460577) (lf 108864000188486) (lf 123709622460577) (lf 123709622460577)) (lf 3309873)) (node (node (lf 14966841503) (lf 126454307012636) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1035933474257289280) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609002) (lf 7305604288900155785236) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391845))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 123151745466408) (lf 15772000427) (lf 15772000427)) (node (lf 1513262256791076880) (lf 139653278580836) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023543) (lf 828759099465662500) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 1026920777309929496) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 8265096202707324796972) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066955) (lf 9150621011627589025888) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 999913478834339920) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 1116978477548240924) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 1026920777310191670) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772475619) (lf 6124985642184786214924) (lf 15772475619) (lf 15772475619)) (lf 3408193)) (node (node (lf 106113677893777) (lf 8412697168098940895260) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276495052932) (lf 13422477384) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 972874286467776532) (lf 7315693613) (lf 7315693613)) (lf 3260783))) (node (node (node (lf 188423) (lf 1026937269984591883) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 1053967664244621352) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 9150566961834990714964) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 972885282657959972) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 14227767320) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 8634058105779951190060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 1103472078591655956) (lf 53332690034775) (lf 53332690034775)) (lf 3162395)) (node (node (lf 10478164982626875817996) (lf 100066027552796) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200551833775) (lf 8486529194683838267446) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369543845) (lf 7231817308207136849932) (lf 15369543845) (lf 15369543845)) (lf 3244363)) (node (node (lf 12013838499) (lf 864785690750451752) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 1026930672914841672) (lf 119310502125765) (lf 119310502125765)) (node (lf 110621361574202983892762670) (lf 6125057705276382412822) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3506553))) (node (node (node (lf 1663115) (lf 864776894657298456) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 9150404810258172526636) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1035947767908483158) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 118759605190694) (lf 2007277) (lf 2007277))) (node (node (lf 5704491029) (lf 119852807929880) (lf 5704491029) (lf 5704491029)) (node (lf 12886417590) (lf 9372062976718496792620) (lf 12886417590) (lf 12886417590)) (node (lf 1144037465621479630) (lf 134704671260708) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3408169)) (node (node (lf 6375612447) (lf 8486367050803601473564) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305052832) (lf 116561118134336) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16711999717) (lf 8781388846397831544844) (lf 16711999717) (lf 16711999717)) (lf 3490135)) (node (node (lf 3020201989) (lf 1053942375476805672) (lf 3020201989) (lf 3020201989)) (node (lf 129207314768067) (lf 9150620998433449492552) (lf 129207314768067) (lf 129207314768067)) (node (lf 1958065) (lf 972885281718435862) (lf 1958065) (lf 1958065)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 139646432772107) (lf 1138821) (lf 1138821)) (node (lf 126456052433063) (lf 15435874344) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040730831) (lf 126458467762266) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 891813892027105312) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 900814488306286616) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 9371846803936382615596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354006204616) (lf 9150612001129799385178) (lf 136354006204616) (lf 136354006204616)) (node (lf 3187075) (lf 891817192172601406) (lf 3187075) (lf 3187075))) (node (node (lf 100066162565266) (lf 774704900767809564) (lf 100066162565266) (lf 100066162565266)) (node (lf 1548461) (lf 128655075131446) (lf 1548461) (lf 1548461)) (node (lf 123709555343520) (lf 122058139721822) (lf 123709555343520) (lf 123709555343520)) (lf 3473717)) (node (node (lf 35736342732825) (lf 954848888681562140) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042054213) (lf 9150566950839874437184) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962059) (lf 828750302298767380) (lf 131407411962059) (lf 131407411962059)) (lf 3539301))) (node (node (node (lf 4630683653) (lf 981894679258415176) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 139646433148968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206729) (lf 136355146301546) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 882806693040783396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319057) (lf 105558888153112) (lf 1319057) (lf 1319057)) (node (lf 1499315) (lf 9150539918246993887276) (lf 1499315) (lf 1499315)) (node (lf 122060489244874) (lf 9372063005305799114848) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162383) (lf 972886383914434622) (lf 3162383) (lf 3162383))) (node (node (lf 10671579283) (lf 7379472334386467536924) (lf 10671579283) (lf 10671579283)) (node (lf 12953575599) (lf 1144014369366655030) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 7010429357724455305228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522881)) (node (node (lf 864779649745649808) (lf 8412724189696705167388) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687899719) (lf 126457259802696) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941733) (lf 118759605043220) (lf 1941733) (lf 1941733)) (lf 3482023))) (node (node (node (lf 13422952580) (lf 1026940568519524363) (lf 13422952580) (lf 13422952580)) (node (lf 103915460059301) (lf 1117021358502264872) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 8191246171619522560036) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 15301640216) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8486511174787770613804) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690001999) (lf 118757188919316) (lf 53332690001999) (lf 53332690001999)) (lf 3326235)) (node (node (lf 88521223397517) (lf 8264961085922410414108) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 9371981917422762115126) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219142) (lf 828750301761896460) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3260753)) (node (node (lf 15235080355) (lf 981879282806915112) (lf 15235080355) (lf 15235080355)) (node (lf 1646791) (lf 1144024264971305032) (lf 1646791) (lf 1646791)) (node (lf 16040943791) (lf 7305649325995941199894) (lf 16040943791) (lf 16040943791)) (lf 3375485))) (node (node (node (lf 9887652990688889487364) (lf 85767678558232) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 864785692227010604) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 1026943867054456918) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089087) (lf 972886382303821862) (lf 2089087) (lf 2089087))) (node (node (lf 85771907383428) (lf 139646433148952) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 8265006136212335362102) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621381278) (lf 855775196920397862) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3195179)) (node (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 125357211287616) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 828759097855049740) (lf 2040037) (lf 2040037)) (lf 3473755)) (node (node (lf 125905692565637) (lf 954868679756480552) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173196812426) (lf 119860995244116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906513073) (lf 828750302701420570) (lf 15906513073) (lf 15906513073)) (lf 100059182202891)))) (node (node (node (node (lf 1204363) (lf 1026915279751708683) (lf 1204363) (lf 1204363)) (node (lf 162730472685604) (lf 116554004594728) (lf 162730472685604) (lf 162730472685604)) (node (lf 14966972615) (lf 125359358771296) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 972886381901168672) (lf 2023603) (lf 2023603))) (node (node (lf 927837191354318986) (lf 1008900880973791256) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11215908654132681310224) (lf 123156845821996) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398278219) (lf 9150639022727563657306) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 118760410644548) (lf 3293443) (lf 3293443))) (node (node (lf 153933775577110) (lf 10469310492) (lf 153933775577110) (lf 153933775577110)) (node (lf 12684992669) (lf 8265096208204882935862) (lf 12684992669) (lf 12684992669)) (node (lf 6778806339) (lf 118760544362566) (lf 6778806339) (lf 6778806339)) (lf 3408183)) (node (node (lf 53330676293657) (lf 8634031075386093895708) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853827) (lf 8634103152771341254720) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071986469458690250) (lf 972865490374623252) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457383))) (node (node (node (lf 1351813) (lf 15301959780) (lf 1351813) (lf 1351813)) (node (lf 24741897609229) (lf 1053962166686400552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1008922871206690900) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 118759605174308) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 1116998268757737496) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 1026915279752052780) (lf 1466515) (lf 1466515)) (node (lf 999919527894007962) (lf 9371999957110039068772) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 8781650087062056714310) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 140200686117047) (lf 8634058111277509328950) (lf 140200686117047) (lf 140200686117047)) (node (lf 59930162274341) (lf 7674512144379207122956) (lf 59930162274341) (lf 59930162274341)) (lf 3342661)) (node (node (lf 1008911880453062800) (lf 9371954881531346681884) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 113263121064130) (lf 8043735289215570313288) (lf 113263121064130) (lf 113263121064130)) (node (lf 69826438324327) (lf 972886381095862292) (lf 69826438324327) (lf 69826438324327)) (lf 3506547))) (node (node (node (lf 13422952580) (lf 1053967664244621323) (lf 13422952580) (lf 13422952580)) (node (lf 8707709976289488486564) (lf 7379517379178834346028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531274456545771588) (lf 9371972926716181774420) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1121531563521802424) (lf 8781650068370359042084) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7748434236364146507923) (lf 17046683672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 8486529189186280128556) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 118757591572506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522845)) (node (node (lf 720662262378037388) (lf 9150404801462079504412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926222913568) (lf 109964048269376) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007335) (lf 972865489837752332) (lf 15504007335) (lf 15504007335)) (lf 3391829)) (node (node (lf 1351717) (lf 1144008871808172072) (lf 1351717) (lf 1351717)) (node (lf 1646789) (lf 8634058121173113978952) (lf 1646789) (lf 1646789)) (node (lf 140203773485287) (lf 972868789043773462) (lf 140203773485287) (lf 140203773485287)) (lf 3473789))) (node (node (node (lf 95118293049477) (lf 1053928081825431576) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 8486367059599694495788) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672326) (lf 1053967664244621398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902529086) (lf 118759605223466) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 954848892909928580) (lf 1117012562409111576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685041819) (lf 8043681236124437119030) (lf 12685041819) (lf 12685041819)) (node (lf 53332689952801) (lf 118758396878886) (lf 53332689952801) (lf 53332689952801)) (lf 3391789)) (node (node (lf 10805829783) (lf 8265042150715703230492) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 139650862661696) (lf 13356277955) (lf 13356277955)) (node (lf 136354878750920) (lf 118759604977676) (lf 136354878750920) (lf 136354878750920)) (lf 3318163)) (node (node (lf 125355399856260) (lf 1144019866924613672) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 128657088397396) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 972865490777276442) (lf 974947) (lf 974947)) (lf 774704900767711239)))) (node (node (node (node (lf 1597587) (lf 1026920777309929483) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1053958868151468072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 139653010145376) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 8191102056431446442020) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957261) (lf 1144008871808172056) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 136350985551916) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961290) (lf 8634103170363527299168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 999907981276201030) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 1008892084880736284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 9150539923744552026166) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181459491) (lf 5534689831825006821388) (lf 7181459491) (lf 7181459491)) (lf 3309887)) (node (node (lf 87046201075363972919820304) (lf 1026906483659030556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276696404162) (lf 9150639008433912496192) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1071985919098699946) (lf 972867689397911572) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457387))) (node (node (node (lf 13221601413) (lf 16643981319) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 1035951066443415592) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151171) (lf 8265123246295321624660) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 7674701308757696561188) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 1026930672914726936) (lf 1812111379) (lf 1812111379)) (node (lf 20669825044) (lf 1144008871808516140) (lf 20669825044) (lf 20669825044)) (node (lf 6510321749) (lf 1103463281961631756) (lf 6510321749) (lf 6510321749)) (lf 3408153)) (node (node (lf 18143888187405) (lf 8633850931400998748188) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292319) (lf 8486511180285328752694) (lf 12819292319) (lf 12819292319)) (node (lf 13134568224772871192612) (lf 828744804203675660) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3293511)) (node (node (lf 2886000675) (lf 9371972895929856196636) (lf 2886000675) (lf 2886000675)) (node (lf 126457663250626) (lf 8634031099575349706824) (lf 126457663250626) (lf 126457663250626)) (node (lf 69826438324271) (lf 828747003898052630) (lf 69826438324271) (lf 69826438324271)) (lf 3408249))) (node (node (node (lf 614411) (lf 1144042956669141003) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 8043600165833586163756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531274456545656852) (lf 9371999948313946046548) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1007725) (lf 882806693175001126) (lf 1007725) (lf 1007725))) (node (node (lf 1946361877) (lf 1035944469373550616) (lf 1946361877) (lf 1946361877)) (node (lf 9076626847213796245654) (lf 9150620983040286703660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862863) (lf 118757994225696) (lf 140202833862863) (lf 140202833862863)) (lf 3326241)) (node (node (lf 846764701413179532) (lf 864776896133988380) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557105825) (lf 8265042170506912530496) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577781959) (lf 7231862344203410636812) (lf 16577781959) (lf 16577781959)) (lf 3539285)) (node (node (lf 3020234789) (lf 981884780365135912) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 9150593976835685220424) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 936849887629803542) (lf 1958125) (lf 1958125)) (lf 3383707))) (node (node (node (lf 774704907278172292) (lf 105557411561496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452267) (lf 109962706092076) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038389123694614) (lf 1144042956669141078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310388927) (lf 936849889374634032) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47830836387863) (lf 1117015860944044056) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819194011) (lf 8633977046484216512566) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457250336) (lf 134704671359024) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178801)) (node (node (lf 12819095707) (lf 10469687324) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8634031095177303195712) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801067) (lf 828744804740546580) (lf 61030076801067) (lf 61030076801067)) (lf 3490145)) (node (node (lf 30239321546787) (lf 981894675969933352) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989323) (lf 15033172054) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 828752502127362080) (lf 1007699) (lf 1007699)) (lf 94560953106443))))) (node (node (node (node (node (lf 155653) (lf 119852807553035) (lf 155653) (lf 155653)) (node (lf 100067236438178) (lf 14630469672) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027448523) (lf 17046683734) (lf 14027448523) (lf 14027448523)) (node (lf 13651140118577370775602) (lf 828759099197227040) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695889) (lf 139646432772120) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 8412616112101741101100) (lf 35737416622125) (lf 35737416622125)) (node (lf 1117015867454554312) (lf 9371954915616207143002) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204243140798) (lf 972891880533131312) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10604437650) (lf 1117021358502264856) (lf 10604437650) (lf 10604437650)) (node (lf 103366039781530) (lf 123157516910646) (lf 103366039781530) (lf 103366039781530)) (node (lf 123709958062288) (lf 134704134553680) (lf 123709958062288) (lf 123709958062288)) (lf 3375413)) (node (node (lf 1318945) (lf 128653330300956) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 8265123235300205346880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261412394) (lf 7674539170375017906196) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 12886040640) (lf 2483134469) (lf 2483134469)) (node (lf 11745452195) (lf 125351037157416) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632502259728) (lf 128658296356966) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 7231916400593078714404) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 900825483422728216) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 9371981940512506298464) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 122060287705182) (lf 3260685) (lf 3260685))) (node (node (lf 10537361555) (lf 1144000075715117084) (lf 10537361555) (lf 10537361555)) (node (lf 96114251527134608588390430) (lf 1035927976699150390) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 123705863938193) (lf 8486484144393913319452) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276696404100) (lf 119860189937736) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941739) (lf 882806691967041556) (lf 1941739) (lf 1941739)) (lf 3285391))) (node (node (node (lf 319495) (lf 1053958868151468043) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 1117018059967332392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 9371927890719907987540) (lf 14698569923) (lf 14698569923)) (node (lf 1144050661371723958) (lf 8191237164420267802660) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10403094675) (lf 704536) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 9150566939844758159404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034767) (lf 738671711003901972) (lf 53332690034767) (lf 53332690034767)) (lf 3195163)) (node (node (lf 10478164980977407000588) (lf 7822239228152575868956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833759) (lf 8634103147273783115830) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074083391570215076) (lf 7305604284502109274124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293515)) (node (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1035937872303800392) (lf 13490512069) (lf 13490512069)) (node (lf 16040943847) (lf 828752501456273430) (lf 16040943847) (lf 16040943847)) (lf 3539321))) (node (node (node (lf 1155085) (lf 900805692213133336) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 9371765739143089799212) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070630109380) (lf 1053962166686400598) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007229) (lf 999900283486847014) (lf 2007229) (lf 2007229))) (node (node (lf 5704425477) (lf 123151745466392) (lf 5704425477) (lf 5704425477)) (node (lf 136352328261814) (lf 7379562420672666271798) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 118758262661156) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457321)) (node (node (lf 2080595991) (lf 8633941003393546321948) (lf 2080595991) (lf 2080595991)) (node (lf 869299194036617376) (lf 12885606464) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504023753) (lf 828753600296828940) (lf 15504023753) (lf 15504023753)) (lf 3359067)) (node (node (lf 6778363941) (lf 1116992771199516712) (lf 6778363941) (lf 6778363941)) (node (lf 981897982089117834) (lf 9371981927318366765128) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040730801) (lf 972886381230080022) (lf 16040730801) (lf 16040730801)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 11543085067) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 15704342568) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893198023) (lf 128657491050586) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 909828290536620064) (lf 2007219) (lf 2007219))) (node (node (lf 1433759) (lf 11543085080) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681343016) (lf 116559775957036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136354476007624) (lf 9371972930014716657754) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 909831590682116158) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 819740897712603164) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548445) (lf 136351656640566) (lf 1548445) (lf 1548445)) (node (lf 1859683) (lf 118760007491646) (lf 1859683) (lf 1859683)) (lf 3506485)) (node (node (lf 53328528777241) (lf 8043735265026314502172) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021381) (lf 8412724209487914467392) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407411962027) (lf 7231844334202947633172) (lf 131407411962027) (lf 131407411962027)) (lf 3359079))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1008926169741606952) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 139653681234026) (lf 14027399313) (lf 14027399313)) (node (lf 8523800679) (lf 891813892295540772) (lf 8523800679) (lf 8523800679))) (node (node (lf 1450129) (lf 981890277923356696) (lf 1450129) (lf 1450129)) (node (lf 12282388643) (lf 9371900847131911159852) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 9150621013826612281444) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211535) (lf 8781541996272953114686) (lf 3211535) (lf 3211535))) (node (node (lf 14698143899) (lf 94568469331996) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 8265123229802647207990) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 1008894837821505680) (lf 8486511165991677591580) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687948871) (lf 128656283091016) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941677) (lf 972881983049285652) (lf 1941677) (lf 1941677)) (lf 3359091))) (node (node (node (lf 13422952580) (lf 1026940571136852058) (lf 13422952580) (lf 13422952580)) (node (lf 95119232770189) (lf 1144042956669141032) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995625029) (lf 8486529211176512684116) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924214) (lf 972891879727824932) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 15435874328) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 8634085127377715462188) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701911) (lf 134702523662358) (lf 69825498701911) (lf 69825498701911)) (lf 3391773)) (node (node (lf 86322065875085) (lf 8412535038512355262492) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 9150639002936354357302) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 7231844329804901122060) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673)) (node (node (lf 12013887651) (lf 1008900880973791272) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 8265123239698251857992) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 972867689532129302) (lf 17114718439) (lf 17114718439)) (lf 3391869))) (node (node (node (lf 9887652997286160605194) (lf 981870486713761816) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070629994644) (lf 1053965465221333078) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69826975227999) (lf 972891879862042662) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 954848892909928580) (lf 1008926169741606936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 8412580088802280210486) (lf 16644571321) (lf 16644571321)) (node (lf 1144036915530023070) (lf 882796794684669990) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244331)) (node (node (lf 6375596055) (lf 7822320292945868685340) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 126456722931776) (lf 5570601027) (lf 5570601027)) (node (lf 1876169) (lf 972874285930905612) (lf 1876169) (lf 1876169)) (lf 3490139)) (node (node (lf 94569074278532) (lf 981890277923356712) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634058124478159274122) (lf 123159530176596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1712305) (lf 7231844337501482516506) (lf 1712305) (lf 1712305)) (lf 1138712)))) (node (node (node (node (lf 1335435) (lf 1053936877918584839) (lf 1335435) (lf 1335435)) (node (lf 162730942472228) (lf 981901273039798312) (lf 162730942472228) (lf 162730942472228)) (node (lf 16040714439) (lf 126458870415456) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 972891879459389472) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 1026915279751708696) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 125355869110316) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398212635) (lf 9371999951612480929882) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 909835988728627270) (lf 3318163) (lf 3318163))) (node (node (lf 153933775577108) (lf 954848888546983964) (lf 153933775577108) (lf 153933775577108)) (node (lf 1564735) (lf 8412670160794827784246) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 134704671621200) (lf 6778806307) (lf 6778806307)) (lf 3424567)) (node (node (lf 53330676293649) (lf 9150539909450900865052) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182403) (lf 9150611986836148224064) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071986469458690218) (lf 6493992585651732906004) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359083))) (node (node (node (lf 1613957) (lf 15435874315) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 1117012562409111592) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1026937269984608340) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 999900283352629284) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 13422362648) (lf 14027202705) (lf 14027202705)) (node (lf 20669939748) (lf 1035922479141011500) (lf 20669939748) (lf 20669939748)) (node (lf 6510321755) (lf 9372063007504822370404) (lf 6510321755) (lf 6510321755)) (lf 3162391)) (node (node (lf 18143888236565) (lf 8264916049926136627228) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 9150566945342316298294) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603340847750594628) (lf 972858892767887372) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3162439)) (node (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278210) (lf 8265096218100487585864) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61030076833871) (lf 972891878654083092) (lf 61030076833871) (lf 61030076833871)) (lf 3539315))) (node (node (node (lf 106507) (lf 1117018059967332359) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531274456545771540) (lf 8634112170965712289876) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1040507) (lf 828755801064947750) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 116554004594712) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8634103141776224976940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 747685507328426016) (lf 123710025195727) (lf 123710025195727)) (lf 3178785)) (node (node (lf 846764701413228692) (lf 7379562406379015110684) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691389089) (lf 7822320312737077985344) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577847527) (lf 6125057699778824273932) (lf 16577847527) (lf 16577847527)) (lf 3424597)) (node (node (lf 2751766563) (lf 864791188308672552) (lf 2751766563) (lf 2751766563)) (node (lf 14564335817) (lf 9150566955237920948296) (lf 14564335817) (lf 14564335817)) (node (lf 140203773485263) (lf 972874286601994262) (lf 140203773485263) (lf 140203773485263)) (lf 3506557))) (node (node (node (lf 6346382602072256233604) (lf 1116978477548142616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 8633941012189639344172) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 1117018059967332438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902398014) (lf 999900283755282474) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 116558702747780) (lf 1144034160575987736) (lf 116558702747780) (lf 116558702747780)) (node (lf 12684976283) (lf 8265042165009354391606) (lf 12684976283) (lf 12684976283)) (node (lf 1585320401457348688) (lf 1071947979034574886) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440941)) (node (node (lf 12819112095) (lf 8412616103305648078876) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 8043735284817523802176) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 1071957875780075532) (lf 1925227) (lf 1925227)) (lf 3375457)) (node (node (lf 1026915284114751620) (lf 13422362664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 136353669906516) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 828753601236353050) (lf 974931) (lf 974931)) (lf 10469212171)))) (node (node (node (node (lf 1597603) (lf 1144014369366392843) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 1117009263874179112) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412361) (lf 126459138850916) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 828755800930730020) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 12214255640) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 139649520484396) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961242) (lf 9150612004428334268512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567))) (node (node (lf 10404368998033136959498) (lf 1026906483658653724) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956079) (lf 9371900852629469298742) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779)) (lf 3326271)) (node (node (lf 106113677910173) (lf 1035913683047989276) (lf 106113677910173) (lf 106113677910173)) (node (lf 954873085387358340) (lf 9371999937318829768768) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 8781388850795878055956) (lf 1941613) (lf 1941613)) (lf 3506539))) (node (node (node (lf 11074183301) (lf 16643981323) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 1117015860944044072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102157552558725185994768402) (lf 8412697198885266473044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 8191210142822503530532) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 1053952271081603096) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 8265123224305089069100) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 134702523580428) (lf 6510321693) (lf 6510321693)) (lf 3424537)) (node (node (lf 51129505521677) (lf 9150359765465805717532) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325175) (lf 8634085132875273601078) (lf 17114325175) (lf 17114325175)) (node (lf 1603340847750348836) (lf 972859992279531532) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3490121)) (node (node (lf 3422871587) (lf 9150638988642703196188) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 13503516619794991923246) (lf 6125039690877872898070) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3424633))) (node (node (node (lf 1155211) (lf 85764591550488) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 8264961094718503436332) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 9372062998708729348180) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007709) (lf 891813892429758502) (lf 1007709) (lf 1007709))) (node (node (lf 46731190542357) (lf 1053958868151468056) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 9371981911925203976236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862815) (lf 134702523777060) (lf 140202833862815) (lf 140202833862815)) (lf 3211559)) (node (node (lf 2214846491) (lf 8043645193033766928412) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 8412616123096857378880) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 7305649320498383061004) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 55528357437477) (lf 1008906378532012072) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 8634103157169387765832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960209) (lf 118759605059606) (lf 16040960209) (lf 16040960209)) (lf 3408255))) (node (node (node (lf 81605370723245044590002182) (lf 327704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 7822320301741961707564) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493385) (lf 1144050653250650198) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310257855) (lf 118759605272624) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447000599) (lf 1144037459110920216) (lf 47832447000599) (lf 47832447000599)) (node (lf 12013887643) (lf 9150485880549023481910) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401323032608) (lf 104465953677374) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3211569)) (node (node (lf 14966579355) (lf 119857237147676) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 981890277923536960) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 972859992816402452) (lf 61030076604459) (lf 61030076604459)) (lf 3514795)) (node (node (lf 30239724216359) (lf 1008916274136809512) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 15301640278) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 7010501426313609642016) (lf 1007667) (lf 1007667)) (lf 100059182333963))))) (node (node (node (node (node (lf 548871) (lf 123151745089547) (lf 548871) (lf 548871)) (node (lf 126455515504802) (lf 15033172008) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448519) (lf 123159932829786) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 972874287273082912) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 819749693805658136) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 8486403088396713525292) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159866671304) (lf 8486529214475047567450) (lf 123159866671304) (lf 123159866671304)) (node (lf 140203706269886) (lf 1071975470382039088) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12215050386) (lf 1144042956669141016) (lf 12215050386) (lf 12215050386)) (node (lf 104465551409306) (lf 125356540198966) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709958062240) (lf 16443441336) (lf 123709958062240) (lf 123709958062240)) (lf 3391797)) (node (node (lf 35736342749213) (lf 136349911810076) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 8412697187890150195264) (lf 1613893) (lf 1613893)) (node (lf 109412288167125515646877738) (lf 972862191839690772) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 981894675969933319) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 126450683002920) (lf 15772016811) (lf 15772016811)) (node (lf 14027448521) (lf 136354877866086) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 972874287541518372) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 12885426200) (lf 11879456909) (lf 11879456909)) (node (lf 450611) (lf 8486457131592242069548) (lf 450611) (lf 450611)) (node (lf 122610245001371) (lf 9150639026026098540640) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 130856380727406) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 6715389547731715719196) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719070564040734) (lf 1053942375477067830) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442819) (lf 6493920523659648335884) (lf 15772442819) (lf 15772442819)) (lf 3473729)) (node (node (lf 123708011454621) (lf 8634058096983858167836) (lf 123708011454621) (lf 123708011454621)) (node (lf 47833655337027) (lf 123158724870216) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906726117) (lf 891813891221798932) (lf 15906726117) (lf 15906726117)) (lf 3309935))) (node (node (node (lf 581639) (lf 125351037157387) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1144039658134208552) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 8412724220483030745172) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8781532974780047196196) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 14630469656) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 9371927868729675431980) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 134702523645972) (lf 69825498701915) (lf 69825498701915)) (lf 3244315)) (node (node (lf 10478164982626875768844) (lf 819740899860201500) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9371810785588483047582) (lf 9150611981338590085174) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1053952271081717832) (lf 14564270279) (lf 14564270279)) (node (lf 17114718443) (lf 7010501420816051503126) (lf 17114718443) (lf 17114718443)) (lf 3187075))) (node (node (node (lf 80999653353768227677749252) (lf 10469212184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 7379562415175108132908) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070630109332) (lf 1117012562409111638) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1941693) (lf 1071957877524906022) (lf 1941693) (lf 1941693))) (node (node (lf 117108525670547) (lf 125351037157400) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 105565330604086) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621479582) (lf 1103503965503078436) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3522857)) (node (node (lf 4228112411) (lf 9150449837458353291292) (lf 4228112411) (lf 4228112411)) (node (lf 869298094524989600) (lf 119859653066816) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2040039) (lf 828755799320117260) (lf 2040039) (lf 2040039)) (lf 3391835)) (node (node (lf 6778298373) (lf 900825483422728232) (lf 6778298373) (lf 6778298373)) (node (lf 1053955576127045770) (lf 9150639012831959007304) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941713) (lf 999917874599149590) (lf 1941713) (lf 1941713)) (lf 2684551179)))) (node (node (node (node (lf 1335429) (lf 94563771711499) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 16643981352) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 136354072559706) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 936849888300892192) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 954857684640038936) (lf 1695903) (lf 1695903)) (node (lf 11215841098488869093392) (lf 11543429164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 8634112174264247173210) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 118760007991358) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527685140) (lf 864776894657396764) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953559213) (lf 139650191573046) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 134704671522884) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 53330676293661) (lf 8412670146501176623132) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953868501719538221060) (lf 9150593972437638709312) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407411765419) (lf 7305631310497920057364) (lf 131407411765419) (lf 131407411765419)) (lf 3408231))) (node (node (node (lf 1155205) (lf 14630469643) (lf 1155205) (lf 1155205)) (node (lf 26941055131685) (lf 1026940568519524392) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 139654620758136) (lf 15101206673) (lf 15101206673)) (node (lf 8523800663) (lf 909828290805055524) (lf 8523800663) (lf 8523800663))) (node (node (lf 1712273) (lf 1026926274868150296) (lf 1712273) (lf 1712273)) (node (lf 12282388627) (lf 981879282807259180) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 9371981942711529554020) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244303) (lf 972891881472655422) (lf 3244303) (lf 3244303))) (node (node (lf 14698111123) (lf 7822194192156302082076) (lf 14698111123) (lf 14698111123)) (node (lf 17114341567) (lf 8412697182392592056374) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520101) (lf 7305577262904345001996) (lf 59930162520101) (lf 59930162520101)) (lf 3178821)) (node (node (lf 1008911880453079196) (lf 8634085118581622439964) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98530627489893313900199942) (lf 136352864600136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 972885281584218132) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 1638532) (lf 1026943867054456843) (lf 1638532) (lf 1638532)) (node (lf 103915728511141) (lf 1144050653250650152) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132995624981) (lf 8634103163766457532500) (lf 51132995624981) (lf 51132995624981)) (node (lf 3080313) (lf 8781587017975575740452) (lf 3080313) (lf 3080313))) (node (node (lf 12013756563) (lf 15704342552) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 9150593961442522431532) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701855) (lf 101165137092630) (lf 69825498701855) (lf 69825498701855)) (lf 3440925)) (node (node (lf 88521223348365) (lf 8486322014807327686684) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 9371999931821271629878) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 7305631306099873546252) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277139)) (node (node (lf 15235113123) (lf 1053936877918584872) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 8412697192288196706376) (lf 14564270277) (lf 14564270277)) (node (lf 17114718415) (lf 8191093041535610290198) (lf 17114718415) (lf 17114718415)) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 1026906483658555416) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449600047) (lf 8265006130714777223212) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1117015860944044118) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438225983) (lf 828759099868315690) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558702747794) (lf 1026940568519524376) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819341483) (lf 9371810780636921724982) (lf 12819341483) (lf 12819341483)) (node (lf 1843297) (lf 891803993939427366) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 6375858207) (lf 900805693153017884) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 128655746220096) (lf 5033746499) (lf 5033746499)) (node (lf 16711983305) (lf 909828289194442764) (lf 16711983305) (lf 16711983305)) (lf 3244383)) (node (node (lf 125355869642914) (lf 1008911876090232872) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 125358553464916) (lf 1695823) (lf 1695823)) (node (lf 130857723101360) (lf 7305631313796454940698) (lf 130857723101360) (lf 130857723101360)) (lf 5771558923)))) (node (node (node (node (lf 1597579) (lf 1053936877918584843) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1008922871206674472) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 128657893703776) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 999917875270238240) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 1035922479140667416) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 126455380754476) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 9372063002007264231514) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 936857586492899398) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 85767678656540) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 8486457137089800208438) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 134705074339934) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 87045020344130017658339344) (lf 9371900838335818137628) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377215173) (lf 9371972915721065496640) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071986469458493610) (lf 828752501322055700) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 15704342535) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 1144034160575987752) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107603027) (lf 1053958868151484500) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 1071957877390688292) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 109956934729752) (lf 1204243) (lf 1204243)) (node (lf 20669939732) (lf 1053936877918928940) (lf 20669939732) (lf 20669939732)) (node (lf 6241869909) (lf 9372063010803357253738) (lf 6241869909) (lf 6241869909)) (lf 3227927)) (node (node (lf 18143888236557) (lf 8412490002516081475612) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117023) (lf 9371927874227233570870) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603340847750594596) (lf 8191020978444014092300) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3211591)) (node (node (lf 2617548835) (lf 8634103132980131954716) (lf 2617548835) (lf 2617548835)) (node (lf 126457260597442) (lf 8412670170690432434248) (lf 126457260597442) (lf 126457260597442)) (node (lf 61030076833839) (lf 999917874464931860) (lf 61030076833839) (lf 61030076833839)) (lf 3252619))) (node (node (node (lf 221195) (lf 1117018059967332363) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 7822239236948668891180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531270608053633044) (lf 9150621005030519259220) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1007723) (lf 828759099599880230) (lf 1007723) (lf 1007723))) (node (node (lf 1677893651) (lf 981901273039798296) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925158) (lf 9150611975841031946284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 134702523744288) (lf 140202833862875) (lf 140202833862875)) (lf 3211553)) (node (node (lf 846764701413228684) (lf 105563585773596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557171377) (lf 900825484362317888) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 6272631652368769122316) (lf 16040911047) (lf 16040911047)) (lf 3473749)) (node (node (lf 3020202019) (lf 12214255656) (lf 3020202019) (lf 3020202019)) (node (lf 1712329) (lf 8412724213885960978504) (lf 1712329) (lf 1712329)) (node (lf 140203773485231) (lf 882806692101259286) (lf 140203773485231) (lf 140203773485231)) (lf 3539325))) (node (node (node (lf 702640716170477700) (lf 1144000075715018776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 9150449846254446313516) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419007622332438) (lf 1144039658134208598) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544365527102) (lf 1071957877793341482) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1237015) (lf 1026943867054456856) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 8412616117599299239990) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457348640) (lf 101166479269930) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457325)) (node (node (lf 14966595743) (lf 8633977032190565351452) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8265096213702441074752) (lf 14161584323) (lf 14161584323)) (node (lf 61030211084363) (lf 972886380558991372) (lf 61030211084363) (lf 61030211084363)) (lf 3408225)) (node (node (lf 125355869642884) (lf 954873077803057192) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 139652204838996) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 118759605092378) (lf 974899) (lf 974899)) (lf 1008892084880637959)))) (node (node (node (node (lf 873787397950750852) (lf 900825483422728203) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 129204361732267) (lf 1144030862041055272) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632502259728) (lf 128658162139236) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007269) (lf 7231889378995314442276) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 100061329932312) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 954857684774584364) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357895706) (lf 9371972933313251541088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 118760813297738) (lf 3383707) (lf 3383707))) (node (node (lf 87421711769747) (lf 1035913683047612444) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216672815) (lf 981884780365398070) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772459235) (lf 5903624713299868942348) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 123705863954589) (lf 1053928081825906716) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026930679425286276) (lf 9372062987713613070400) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742821) (lf 828753600833699860) (lf 7315742821) (lf 7315742821)) (lf 3211631))) (node (node (node (lf 13221666949) (lf 16644137080) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 1144037459110920232) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 8486484175180238897236) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 7305793448880598712356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 1117002666804314136) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8412697176895033917484) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 1103492968776024076) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 10477894764999764770828) (lf 9371720694350722990108) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325167) (lf 9150593966940080570422) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 6051225687487578062860) (lf 15369789637) (lf 15369789637)) (lf 3162443)) (node (node (lf 11208532131) (lf 9371999917527620468764) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 9371900862525073948744) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538449985582) (lf 828750302432985110) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3449251))) (node (node (node (lf 1269899) (lf 774704900767711256) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 8412535047308448284716) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 1008926169741606998) (lf 119311307530389) (lf 119311307530389)) (node (lf 893021) (lf 909828290939273254) (lf 893021) (lf 893021))) (node (node (lf 5704458261) (lf 1117009263874179096) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 9150638997438796218412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612367) (lf 101166076616740) (lf 140202699612367) (lf 140202699612367)) (lf 3227943)) (node (node (lf 2214846487) (lf 8265006121918684200988) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118384) (lf 8633977051981774651456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 7453223273088327909388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 2751766533) (lf 1026920777309929512) (lf 2751766533) (lf 2751766533)) (node (lf 12175328513094792527882) (lf 9150611991234194735176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960177) (lf 999900282413105174) (lf 16040960177) (lf 16040960177)) (lf 3441023))) (node (node (node (lf 1187979) (lf 116553870016536) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 900814489246040108) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 8412724223781565628506) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203773386943) (lf 999900284157935664) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84022336846697872777953286) (lf 1035953265466703896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466222563498) (lf 116560447045686) (lf 104466222563498) (lf 104466222563498)) (node (lf 123710025179345) (lf 134703329247300) (lf 123710025179345) (lf 123710025179345)) (lf 3244337)) (node (node (lf 12819095703) (lf 123155772080156) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1008911876090413120) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 828747003763834900) (lf 58830516477995) (lf 58830516477995)) (lf 3539297)) (node (node (lf 56628540153895) (lf 1117002666804314152) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 15435874390) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 8191093047033168429088) (lf 811091) (lf 811091)) (lf 109955994943499))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 125351036780555) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375714) (lf 15301640232) (lf 126456052375714) (lf 126456052375714)) (node (lf 14966989007) (lf 125358956118106) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 882806692772347936) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 864785690750451736) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 8633977040986658373676) (lf 35737416605713) (lf 35737416605713)) (node (lf 136354476007636) (lf 8634103167064992415834) (lf 136354476007636) (lf 136354476007636)) (node (lf 1148553160883421374) (lf 882809992917844030) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12215107735) (lf 1144050653250650136) (lf 12215107735) (lf 12215107735)) (node (lf 1581245) (lf 126456051843126) (lf 1581245) (lf 1581245)) (node (lf 123709957996704) (lf 134705074077790) (lf 123709957996704) (lf 123709957996704)) (lf 3424565)) (node (node (lf 53330676293663) (lf 139648446742556) (lf 53330676293663) (lf 53330676293663)) (node (lf 55530236715075) (lf 8486484164185122619456) (lf 55530236715075) (lf 55530236715075)) (node (lf 109412288176132714901618730) (lf 6051252713483388846100) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506533))) (node (node (node (lf 2483200005) (lf 981894675969933323) (lf 2483200005) (lf 2483200005)) (node (lf 15771984035) (lf 136347495612456) (lf 15771984035) (lf 15771984035)) (node (lf 15101206735) (lf 139653412798566) (lf 15101206735) (lf 15101206735)) (node (lf 8121147479) (lf 855785095276511268) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 954868679756480536) (lf 14026940557) (lf 14026940557)) (node (lf 417811) (lf 8634031084182186917932) (lf 417811) (lf 417811)) (node (lf 120410684874907) (lf 9371999954911015813216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 972885284402790462) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 7084324429206577840156) (lf 14698127515) (lf 14698127515)) (node (lf 12953575607) (lf 1116992771199778870) (lf 12953575607) (lf 12953575607)) (node (lf 15772442787) (lf 828743704692031500) (lf 15772442787) (lf 15772442787)) (lf 3506497)) (node (node (lf 123708011454609) (lf 9150566931048665137180) (lf 123708011454609) (lf 123708011454609)) (node (lf 56629748359235) (lf 125357748158536) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726061) (lf 936849887495585812) (lf 15906726061) (lf 15906726061)) (lf 3342703))) (node (node (node (lf 1179780) (lf 139646433148939) (lf 1179780) (lf 1179780)) (node (lf 97318390292621) (lf 1144040757645852712) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 8634085149367948017748) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 25233924214) (lf 972886382169604132) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 15033171992) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 8412724198492798189612) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034719) (lf 134704671129620) (lf 53332690034719) (lf 53332690034719)) (lf 3277083)) (node (node (lf 88521223397525) (lf 8043600157037493141532) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 9371972910223507357750) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 972862191302819852) (lf 61029808136231) (lf 61029808136231)) (lf 3211601)) (node (node (lf 12013854883) (lf 94563771711528) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1117002666804428872) (lf 14564270279) (lf 14564270279)) (node (lf 16040943823) (lf 7231862349700968775702) (lf 16040943823) (lf 16040943823)) (lf 3219847))) (node (node (node (lf 9887580933094851559428) (lf 954848888546885656) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 105564659515436) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 1144034160575987798) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16376496316) (lf 972885282792177702) (lf 16376496316) (lf 16376496316))) (node (node (lf 117108525670533) (lf 128649974693912) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 864791189785149494) (lf 16644513974) (lf 16644513974)) (node (lf 9371954918371161129118) (lf 134702523793446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162411)) (node (node (lf 6375596059) (lf 9371810766343270563868) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 123158187999296) (lf 4765294659) (lf 4765294659)) (node (lf 1892553) (lf 972870987395973132) (lf 1892553) (lf 1892553)) (lf 3440987)) (node (node (lf 125905692565667) (lf 12885426216) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173398212746) (lf 14227783764) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1941681) (lf 6125039693076896153626) (lf 1941681) (lf 1941681)) (lf 94560952975371)))) (node (node (node (node (lf 1597573) (lf 1008900880973791243) (lf 1597573) (lf 1597573)) (node (lf 1333091880732508196) (lf 17046683688) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714443) (lf 139652607492186) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 118759605141536) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 981879282806915096) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 119858310889516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189267) (lf 9150621008329054142554) (lf 52233044189267) (lf 52233044189267)) (node (lf 3260675) (lf 936856486981271620) (lf 3260675) (lf 3260675))) (node (node (lf 153933305790484) (lf 900805692213231644) (lf 153933305790484) (lf 153933305790484)) (node (lf 12953559197) (lf 8043735279319965663286) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 118760410144836) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 53328528744465) (lf 8486457122796149047324) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953940559313576148996) (lf 9371954901322555981888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129207851638955) (lf 7674566191972782178324) (lf 129207851638955) (lf 129207851638955)) (lf 3424615))) (node (node (node (lf 1220741) (lf 15301640203) (lf 1220741) (lf 1220741)) (node (lf 26941055131661) (lf 1035947767908483112) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 981901273039814740) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 936849888569327652) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 1053947873035026456) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 1008900880974135340) (lf 1466531) (lf 1466531)) (node (lf 120410617757850) (lf 9150639028225121796196) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260687) (lf 8781560015069509140550) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 774704903586414620) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 8486484158687564480566) (lf 106115691372703) (lf 106115691372703)) (node (lf 55531981545509) (lf 7453151215494289850380) (lf 55531981545509) (lf 55531981545509)) (lf 3227973)) (node (node (lf 1008911880453079184) (lf 9150593952646429409308) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 139651399532616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 8191237155624174780436) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 1638544) (lf 1053965465221333003) (lf 1638544) (lf 1638544)) (node (lf 6936768500368374268044) (lf 7084369473998944649260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132995510293) (lf 9150611997831264501844) (lf 51132995510293) (lf 51132995510293)) (node (lf 16711884985) (lf 999917875538673700) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161240211) (lf 16643981336) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 9371954890327439704108) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 118757323137046) (lf 69825364451415) (lf 69825364451415)) (lf 3490077)) (node (node (lf 103914654638221) (lf 8633895967397272535068) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 9372062982216054931510) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911075) (lf 7674566187574735667212) (lf 16040911075) (lf 16040911075)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 1116987273641295912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 8486484168583169130568) (lf 14564270277) (lf 14564270277)) (node (lf 17114718383) (lf 828753600967917590) (lf 17114718383) (lf 17114718383)) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 1035913683047514136) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1144037459110920278) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 972874287944171562) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558232961156) (lf 1053962166686400536) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819341467) (lf 109963377180726) (lf 12819341467) (lf 12819341467)) (node (lf 53332690051105) (lf 936839990213214246) (lf 53332690051105) (lf 53332690051105)) (lf 3375405)) (node (node (lf 10805829787) (lf 8043681221830785957916) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 136352327729216) (lf 5570617411) (lf 5570617411)) (node (lf 2040009) (lf 936849886958714892) (lf 2040009) (lf 2040009)) (lf 3277151)) (node (node (lf 1026915284114751620) (lf 1026926274868150312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 126458065109076) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 7674566195271317061658) (lf 1007735) (lf 1007735)) (lf 125351036649479)))) (node (node (node (node (lf 1335443) (lf 1116987274916986924) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1035944469373550632) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8781650092566125297862) (lf 136354475212896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1053936877918584856) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 128654404042796) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 8486529217773582450784) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 118760544862278) (lf 3449251) (lf 3449251))) (node (node (lf 10404098780955983101962) (lf 981870486713860124) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356211743) (lf 8634031089679745056822) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459523) (lf 130856380227694) (lf 7181459523) (lf 7181459523)) (lf 3277119)) (node (node (lf 87046200935750735069642768) (lf 981870486714236956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 8634112159970596012096) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062978719843958954) (lf 7231862348601457147924) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 15704342539) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 1026943867054456872) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 1117009263874195540) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 7305766427282834440228) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 1008916274136809496) (lf 1543675923) (lf 1543675923)) (node (lf 169328146415636) (lf 1116987273641639980) (lf 169328146415636) (lf 169328146415636)) (node (lf 6241869853) (lf 16443441275) (lf 6241869853) (lf 6241869853)) (lf 3277079)) (node (node (lf 15944730714125) (lf 8486276978811053899804) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 8412724203990356328502) (lf 12819292335) (lf 12819292335)) (node (lf 1603336999258325028) (lf 8781316788803793485836) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227975)) (node (node (lf 2885984291) (lf 9150611967044938924060) (lf 2885984291) (lf 2885984291)) (node (lf 126457663258823) (lf 8486457146985404858440) (lf 126457663258823) (lf 126457663258823)) (node (lf 69826438324303) (lf 6125012669280108625942) (lf 69826438324303) (lf 69826438324303)) (lf 3375481))) (node (node (node (lf 352267) (lf 1144039658134208523) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 819749695953223724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200348022960848916) (lf 9150639019429028773972) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007707) (lf 855785095410728998) (lf 1007707) (lf 1007707))) (node (node (lf 5704425491) (lf 1026937269984591896) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 9371972904725949218860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 134704671227936) (lf 123710025195679) (lf 123710025195679)) (lf 3277089)) (node (node (lf 846763051944411276) (lf 7822284264148849655836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171361) (lf 8043681241621995257920) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 828752500785184780) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 6778298403) (lf 954863182198259752) (lf 6778298403) (lf 6778298403)) (node (lf 1777865) (lf 8634085142770878251080) (lf 1777865) (lf 1777865)) (node (lf 9372022478413690945710) (lf 891813891356016662) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3359103))) (node (node (node (lf 774698310208405636) (lf 94560953106456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 9371810775139363586092) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248573974) (lf 1117021358502264918) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310388959) (lf 909828291610361904) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830433718291) (lf 1035951066443415576) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819259547) (lf 8486403093894271664182) (lf 12819259547) (lf 12819259547)) (node (lf 12986944728738600452128) (lf 118758665314346) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522861)) (node (node (lf 10671579287) (lf 116558702215196) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 8412670166292385923136) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 972891878117212172) (lf 61030076801099) (lf 61030076801099)) (lf 3440993)) (node (node (lf 1368103) (lf 109956934729768) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 14630469718) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 999900282681540634) (lf 1007715) (lf 1007715)) (lf 1053928081825431563)))) (node (node (node (node (lf 1089541) (lf 12885426183) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 119852807929896) (lf 11611234467) (lf 11611234467)) (node (lf 1513254010252492816) (lf 136354743648356) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007253) (lf 972870989006585892) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 981884780365135896) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 8043735273822407524396) (lf 12953460881) (lf 12953460881)) (node (lf 104576584816600607743361050) (lf 8634112177562782056544) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 118761215950928) (lf 3178765) (lf 3178765))) (node (node (lf 10671595675) (lf 1053928081825529884) (lf 10671595675) (lf 10671595675)) (node (lf 69823216672799) (lf 1008906378532274230) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (lf 3375425)) (node (node (lf 123708011454623) (lf 8265123215508996046876) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 116561655005256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 972868788909555732) (lf 7315742765) (lf 7315742765)) (lf 3244399))) (node (node (node (lf 13221798021) (lf 17046683659) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 1035953265466703912) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 8634058127770183745620) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 7674728330355460833316) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570224147) (lf 1144024264971190296) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 8486484153190006341676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 720657312494387220) (lf 1826911) (lf 1826911)) (lf 3522841)) (node (node (lf 10478164982626875818004) (lf 7084369465202851627036) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17114325151) (lf 9371954895824997842998) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 828747003226963980) (lf 15906676901) (lf 15906676901)) (lf 3195211)) (node (node (lf 11476967587) (lf 819749693805658152) (lf 11476967587) (lf 11476967587)) (node (lf 180324806475844) (lf 1008916274136924232) (lf 180324806475844) (lf 180324806475844)) (node (lf 13503584176538181550126) (lf 972865490508840982) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785))) (node (node (node (lf 1400971) (lf 819740897712504856) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 8633895976193365557292) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1026940568519524438) (lf 117112149942421) (lf 117112149942421)) (node (lf 208915397443676) (lf 936849888703545382) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1946329093) (lf 1144030862041055256) (lf 1946329093) (lf 1946329093)) (node (lf 136902151184567) (lf 9371999926323713490988) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612319) (lf 1103486373316771876) (lf 140202699612319) (lf 140202699612319)) (lf 3309863)) (node (node (lf 4228128799) (lf 8412580074508629049372) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118368) (lf 9150485886046581620800) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 972867688861040652) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 6778331173) (lf 1035927976698888232) (lf 6778331173) (lf 6778331173)) (node (lf 129207314800843) (lf 9371972920119112007752) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958097) (lf 972881983183503382) (lf 1958097) (lf 1958097)) (lf 3473791))) (node (node (node (lf 1302673) (lf 123151745089560) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8043681230626878980140) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 8634085152666482901082) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204243271902) (lf 1071957878195994672) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 84023517438318590189256710) (lf 1053967664244621336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466222563482) (lf 12214517814) (lf 104466222563482) (lf 104466222563482)) (node (lf 123710025179297) (lf 134703463465030) (lf 123710025179297) (lf 123710025179297)) (lf 3260721)) (node (node (lf 14966579351) (lf 125354795368476) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1026926274868330560) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609034) (lf 7231817312605183361044) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375461)) (node (node (lf 88858040197222780681601030) (lf 14227767336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 15704342614) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 8781388857392947822624) (lf 811059) (lf 811059)) (lf 327691))))))
set_option maxRecDepth 524288 in
private def p31295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1841f4422980be08a2232c61f08c901ce02d80728a8718742a1446b8c3e11aa233c61f08cd118e30f846288d3187c23446518c361942067c05d019d04be02e812e9dd30de47744edb80623b6a7c0c0ad1f0106c601981b09ee305c47b8501d8a4a007280dc7090deb1ea437a5019861a094280bc171020d01d602d80a300e940563a284208a0314040d641ab82ea13fc0d5428f84c20a3a809c5c50d091c663b887189f73132c55646c18f8a1b0236fc0071f721b7a07ec0b7021603f2808c0190741403e0ef8ecaa01b09f47fc500b80fe402604184eaa00f18bc76644978062012a249c49709263b32802c4070bd91abe2b3804a80f71abc03d4f73805a3dca77ec0311df93e2e04a8f8aa0070f24025500181663ffe20380909ffb3e240344051806601427fdc34903293fe62ab820487cf01841f34ff7992631fc2658c629feb1d14211473f8f8e1cfa7f9c29d01213fc605781aa8e0301ec38080fe87d701841f54fef84de02427f6c34912a53fae20384ea9fd310542754fe78aee3b32354c6351d990f9e20183e68d1301ec34486a89fcb018420783e69fc719b41924fe180fe021403a4ed789e23b5a7efc6a900f507d60fa82009fbb193c17247ad8f9a1eb43014fdb85360d827ecc34905213f5e2788422864719b419147178f461c5a362c6b50d893dde003807b1eee1a2a376c7710dd93f560608fd382fe040a397c7b50e5d3f460df82549f133e2403d4fcf837e07aa355c6ab00f53b5e03d84231dae1aa27e6c64505cd04060be81009f970bac16b4fc9896610dc260849a842f015c10b4fc7850a0d427e2c55f03e13b860178ee09f87193c1754fc18e961c743534fbf8dda1dc43524fbd8f761c8a7ddc7b91f51236e46d80d901ba264246dc8db01c221c27dcc7710d213ede13782029f6b19247d9c65f0f721f343e54fb18e121b8e3d486e29f5f03040824fad886a12d434c4fab9e1213d27d4c6230c911d963e687649f4f3c1c10682b29eab3d5427a47bb8f7a1eea358c6b100f53e9621485088ea31f343a84fa382160ad27d0c1a506c119ce31684cb0ce51a5634a865e9f3f143476547d78fb21f5c7ad4f9d886a3b327cdc40901213e660508f868dcf1f143734f9780623bea7cac0ad07aa013a36ec7b50db90b2e0be82cb020d3e4e0178efa9f2301841f346fb85661a867ac864880ef016c03b428d8d421bec1464f8f8f8e1a827b3cf6705193b36301865f1d9a1eaa34ec69d0ce53dbe29a86031ede1dfa374c7c70dd13e360d283649f17056c09a807b00ce3e2635487c50d3d3e1e02d802d00e53e1649b81e313651ab6356807a8e6f1ed439b4f838dbe1dc439c4f8180623b7a144c06505121a8437dc7c70df53dfe01780469efb01847bdc40301211ad63da86b48e031ad43da86ac8d271a4c38046b38f8a1aca363c7a30d8d3de602d80748ac7158c0f846c38f8e1b0a399c7c50e653dde3e386aa8da71b4c0cb4f7580fe0a827b9c0a1008d3dc606081009edf1f643d54f6d8fb61e563e6879483eb1b7c03d86930d6107b60f6800d03e93dae1e7804c9ed30a247b3c07b0df21f143544ec19d82191a7b2c37107693d8e007801b03d50f2e01983ca8d3b1f5c34e87c98f92197a761c6231d851c562e586808d371a6c38a4f61838e072430c469988a61d5c32586990f813d7e25d818b09e93d7631286469eb7188c79f4f598f721c163e687049eaf1ee43254f558eee1a5e34b87bb0c8d3d4e3dd86970e460d2a7a8c28106951a263448745083d3d3e31883a908e13d3631d861b05be19420f7c1bf006e07ba7a5c62f0ce53d260c8834c9e8f1c7c387c7d90e1d3d162d186669e871d443e687749e8306341a64f3f8ca619ca383c707069a1a5c3914f3d8fae1f643814f3b856a3bae32f8eeb0e0d3ce607d82c09e6f0a9479ac1fd057d1ebe3d786028ea71ef43a94f338c6e1a02798c4d91e353cbe07d810c9e5b1c2c795c1130d7b1a6435e4f298e9e1d8e3ec87629e4f06942844f258d2e1c4c160475b8fb21d6a791c2ff06020abc1144f219e2e186278fc7bd0e0d3c761b08f1b853e0a5c0484f198bb2199a78bc017003214a278ac1cd04f208a2789c6351e2303ec2394f0f861e199a786c27504513c2e32384f31e131eec3de87769e0f18bc18c82be9e0b10cc2284f03801600641cd4f0185fe0c0c02f81bf04ee08a277fc32d05fd3bf605580469df70f5c0264ef9818a03a276ac3791da93bde030840b06f20faa77ac0e9002e07c2779c30906053bc603f808309c53bbe041808d0355012605480488d6f1e8c35b408981120072776c65f0f063bae3de87ce838707040e186189dd3102c1d84ee7882a0242772c17509c53b8e1f784209dc302a402341b181520f3c02441ad836201fc0d64edf87aa012a76ec61b0c6e194276dc0ab00953b661e8804a9daf1f143a24ed580c2102c1f144e580c20dcc76a44e189ca023427043cb815a0f2c0244ed588060f8a769c65f06961f2c3e687208d2b1f3c34b87070f961a543dc8eb69da30c443334ecf8cbe1d8c766c7d90f913b2e32485351d931ee43c0c7cd0f013b1e11e865f0dea1ea43e84ec58966126a761c6490ce23b063db8ebf8fb21f5a75ec6270c95033e067812e9d7718a43254eb9887e110400e4eb78c9617d41594eb5838a09d41054eb38966195c26084370931) (ReplayFast.packedGroup 6 0x44e621a90ada15a1eaa868d0d108a144de2e285ec9aa304dc6a8513584ea0714102513384de44ba11cc7050ef608e415c41cb8396073430c51318c320734181512f837a0812896c0af06b60a82895c62b0ce144a60b98090a24f02bc0ba8090a24b104c1db51238b461642890c34d0e421c8c38287bb1d6d1f5e3eb87b6a23f143c765511d9d92192288dc50f0a714466885809100ba0c0a88bcfb31d7544561f18598a2270b843285111892a0f6a7dfc22f00ca3efc10b510f82c602f408b428d80460a32886c7790f95442e02f827701211c0602087008d8b058c08b86c501fd148e29191098c82186210cc25d036e08b410c428d84660a34034510782ee031c08450e188164382882c58122070c4c10a82fca20317c433750ff8cca054c27f84aaa1fb3c7c39150fb864e43e615482fca1ef0d9481b8508a1eb143429a50f38866114a079c43301e53dbe2868f6ea1e3132c33990ef89ea43b63bc87e081e719cc22987530fb903b6079800b01d943ae1898672a1d309dc1a250e789a60f92872c43d08c5438e23e90cca1c30de41d941438da2050a86fc7830f2d437615b85ff0a71436e2d48666a1b3186c86bc311074716ac33343998732003c1d150d5854a434e38682b2a1a31d5c3e54fa7854a0c647d3834aa19f131425984f4a19b10f423250cb8b3a420a864c43d08d1431e0e882b2a18b1f243c98582a187132c27a50c1854a0c6416050bf8f621e642c246ef8f261bba85ec601056942ee1108ef2a17314742c850b78c16199a85ac1a506bd42ce18982fea1631b3c3e550af824e12aa24ec4c5093942b63a98452a157064427d50a9a1520ad283cc4bb20f142a62fa864aa14f10f42544ff3852a3fca852c3090ccd428e8508684a0db12d483650a18b9e17340489099085a141a84fc5cf01214276325909b9f7a0d3284cc1a3033a024284bc0e102854256189834ca12708842c950918cbe17bc325508f84420bf2846c32d210d422e14d85eca1130c4c843c5c50d0142160df8228a107016402b906ea1031eec3cb507f8d2e1b3283ec18306c141ee33d82fea0f301540299077831a050283acfc920e71a5c3b35071880e10b4048506f8a1e1612836c435093d41ae02d80a3012141a600581ea87830dc41e083b0a0cf3e3c39a46b382ea02c47ff40fd8042010404a906501fa1acc34f506582720192831c61d03e11b5629085908947128c067419780ca1b540cb506181563b660198ed8a0bf15041ce83a1079a119282ec099004a01a21e9c3d3009d416e2ee8666a0b305f4081501d8a4e40721bec48d09c50dee1be837b0c31415e2e6867ea0ab1b1c3518066a0a7406c11e505187e61cf2827ceeb056d413600b80e886ab0d54333504b8ad20baa7a3cf470695412601a80768ba7174c33f502d8b4640b2823c00b008d41162d190438b8a165281dc345061640ea820c08b035117a62f48666a07f143429c503d868a40ee1548302a0730c442d5825686570cac048503784e206048005035830240c21d6c36707591b567c786d4a0670dd41cf503184fe3b9a817c411076d40b628e8596a057168c2cb502988220ec2813cecf1d653b7e0568edea04b10cc7ec502385661c14390834a8d6f1adc34745e58bca199a810c1f300360e7280fc61b0ccd1b4e39e86d29ffb00dc7bc41c3838607ca7efc41306e20eca7ecc6910e053f5e018804684a70d9c1d7424f8e52197a0a7c2530cca093a039c14f00e53e0e33e827f06893d2e05180768ec3005c0f9474d8ec21d3277ac17d020d3b160538f789d8702f40ad869f0d82045a3ecc0a700ed1f562d382548fa7197c394834c86eb0ddc1ba86188fa3059c39e47cf857e1c3c38147cd84be0834144c097004608cc14442db816210ba03ac035029a01d2169c2d30c220b6a3e3cf83075d0a2602982888f8b014c7fe41f5808607d234ec6530d391ef61f98fd68f6b09847ec47b380763bd207ec15d01f91ebe01d81ea8f53194c76147a78ca63d2a2c3c6550b0d160e32a85828b0b19542c245818caa16022bfc6550afd127632b849c8933195c24c411780aa045a0ffc04303fd01a602980688433015c10c411980aa046208dc05502350ebe02283ae80cb014c03243dd80b20f721d6c04507590806021820081ff010407f43db80b20f6a033c05300cd01ae029806a8cdf194c337449f8cae127a24dc65709351e9632b8ec48ce3194c33846758ca619d23d1c7bd0f5d1e3e3de878e8ebf1ef43af47138f7a1c4a35dc7bd0d751e0e3de87828ef71f343d946f18f9a1bc2365c7cd0d951a363da868c8e7b1f147ef472b8f8a1cf2394c72b0e511c36395870c8def1cac37b46e58e561b92368c72b0da11afe39586be8ef31dec3bc476b8ef61daa3b0c77b0ec11d5e3bd87568e771dec39d46cf8ef61b3a3ccc7a90f311e463d487908f0b1ea43c246918fb21a423c9c7d90f251e2e3ec878a8e3b1c743d3474b8e3a1d2a398c71d0e611dc63b887a488771e8c21d476f8f461dba36bc7a30dad1a2e3e3868a8cbf1f5432f47cb8fa6197a3d9c7cb0cbd1ec63e8865e8f571f3c32f46038f66180a3a6c7b10c051a463d5860288771d3421d40078d22001a347c68f000d1a3634680068d171a2c0034fc98cae3f22339c6530ce53c5602f8f149e1b017c78643e380c20f8a03cc05b00f10f9603083e487d3)) (q (ReplayFast.packedGroup 6 0x4a562408502a52703849455291875236c2947cfbd1e814a36255860921494a2e31386988d2f1a5c3914ec19d8219ca8f6d1ed1d754a263ef8670a137426c75d41e983d2150a943c65f217e1c342ff82b4a50b3c7c15a5283854a1e8c3cb528182de024293fc7ab1e3e456285fc655217d4206840864ca4fb188c765527b831622b293cc45924ef451c15c5275831a04fa939c6370d0549c606180f0a4db19542ce926ca4df42f4229526d8a1e42fa0a1c0e1028549ae32992698c463ed2930cfb30c9948a666b84f11a29431632a90c48e870b8c68243fb87f61d0a82fc03f20bd065e04a8196a43f02a40274fbf812e3efa148c09f052140c602d9030a437169c90d51f7804647da8fec04323f9462e2ce918aa433026403346c5817a1b12832c02120c91276259849c8f7b02743de47b581361ed28fdc1c724510f6e1f783daa36705ec90f511b804247ea879c59d223542e606391b2a1070c643d34f8383023e0a801c4b921e53e1e05590029dff0c1c77f4f158b4a42e22a8c5512431128e0bd84a28b17162c78a484da4c2014c02b880f109a420c42740798b56168c933807901063e1c03b9255001e0fa203cc5ab0b46499c7c883e524aa003c03c5267a49e497403b52659f220f9421e926386e611a2930c80f03c6213292fcf9107ca0dfc857525d801a003c92dc229011e0f9292cc67f0d0a183c17c84aaa4af049c25652558cca494e09392518956185c181524f8102020c114801b07c9493620a82790121492e20883c0a493184417e524783c60902922c0d30571490e23d8502a4830694283523f824e483291ec5a9105e16ac2cd805300ae202c2d181e3106e420e12086ef210548ee15482d4a473077c3fc523788fa194291ac7830a6948ce8398eb2a4630cc48d4522f83b6168487a522d84de0822108c21121ea1e04370522b802e002c0f84073814601ca914c2c5040d489e0de82069be3420432544e7882a060433e84e69aa312d425e897a9a8f351c6a88df0a44b2ed40708972a4470e244f95031814240c20ffc1b504d207fa906c43d09551556311920c87b70da41ed44138aaa104a786c1c51e19488605491baa43f103425284e6a43b48740ec81df1269487648481e31235486e1108250a433183430386131ec209bc1025217815646ea90ac04f009a020c909c00f0761465e312850d232e1922908c2a51d9946be2a391aea41f12d421a8450a41b3b0433751b9836a46e2905cf530c994826252812ea40f07ac2a152058c3e186c2415203888e18626a3c1390266351a900c60f0c2e0b728ffc30b0ccd47ee09c91faa3fb015c0dc868aa3f7025403351f98c2611a239dc59f1f690efe323873b077d47de1198068a3eb1efc326414982923de28f9c30b025d1f5e38682b883eb1f5c7d441d583aa07d28dcc20d23711a863509158a02b1cf480a51f1824e0aa417f514f896a453a8f7c5f5056947b63dc870522b147ae32386910f6d47a6287859d0a691cee39d87c09f1701547c54ded8a1a14ca6f3c705057135360ae8de69a87350c6f681371a99350e09c81331a85479e30085f508e1436e30e90daa3cb188c33751e386da0f6a8f0c7b923bf1c1415951dd8f021d728edc7510eea476625c84f4a38b0c2c8e251758b4245d28ebc30d05360d928eac5ad0ccd474e06e8458a0470a9481151d19fb20aca8e7d15d0565473618982dca3970c643d391c98696471e39487e2a38b049c0a951c38e0a0ad28e0c3131e6546fe196830706c11d36318874d1e9d46f606e90f2a3770f5c02751b984be07d28dbc229055246d618482fea36705dc08151b1836a46be1358200a34f00b48d34f6b80663daa00ac00f002a006c75c84668827104c1d951ad8106020433e85d6a3570dcc1f151a98c7e1a023a1c3dd0b761dc43a14fe382da09b47f14fbf84ba3efa8d3c0a1009546961cb803b0a85468e0c891a1a13619328cfc40f0b120e041f2519d8f621e642bf519b82060b7287dc30721f546668cc886d01ba26328ccc0d901c2235a8cbc7b90f0214ca8cac50f0a2a306a8c9c5d91e6546461838666a31f172c31e867ea31b00bc02650dd8712437422a85fd0c0214e48ae82b4a1bb1d543ac87850e1a43728c5c3892313143c299514b8be617d48a551878c7e0cc43414fa18cca3e828c2c173221503ce25c80f2a09319940aa904902a5460e25984c5093140460059010a3030c641a6517f807201e28bec7ab1e3e0aca27bc4bf09ed45ee25d8fb4a2f312f406d90f2a2ef18cc28a8ecc8e2b18f438a4d65846635928bac1db0a7545ce0698452a2e3018402e84aca21b443427a516f9d9e3f228b6c6271f69410e2d19042a2d7016c008800900ba45a60778156a2cf138c3424d7d9b1235f409a8d26a2cb1a8415a516380b6002402f801303e2095a8b0c6291d95457e29a915d8f0a1c228a0c30d00b6017c14d9140a2b70a9406c82b4a2b30a9415a5151861e016c02e9150a2af034c0ab41438286197a8aac50f0a69454e030805d09aa12b28a8c1a502a9453e21a8452a287018402e9142a29b18d479c514b88a6452615a91478e1a1d628a2c05b00ba05528a1c43d095d153e2a78618a28316ac12a513f8f621e14299504380c2017c821513d8c5244f2792cf250fb91a6e34d82c0a27b0b04325869b8d361f0a89dc4c50935351609c81331a89) (ReplayFast.packedGroup 6 0x182c30e82fd12fe0c4c287864b1f4f1ee43e187950e5215fc1a585af050217b41288255085a3ff24b3d28d02860f6410a8309203e259c5f88bf317ea429430e8bed25a641ba4b3c309203e12f44c18987130a4294311861d12fe0a566f8906e82870c2480f814306124a34993829512ce4924997933506260cfc5cc8bf316c23e9c4bb50c7854a431a7d3cbeb15fa063484d4e73831a1f4a4b3c14317e2050c5f990a50c3a19545fa8bed0b3a49a20a1c309251a4c9c14a814324924cbc99a8313067e2e644b38e7301c226ec4b1894f1d760a943dc87c30e0a1ca4159834b03a20a041284e738af24b64652496786124c9c94682950286492419f8b99266a4cbc8c7865512ce39cc4b28961127e145431282a50c961ee43d6843312b139ce1849327251a0a540a19249067e2e644b38313262a19549a7865f0ef61ca438687b9130a0d2c140825103a23ada5ccc061255e02447f9842d04aa41ac283496782864c9c1849335265e4c5432a80e1030e4cfc9a5927f1679050e94681431306064e07085791851061e070857882874a340a18655214a18749a792611309050e32a8309264e01840c390a524a2187408a812b01c215e499f865f02861b44031813f04aa060c0c94579a29649ba0c9c50708063fca0c3c187182e03849a08c18830f0c24946932726b6061c0c989bb137a258c48f86230c961ee43db87c30e0a1c3c39485791f4e253a2bcc9bb0c46192c3db8ebf06120aa417e83130ce626720c9d28d06124d6c0c98b99173603849a04193a67a30a20c3c309264e4a349ad9353030e259c4b286230c961edc75f8193127e0b8c152857912b10a56040808f052a0f9412a800f1ef115e675f86230caa10cc265869123ca15e4739535b85364a84128825507ca00dc00d8f790102029c8458fc50bad064e18482a905fa0c4c3398958830f26144c387f30c46192c3dc87b70e0a3afc9ad8941054a0c6497c92e3056a44f43398187032606442dc85b701ae1c029adc9870c46192c3db8ebf06120aa417e83130ce625e29a9d32726a62dbc9acc0e126822dc29abc62326ab19547da5353a67a03840c68c2d25ae4d4c58552d786324b5a9a9c0e105523bcc1a781150eb249d422986cd0c024a121a7c6d10e5206341848ef305fa04541899077069e018c1408254a6a31674608534b96de4cfc32a8309031a197c07087290da249d40a2811500c60c0412a831326a14cfe2ce8c1ea67b0c2499f828126964cf29a8c281069d4d3e2ce897ea69b2da49a48b6aa697074412853498b624672960c21f04360aa48db833925814d1e1c08528a68b0d342d783130d094d0e3cb87bb1eb94d06311926ea67f03848a5933aa67b03848a5930aa64f4c54993533b831a1a5a950c40325414ce6222812d09554cde0ef90f4a66b0cb495253338c223bfa998c70b0e1a1d5c32f85f908ad2e5e8cb8b96a65f0cec996c63f0d0542f685e8456a64f08541ec932717da49b45f853278612407c993532b81c230445fd8c21031a476e26591db20054c9e10a928d07b24c9c994d26d13060384614931da296192c3dc8705217a4c72993c215251a0f64991d32301c225fa991d323183d4c96638929313694c8e8a5864b0f722fec219931c8a470aa429153218996443298fc37908160f9298ec75108a603844c1879520de25fa946c127251940f6097903ca49349243414f2987123ca298dc59d0ef54c6615284371d994c5e587831918854c5630e90a4a627077c988c6550a1e1674776ceed0a69478615291e0a33b1954287859d23394c3e0d48506a61b06340c488f4a6174aec32553098bfe1612983c0611d72118c232837301ca0072982c61f21493ac62d88eb0a60718b4267869ca5b326ec5cc818d25b1498e030801d01d2498a93dd27b12bd21c60c68870a603132c62f52ff801e0dcc97d52fd861a407a97dc469018603a297cc31921354bde00780eea5eb034c15a52f388661e8a978c2a5056d4bb648280dd25d94bbe06e82b49f5b03747d652eda2963eb2975c62718e941be2ce906ea5d3045483652e785d6336a972c1df14614b8e31783190ce14b860588154a59b3fcc2f652898caa145431291eaa0e73b3c83647c5a0e64ae218dc31b0f891e6e31585b123b21e6c3cc831325111e6e21a86550a2a18ac8ec87970f361e8c3b582a3259a41b296fc177018e04ba937c64b0f721c143a8926ea5bb1804229528f86264a3c32552dba3c2193283fd07f24e94b66189833b16964b5e3839158a5ab32d4648865325894b4e3118df0a5a31ee432652cf8ef61eac3dc8f1f21514b3608a91b4a597133c63552c9831a0512858d0b102894b1e07082b8a58b3b3c95c4eb1899e3ac2961c20d0a954b0630d8619236a18ec1a24eb187523ac273ec7030565380e73c8e0309e239f295fc1fd058521d607080dd10e94af618991b497032e1c7598b80a577379c3dc52b9886a460a95bc4352306188c83951cb899e472a95ac63720ad3ca621a8f2920d94ace75f86729e533ca422852b181c22692957d2a320ad4ab62d88554a557038406e8860a5530cfc95246978d2e0d42949c43325254a9e00781f0a54b1a0c951c6050ccd4a8620785eca53f10cc945529d8532096294dc2a522ed093e127834e9e133c243265299875215228ecc5150b62161a876c67321da476294bc3891e09))) (q (q (ReplayFast.packedGroup 6 0x729cac4cb0cdd45a68b492549c47179c711539187524e52812c12b067e12ac307868294e32c6452a8b13162a167c28781e3272129a6070865514ea29c45278a6922b218a428a82a520494e5632587bf0f2215229c9c50d27231894765538f854a18cc34852b385fe192c18992b30f6d4c26382879526120ad294cc5150b624a629c5c7290dee1c341a8938b04853d461898f508b07167c311864b0f721f0c3ca872906a20a042f685af0afe160c2ff822d25b54e360ef89c4a71704e415c5389a2ba0ae29c3c4cb0d394e163948fc6a7071c8c35d8112a1db132c8765041815e41041505381967a4d7c566537f83c647868f08eba852b0a5487d537d83c64dee15286faa6f3192c3dc87810e0a43cc22782b89dd715e425c91ed166d0a5610a82949793168477548bf8572437438588bf17921d5c8de5377a29246f29bac115060941f678d907ca6c3060c1a842f18c3646420e6c31305f9064e31b867e8287050c0c982f1267a4d84997918f039a2a9c6298b17229631340f1850d22be4d729b9c2a526e34dcc38482b2839b431499783d926e207345f653738a1e1e1429a41cd8a1e2a2c57e81cd17e54dc6862936fa31e2fb42878a8b17de2bf40f1936b8c663b2a9b2c6331f694cf64b3933ca6c3050c0c9936b26ca260c1ec932f26d631568c78c55218a25fc287892b128226140e6c1e3054a18dc0e682b298ab25fc9b08c550c4a26029b0d0c50caa1eac78f936112554dae18592af24bd4d960c982f1265e050c9b280e1097a30748a5813116122a5c8ac81e31ffa1c341f2865f0036006400781f301e2330a9b2c14303264cbc1ec8dc525054cd63c29188839b07343845283a18a195407084bd0cbe1c34941919d0b5e19fc31b915916154a0e0708e36a4fb456452e4e37a2b22c126e2c0e1097a15e2178c307266907363cc867f0b5e15fa0c9c14326ca064c0a181cd25062fd45458bf1263e2fb40f1927d17e6186c80f919116c23ff41f2801b001e0dfc1c081f309562f9c17782f10c3218ec57e91070632371471d846f1c6d49f65f681e30a1e197493e5283a6ca494c25e89871306196c32e83d912fe143c9b589850c36407c8c88ffd07ca0dfc1c084ab12f20bc4219862d0c3218ec31c894125064d8a9b5c4bd12fe188c62ac4bd1256078c287865d1d95064e0c98bf10326050c1ec865526d6157c2b48bf51516167c3bd87b10f721e645cc8fa918a94dae0c9814326d54db620c85af0bd94dae9b5936707b2431432a87b10f322e649b6935b189e1594625536d95521594552536ba46a4d9a9b4cbed26be2bf29b3caab18a24d6e0f193108327073492981931306050c9ad936592ce0f9430e91911ff94d8e4c38b9913014d6e0e6925303264d6c9b15007854a401a9b1c655269e1ec43cc83d9130a261c5cc856513014d6e929935aa6c325fc4a0935f83c64d7615282b2a6b71954995d34f24c1494e185925283274cac9ad856903254d6e0a1932b01c24d4e54b914b183a4d2e61581e30ca61f5e3eb865ea657050c99585690abe0f640c3934a95b32b845cc8ad8a697195454c8c2d184a167c9a0c7b10f322e62995c14326554a562149294a657061c98e80e126554cf67fe83e4a657195486287b10f32197c38683d9251a2e649439327983e159460d528d8caa431432f870d25194c7632a90c50f621e641ec8a9b15322e642b28a94a51b3084943c1e3057148d632a9269218b167486249678036003c4b34ffd811e020c9374b998a2a16c42bf41cd82860f6410a8b99039a3ff49439234a2d32e6492e926722d148d632e8bf115162fb4287906f03c648d43cb528782863ff494684bd263a4a1c9528982a51b186c8c8928ca63b2614952c30b024e12ac3048666a50f0f6410a814324ce49745cc81cd1ffa12f4943906f0f2e499c92e8b9922d21eec78f84bd1256078c75b5287a2d225fa7fecffd02862e640e68bf1042a0f649368beca1ab435432f4ffd9ffa4c749438143173207349528982a63b049c8c892d98c1212aa952c21507b2464430484ab024e4a92943cffd02862e640e68187250e0c1c80f8c28a5a72b7c9698b4ca09f2a5c6158b0903c6194c152904ea50f08541ec9286a5a7078c97852878caa038493690c5250d4aa618382a9064e0bfa8a5cc1d0b422a5a862c59f15253ff60a18b99039a3c3410a931f07b24a347fe92a918524cfc93690bf218a26dc28585150b5e049c8a58caaa2d30c2c0939168a5533ff40a1928d17320734933821507b24b4c954932913694b4e185812702ae034c2bc52a987b20854952d26d12fd452e2ae860f09553ff60a1928d1ffa2dbc0a18ffd251a2e640e6914b18514a36927928d07ca0dfc80f82f309554a36047926f85424a828a5c131249e08541ec9207203e0bcc255914b06fe0f94046925b88064c3a903d26d183d452e1ec926d26553ff61ec8143042a2e640e6813101c24c725ccc0170032496a0e6d25d039a006c4b3c38106e6481a0e6c3e5011207340df839b8a8615ac1cd414382860c249468967254a4aa4852833d0c1212ac17c8b991f4f3e9c4bb84bb17d53e9e25c84bd12f9259e94683090286407c1ec896726b63ff45f88bf316c225dc184865d09762fac5fa90a50c16187417e8bed0626143c7d38fa89ffb0c2480f865d097212f44be8983130e26144aa90a50c46) (ReplayFast.packedGroup 6 0x30b414a925f8caa49827cfc2950caa3e7c3e59103842a1dac442906d022a3bae81d8300852b167461041b7828606dc14a93249d6f167c3e547e18a2a10d432a87650f2a1eb48368eeb23b119ae18990f8852b06dc14a866b182e050c1ec855f181a4ae4262876b0fc230943cdc5b10c5619ba335ceb702860f642af8c05086a0c24609879b0b6219ac9444eb78612050c1ec92b707d20e041b9855f0a8607447d487b90f2a302496d85b123b219ae3d482a322050a560db8295185916fe21a90d0852b306414a83d90abe309c7ae87b90eca3acc60142958286303a0dbc65502860f640db93530b7e0a5439d859d0a1e303425a84350ed24ae424c906d022a4aa48ce87c9167a19ac15286908ed3167432a8ece8e77322425a925e852b0c1c1ec86230e763adc25a84350ed24d6c2878655052a296c8f5c2a523d53ade31183d91d6e2aec0f1829526f62caa75bc4b926b62a3a39dc6550e7612d421a92b7158e167c3e487630932133c634473b8c46195463e8abd09721cea3b4c4350a1e188c32a92b9098a1d9c3b4876b0f461e643f082a320de440c7ad45bf9d6e30b2263c59d086a19548ce926d0f561f2413387bb0ea61d8c7ae8453093241b406b84c3098e16fc08b86c30f393ade75b86551f220fa4862808f003608a487d936b26b62a6a9b5d117168d4d969ad8ac4a66b4cd43aa8450a6a706dc81e814307b23e441f4808f003608a49609353086a4c9c86286550f921d8c95c849920da04549b2850f233a19ac76682a306060c2c4be5365a4d6497a9a9d327218a49ac60652c19f22023c1f4801b0452023499390c50caa01841ec8c0f0f921d8c616906d2582045418587c5a0763c8a0dbc1430f8a06da995c31305460bf23e2c3d9264e1f1460b933f0caa4b1460647c5a64e1f149a8926a8f8b188c3e28c07265316749355327896a12e460241b7828606da75bc4b50972320a0dbc3d91f220fb46168c19036e3082374c0dd0af106de115859d0972195493687ab233a3c7c3dd82671eba16fc3ce86e9042e06dc75b52c18caa3544995503d82864b0481e932592ce0fa281ed2c1207a4c92969c01b04512f266498cb115be4b4c32b8bc8a64b038425e9352a5bb16840f187ab1e3e1d4c96e82b6a6473ff47c852c18262050c1848f9107d2023c0468403081e00641c08373211622149608543048a4a82960c14302620c241f480191f22023c0468403081e422c442903d025e0e041bf8c2b26464a841408c292582472e5848b6d1816472c5ff532387b2050c81e84bd02623e44201840f21160c241f48019011e023444282150c8a4ca49924eeb842a3baa974c115060144e60708655097a44e42cf87ab0f923c7c3b19159250e2d1c64592e9255144e632a8ad7158a167489c531d8caa2b54644859f2271497e32a8c9b15aa32242cf92c4a2d3167c537503d81c2195425e813102863e441f4808f011a006c00c812f207a259c11490c50f563c7c3dd87531ffa0c1c18182a3056e114c2f984350c8e4c740f181d9145940f60a183e906e60e0400c8f91081e100c046808f097a04c41ec83092116221410a926d207a4a841228543240e15947cf8c070f36306a81ec3d902623e44201840f21160fa400c808d011e0c24442821506e60e0495082450a86191425e926d02624c8a7cfd26d18413bae08a82a306052216097888498a7259c7fe83ea910b40f418041438286166c33085ab0b522214775918f265e38dc8b48aa7189a314c58b8c5703c618cc7cf5169a6de2fca775c88517e2050c2d59169110a25dc92f8143110a16a45f68eeb03c6143c2d5859b17e64c9c5b0939b15fa0a9446080d92697457c15a53278a1e27fc0f1859b050a4e2c3c48534a4fb46648ac525f910a050c2d4859b1dd62fb45fa862324b3078c88f4eeb8b562a2a442c1430cc24c9c71b9255110a260c6e28c28910b050c99392550cc238dc442927d130a4cbc8c780790b360184775850f03c64d2a92ad25524be103c92c534b93024dac4a04eeba65e16a43328eeb12fd49f62d58a990caa0184997918f0b56166c4958a9514a649f49b284b915213bae093815724fa034c775527da04a49548509258a49f16ac33280610d0a492420785cf249e024271bc63724e64ad433f83e5233e0dfc25582f70c31221625e865502864c9c99785a90b5619942cd83d901c21f2c3d586cf1e3e2214534d2871c6d221607084bd265e463c93e926d233a08542d79251249219fc08a832d0c6e04fc534915903122212993c1430b5645a499389830b5216ac2cd84bd183a03849a58a9688b3452422c539fa43a0aca9cbd1b91a414c9e9cb81430b5645a499383d9273a4e7c2b28984a73f16a44bf81e3130e188c2d4897f0a1e166c765539d8b5225fc2cd898126c61e5c3c1922f12214c9e9cb81430b52166c9ce939f264d4e8e2198690a73f078c07084bd0caa1f5a993c4bd0caa0f643d887991732061c993539d8b5216ac07084bd25194e5e9cb81430b5645a49ce86650cc2166c49580e1097a195499c83d924da1f2c3d582150d9e3c7c9288115027e4e7c25393a1a2b2294a9cfca670312222a9cbd39702854e761ec9399272d4e6e15490fb064e18ec16f8f0d05a94e662d58a95153624ac2d884bd23394e5e2d485ab15253ede0068fb6894f190403092a921f6129c92e81cb0a46)) (q (ReplayFast.packedGroup 6 0xfa4047840f00360dfc1c08bf50c4637c45f785070306192c3dc87c30f2a1ca48378351069a08541408313254219843328523258137c6311859d1be22e626e3c07917d936be15483049b2f167488e918898a7050c03c8c5317d9356621b8c3698a72fa445f931103be27fa45fc4b317d506de5cc8f6d0f3501e603c8143117e06da263c285204506de03c84c702863e4482b86110c0a188453a83e90036023c11483d9036e19941818115185219243dc876520da302a4e0ca751ff9131e03c87e10286314c263861d0b5242944e04c53828622fa380c3892669131e0a1870107ce01e47c883e9011e006c6298229098d315621a866b88663192263c40f0d0a0c4c82b86210c224cbc1ec8c550cca141c1818183022a131c25a8b0116ca426c60644c7a18a195433584c698ab415c3108d59218a19549978d5118aa3ed49414d5986164aba629c07902863e4482b860514eb16ac85249c18b52314a4dcd0a5267922fe95a8f908fc3050c1968fe50d091da60f181df13811cee183832d0d0a492420785cf25a60faa380c07902860f647c883e9011e415c95a801b0c2218840db859b0cca16ac1148303022a4c9c9aa93270caa41cc606466b8caa4d6c3bd87b90c8e2a62263c7cb0ef61dac3dc906d0c9632220dbc14300f23e4420786852542415c19686050106023c85282a080f3050c77b81b70b3619942d5923d00f216a47c883e9011e02341f68403081e006c00c800f06e607cc11484c70cd64a5407781030e761da460e93230e02078c5608897156a03742678dae8e03365c70e8e431c7a35646e38e3f1c8a035c06e8267013205ac23787008ed34d4c1ec8a9b1842078c3b4811502ae21d445f4769981e3ca45d7473b828606dc263866b0caa0fa400780191f22100c2b292950b56023c00d82290b5207cc1b9808d00f219942cd83d90e761f843b492411aa21f243c98b9926b6306a3b4c0ef110a055c08a8a751372078c25a8ba3118a0e243b44a7594ea3e7e25a8c0694eb19543e587c90ed61e4c8368b9919091f861ec8143036e166c33285ab00f216a47c8808f011a100c1f480190036131c33585650e7608a4995473b8caa4d4c39d8c0f1f3e2a6c920887525b919ae0db81430b560fa400785a9003201e4332859b07b219ac97686530fc229d46a888db25ba2a5a53ac653207a03bc25a8157022a41ca3f0cc87195e12d4935476981ba365a335c143036e166c33285ab00f216a42638f910806141c3b48183011e0fa400d82290fc212d46a88c0d151e301c92081e316ca4be4890866b16011f860a181b70b3619942d58079098e3e442018503011e0fa400d8229001e006404683d90fc226e4920848926b6159c9cc49b98caa22140778157022a26e43e592dd0ed6037483688c4937319548398a8e8fc3050c0db859b0cca16ac03c85a9098e3e4420187690caa023c1f4801b0452003c00c808d07b21f2c3b587e124824664935931c8fc322140778157022a41b4603476987b24d4c32a873b0caa2a6c0f1869518591cee64584b5086a1f2c3ab876b08a641b406980e1022a055c4dc44c7836e050c2cd83d9098e30ac3299327182a4b1460544c7828606dc1f48f91098e15942d5808f003608a42d486650b360f6439d8a75264e440c3f08655264e4b14609473b8b5616a4332859b0caa0fa47c88565264e0064046808f07b2303c21a8f9f27362c3494d8c26898f050c0db93270b5216ac2cd83d9098e30ac96a92891829131e1ec8143036e166c33285ab0b52131c993873b26c630343b492b9182d4d8e9939356a64b148c1a292c185fa184489cc2030ab91cee39d932724d5131e1ec8f91011e02341f48019003608a489c8655264e4b0487d9325181e30642638c2ca64b4dac6595139826244e444241b7828606dc7c883e90106003c2b7804aa6470e245d541b78286093c0db52e581ba114a81ecac1190e32440f1862311de037498541b7828606dc81e92ed25ca10d425a814307ce4c8c28381831206037422987590d7e044a991c6231f5a2332972d2ed190e324431188ef01ba192c3dc870525ca0ae2976cc93196a12d497652d58ca648d45608c871922168493452b7a46a324c56f8cb50cae16840f18694a5134adc96a503d828606dc81e5235896a12e463f503d87b2302c60a8c2b256e30a20dbc1b7207a050c1ec9235264a4a241f39323060e49047c883e9218a023c00d8565045248749b7850f0a6a1dfc3c99362a6df26e44d087e113654a261ec8f9107d24314993808f1ffa006c2b2830704524a249ad8a9b26572a3c3f08a94a5130c1c53a8c208fc310d432a85150b6218ac5cc87e10f2e1f6c3d1932b0ce148d60db861b2149440e9a48c0894eb301c6088c1b098a18ac3f087db0f3506de0a181b7049f4c5499241b7828606dc1f3903d2206093a2c1c93b26b626da127c3d91f220fa404792a1003608a4944824f096a35442838a8f181a060c0d2858316c9093e1409289246a093c9208984849f431432a89850616141c33381830c160bf4189824f17264d6c53a51038286440c9b753a58f061c8a9c5c50f03be14d2881c3d91f220fa4047808d0806103c00c91030cba12d46068a03180e188c0ef911ea207422c184938b181a4cfc32a87cb2206481a9c5c62324d616746038fad11914dbe0a19289a5124d4e25a8c0ea513) (ReplayFast.packedGroup 6 0x13341848885042a4c6465190bf0be23ed2651c30907b24d3c4c3855f1302328c7ae5319a0e6188c96253178c464c1295cc50f0b3a2e3c31192b8a613078c4e453058c4e319a976c60121494b562598916a58b197423480d30c964c243dc526f861611a4069814b0c960c0c3dc82a32385496e08a924386260c028f7c7ab1e3e11a406991ef1f6929a61c38a68a32b023492d4a6987d20064098837f001e006c9318078899b0fa400d8f91011e08a400c808d01062214332926e894f185417e4387870e01e4253923f1309129e1c38079087a12ac09584cd0c3e464492785ab0b3619541ec8c2d094e29a428791950f5649b410a90fb14c20a944e781df2149465603c84cd070e187c8c8843d095604ac9278c2d14d2129c9ad51618f56429678f8783056e4b1429c4a698c3e46442d48c1e894f187c8c885a90b56166c99c923f07b24a249218c1f15322eb428781e3119e300406c8583184a129c58582a52695160e316850f0b622e641d487970f1e15221c3c4cd070e01e4534858295b7403c4df4a698caa187c8c8859b24d1160e21e84ab0256187c8c8924f0b5216ac2cd93391842160c253850f26b6298c314900f13a1160e30f91910b56166c32a87ab0f764d6c7ae8ada870f01e421e84ab0256187c8c8924f0b5248f42d5859b267248fc1ec858314d2490c8ca84a7130e188c85283871ead42964a582a50c961ee4382939ea11710f423190cd1e5f0dcc01e839c94d3160c03c843d095604ac30f9191249e16a42cd923f223a41cc31190a48b0701e421e84ab0256187c8c8924f0b5216ac2cd9339247e160c8ca84a722c2188c5348a9314a63ea46cb87b9070a1c1423480d322b129a621e8a6906e60f9420185070306192c3dc87c10d7a3cbc0f1908a9e5f23245828bfb01b23cba534c46901a6192c3dc870514d145866108a9b161a143c0f19160a32b166c8ca87f125da4c1460d92d51529490e2149242a60b166c1ec934317314bb63f8919518422a6c96ac1e31d95160e25d85831831493e196924e8b07447425d8a9103c6188c8458f56899b01e42c184cca53716a499e5285971a12ec4b24c278abe4a143dc864b0c46309a942c55f0e0a1e5415c928517322b240ec8a38a50b2b3c0ec8a3ca50717d494250f98c96074495d4ca38b621ee43db87951d7e476489592e3042a0c4c87c8940984f189465147f18c461bae3128c268b0716a499e85a92609133603c843d095604ac99c923f099a160c96992888b0701e491f929b099a160c2668b6f00f210f491f9339095604ac96986eb099a0f6460b859d087a12ac08a8655250606343bd919d0e424d12375cc1f099b4a6c03c843d095604ac99c923f099a4b521c3c50f087a1e043828795211641bc2bf81d703c6079413387f11252085c3759189070a0e1c234868d01a60a9c15a52dd8a2a4e42845c43d211545a60ec8a36899b10f496984cd09f7447428784faa1171e0438290f3258a0ae227dc65d12f2189c84544cda23a12ec54881e3118e2fe406c92bb1d790c6e2ce916881bf0634311864b0f721f043e186cb0ef21ca493a907709ea13ec7a080df07e6133404c831aa5ab4a6c862925ea5a7496c1f2801b001e498a92dc08324b54b161c280d308d14b068af82b8a573403c4f6529b8b564c1403c5289930a12ec60b5283a67e19543bd87210f961de4367818d24ea036427a8907099631cc8ce866d069946e618c82a51d764be489e87b90f6e1f0c0ae87050f2a1c3c394935d0afe3c1c1a585b7013646e23d3c3191d764be43db84ef1d7e1e9a88ecc11097625fa859c4bb12a94296287908ba01e2442839cc190976261a755c43d007e00ec2344e3f898a1d9c3ee849d049f3d6c08a90b2828716a44b3407980f22fc41278079028615a471f8f9107d2103c2b2808f0036100c5388229060e15a483992b50caa0f645fa8eab17de14543158b99036e390c3cb831305fa0a8c3d1848f17d13aae32a93672682312c9ad8aa49c8716c45cc8f6d225538fe0a18f91011e093c95a808d07d20dfc1c086af068a103c77b856500f20f648818e3f252a2fd47218b73187a4c5c6178bb10b620ea47554e4397de2e7c7588be69c7f38fc45fc8bf17d138fe8398e3f0caa42943d5908b1e3e1e0c9ae822d1c85440e30d8a74a14b41cc32a8e3f16c21eac7698f1f06324d7462881df1439422e93690bf0a2a312a839c59d17d91abe30d82a90c761862127c143049e3f94357503d9e3e4d726e3c59f1b8d3f962d48f9107d2100c207908b12cd3d4e58784b316213ca654f84b31541390e55189c50fc316749c546af849e1f8403c81431f220fa40478403081e006c0078a7104522fcc87d8afd0c52100c20790fb01060f643578e429c8b10dc54e4e4394e219243dc870526d22a8c5558df1154938fe58d8b15161e2c446e3c4c5036d29c62d5908a849f093c03c8b60849f093c9978079028629c42d48f9107d2103c82b838106e61a143108543062607449508281204638f458c4a71849e01e40a1932f231e3e4420790570d0a18841898dc717e6100c71e85ab0a0e29c40c1909a9b8f19546e38e3d0b362fa445f8fb49c7b4a8470ec28118a5371e32a8c41267e313c6248b19186e143c259931898a73d4c324424f8286314c2d4824e98a701e45b0807917e6371c0a18c5300f20f9c77b83d91f22)))) (q (q (q (ReplayFast.packedGroup 6 0x266e0f19160912b131498044cd8966301a1c3c1cd00f2187c71b8079247e073421e84ab25fe187c1f289c10aca166c03c843d0956073491f92ff07ca15a42b7861f138216ac33283d9070e4e6c91f8b810a1e10f491f8655099a25344cd88952692260244ac655112a1f24936919d05460a9475f82150b620bf48758b22933712ec4b489790b0626024a6cbf91826160c5d244cda0e62a6c0f187ab214a0a945864387839a15bc03c81cd247e10f42558e4307b24bfc1f285690c3e27042d58dc717021994047812b073a003492e8eab268e1abc1a284cd05fa0a8c44a899b070e0c64859934c912b143c21e865509761eac8ce894d214a16c406c81e31129390e1ec843d25fe0f942b4861f138216ac6e38b810cca023c09592fb08d2118c006925d01a611fc9a386af068a0bf415184cd129a12ec9ce892a929b195479d44cd899a25345b34dc79702195483987ab0f06371c1c290f31be3078c54d4dc7a0e610f423480d319474a3454d4b818caa44743d8879918422e6460d49c1a32227025a7c3190ce5266e721899b1f0a132c71d495d83c6077c4e5494d8632390c4d588f7110b03640c492d6870f25341c38944899b2ce458f858315e50e1e26581b6839b01e430f8061070e073414ac3e70a0e3e441f4808f011a006c00c800f06fe0dcc4ae926308d20c2c0a386670b5608a43508f232076184482b41cd870e0fa47c881cd265e415c2078685065a18448c782950a460dfc00d80790c3e0f64266830b0cce166c2d585a90d42045432a87ab0f923c7c3b188850a1e4e0456c849f1d6618047ab8ab695b32b0c9af8b32910b32246518c9a899b0fa47c8852306e60e0400c840f080602341ec812f099a16ac77985ed042a09142a1933f15b113361b9837f07b2050c919933f08d2034c32a87ab26b63c7c8ac8a60839b0e1c14a852307d20dcc1bf800f00363e44207840300f20f640e684cd14e24c1c23484ef267e221410a8dc715b349b485f85151955221618485ab011a023c0f8825702963baa291cc0d0966305a277c56b091513361c38f91081e100c0e68a7106120fa400c808d011e0a541ec8df1110a085490383871f22103c20181cd14e202341f48019011e0c2444285ab06e60e045c041cd870e0a5403c84cd07d20dfc1b984690036003c9838143267e3e4404782290702103c0468ef700c20f640e68c1f09de43ec29183131b8e3f9428786550f561ec43e48c170f321d8c5a78ad91eaf078c85244ef8616006c30f932524dd07361bf837308d2006c0079307061608a40a186550c3e01841ec8f570a1e07342778523062646546e3c5670915148e1858f23028e0b9c1af41cd8552148c0e644cd870e0a541f480191f2202340978df102864cfc00d808f04520e042078ef707b2133418390fb14d2371c937c6550f621e649ad8ad8a46719544db8ad519362e4c6558b450b3e063428a877b0f5642fc3908f1f06a208b49ae41cd839a46528dcc4c521052d3e30082a523062d3a654c1e321a913be27784b3171a2b346548b3d0632078c152862f214a4d743ee87031e7e123c34844ef96662b0c6408b89192a0a9431781e30632429439187dd230213bc79f51959fca12cc6548e4319413f966478e431929371e6448cb319362b546e38caa9eaf32242598c9a939f078c0ef89ce9be337c464084b7135d37c625984bb134d328e7598c729703150c12285ec95db3c3417e4a698d4218442ae91391e1a09ec18046a186060bfc13b8228852b0e1c03c82951f220fa4201840f00360064007837f14e2257439d86a092bb490493146a187d2006c7c8808f0806103c538822921f60dcc1bf8fe508d2034c53890c50d42195496746a18d421f14311930b0c96078c3dc870527411f1660c84b3181d1a8661086230d4213ee59b84b316590a561c3807914d23e441f4808f0806006c1bf8373052a415c30884fb0a0e4654234814706160c0c95785ab045113ee9979057081e1a14189862107b213ec18592af0b3616ac3e2484d81f6078c6e147c58caa1f146138fb48f8b11a4069865523de192c98592c50f721f0c3828729056a0d2c152822d14b612cc52c44fb87b213ec4ae895b2466256227dc6551c7a166c2d484fb1f690a561c383e906e60dfc00d8f910806023404780790c3e018414a8507232a11a40a3830b0cce16ac11487c4852b0e1c1f4837307020dfc7c8840f011a023c5348ef700f2187c1ec82950b3a143c651830b109a4ae457686231be23d5c00d861f0f2a41bc10a93250eca2e02576d1b90c4218a430c82a915d946e680789f0909b11a4069859d0caa187c8f7884d0b5649bc31086230c5218641548b0c909b21342598c0f151e188c87cc1e326152136287859d0a56213460c86231be24c2c8dc81e314b6148c5644ca38b3a14ac32a84fb23dd0a561c38a6900f20a546514c2796ce12cc5b2429587d20dcc1bf846901a60e0432a83d9184e47bc87c82950c461fc42af8c20852b166c325930b0f72074438287650a860ad414a8c070c02460a87cc59b18324d4431190f90a85309e1b9837f08d2034c1c0861f07b2309c2d5926f0c42188c31286290c323084154855f169149be23480d306164b14985821503a249bc12b4c2787b2309c2598143180d309e32e8c271821328e4aa83e906e60dfc00c8f91011a023c32a807907b2) (ReplayFast.packedGroup 6 0x4d465f8859f15154d366e3811f02464d327a5c1531e96055a9a6d0fb1e1a18fc81353499b8e047c9a4534b8cae195463f534986764cbc8d493478b9a138a884c61d0a364422758c6551d61498e848870d24c60aca9a2c4bf0f354d0e605859f151d44ee21a913aa68330542cf8a90a67b195c32a8c3ea6730a9431482be990312e425a8c80a66b03bc97f5333850a0d2a7c2cc81086a3122042c0851f094cae95c82fc8447073c1118090a64b12cc620401380ba004c3504b498c4618a43128b48a63b040c16952458c6e0cb48e58f33082a138c0429244a633122c2315301881a13a297fc30b24ea0bfc0b98152a5f70bfc180805f25714bd602e805f06014ba61528b0aa5af01f404281af22894b4e18592b9003a4b3e09186a0a3df0c2c6e381230616371c8f7811f02054b165618fc9156d4ae615782b100394ad602e805b02ad2b9e32586290c4e2b9a933c30b1e460c040409267035e0552921c30105fe017c3089242a55f4ccc8e5528f865a0d7a946c6570f921d8c7e48b62a50712cc462527582a6055c05181aea4df195c32a8c90a1231f0c84852638bf617d47da524f89662c02922c17b1f09490e1968f23060248ce13c8680a40f189c3148b1ea3df0aa419d863f15da0b722c5c2fd0b1618628e5c32d0d05467630e82af0a3e18628cdcc2b0b3e2a6a8cad1950cae1f243b187ab0ebe130421b8fc9022a4aa45868f1311a1465632b84c1221a2dc40c888d0a30719548b651058a2a16c4882912aa2af30a42cf8a98a1f3085497450bf8616436a859c1a106c13d5e21886011ead41fe2658b7aa0e716a480f504f822a0bfa81dd1c90ce1409e19382a923353ff60ec82b29fcb133c8f24f8581160604791458586263baa24ec4b30caa1f243b187b10f32131424e9183022a17f42f985850d3a08549214f57a5ea11a2797c1d10df53bde08a849e9dd718ec1548c9d8616327211fc30b0de61c8c1a583510626060c17e8159042a018c11f4eb18ca6195c6494e43a4ce055a71fd0d10a5e484271ec7ab0f623c7c37a82b70482018c8ab4e3781a6060c0a94dc785520cec17f4cad85520cec17e4ca383b24d722dfc6570b7d327e390835092cf06344b38144993b0bfc17e811f02463c348cd4c99897212cc61f4c6989963d7a604c23305712f26382875c973707b46e64b97a6ba2d2a5c0c75f0ecd2706311862916990f9e96782958bde17ec8b241b79f523b2c3dc85ff23bd037e03080790c3e037c14a80df07d20e041bf8f91081e100c0db83e70b5629c44e08c29256a1abc9508281239630aa4e0c0df1f22103c20183e714e216ac0db8c151382415c3428621062638f45b649c1836e037c60581b71856037c7c8840f080606dc1ec8a7106122db42628fa903ea1eec18c8e3f05522c2239dc0d30bcb4aec32643e781be0fa4007801b1dee06dc03c83d9028607cc8a585e513821cec5c083e71816195c8138bfe970331fc6528acb1932329c2b2856f03c631ac64f8bd7099e0ea472449c1a2963e4460a83e713824ad49978c9115ba32bc5a58657195127067c883e906fe0e0460a83e72296023c1b9808d00c20f646148ffd0d5e19941a284691e46034c08a8bc9181612743298ece8bcb06dc06f83e90286179403c494d8cae3ed22f2d14b07d20dcc1bf846901a630541f391ef0cae17bc56090f9190d0f9e2598c0a81bf01e430f843d01be0f9c23e90e30a06118c21485e51e5d0f9e03c861f14ea10f4255812b247e06dc1f39191249e260c54b861f232216a460e81e3185630a446686230e9b036498543e780f2037c21e84ab02564ce491f92d281bf01e491f81b70c3e037c71b8a7507ce0c1c9cd901f0b3616a44c18c1509761d32473c18b027d1d3660e88cd01b2413a1f3c0790c3e037c53a8e37247e06dc1f3843d095604548a58c150e9a260a41acadf0b4232c23a6c4bb106a194c3e586cf0e9a239c06c88ae91cf12ec09f818b115d1d3625d86530f961b3c0c6874d221a036426588e6906b12ec5cd8adf1962078c41a894d0e9920d606c890481bf01e40db80df182a30a491f8835130526e692290cc906b10f4255812b0c3e464492784bb0c3e46442cd8834929b1b343688f1f0cbe17ec15b4835a4d630aa06fc079247e06dc30f80df07ce29d46148c151306452c8c7843d095604544e080d324ca11a42079057070a1a14310928f12990f9e2d489b881bf06dc03c83e7185210f4255923f130630541158b6d097604545c080d9120a20d406f4b8189761d3483f92830d990f9e0db83e71851270625d89670e9a2db24b3c6cd0da23c7c32f85fb05690f9e03c81b7087a48fc2558115182a0f9c4b3896287cf10f4255811507ce2db24b3c98307cf12ec1f38c2a8bcb16a420183e512ce0c242f2494d972229cc2d08b968e9b12ec93a45838b4232a21f3c623031a49ac32587b90f861b2c394907706a208dc40980de839b379c3ed41b780f207340db847d0a06100c1f383e5087a0dcc2314387886e12620dbc38700f207347c883e906fe0dcc231847f081e15a430f89c10b56166c1c08ef70aca1abc95a83d9036e11a4069874d0b064d249ad8a948b07160c4a6474d8f8a328a0dbc74d170222540db8c1a97032f546348c971d6231f23a6c655191631d46568bdf168e327426084370a2a0a943a6458389662fdc5d185831811)) (q (ReplayFast.packedGroup 6 0x321c6388b43096610dc8a5877b0eba3c4c47f418f861642fc2c2939b166a4d944118b9b112a1384758861b218a4644880818f096613ec62f8abd11da03ec0f68a2d03b237320c7d3ff112a1dec3d5869d21f248f438887db1e3e317c55e8b2d11da1e6c33782a5063a0c7c07d85b7221a0acc161818f03b2075287cc30b093a1dec3ed866f0aee124c5fd4b9b9d6231d46458cb115ae2d1c21b84c10966167c3bd875d1e26240259ad0bf0b0a2cd49b2882309c243e42598bf706164e6c88090f90966132c9279283151e03ec0f18b9aa32b0a943d190a58862429287cc6532736186c8c8859b0f563c7c8ca93b721f22ad49af8b24a1f3131432987c90ec61dec3ed875d061610dc7e48eb321f2045424982150bfe4ff444b8f1314bd4c260ef9308a76f2cc49af8ac0a32b194c9cd830b0b3a143c3d59195093a124c54693bf15fd46562ce86530f563c7c9db4e3d83c60a9471e4b358b0a4e6c411861b26ca3ac48c8859b0f8a1eac59a861b2322166c8ca8ab9277e2ca259acac5166a4efe0f1903c8f470a9431a87a2988712e42598c42a5e70a9431a92f2a6cb208c946c30b024e4fc430b843d23934efc35050efa1de3cfa880d107020a005c15886a09d9b44042c04585a7e642fc2c284cd10462da4610889527ae2fec316869d06260c647758b048b0b42fc41193f30b0a4722461c1e3050a08f22c2d3d71d9a12cc94684c51d624f5c3bd87db0cbe1c349e18584892712cc3e487630ef61f6c31686731f924d942494585918616149ea528d9d62500a766ceb106162dc426284b316da2d8c287862d086e1a749468ecd26cb0c4c08a82a305fd472641193f316ca4d945fb8a8f0996078c9fd8b011dd60c4c5018673050a47229b2c7c526ca324aa02c38921a1500e2598c0311a213049e1525b898a12cc17e83030626045434e85f30f4943e67e4925b0ce516162c286728ceb13143bd86750fb6440233ac4c509661dec3e487db0ec61e4c33a913b0b020c4c87c5401897203743eb4539870a14e29ffc62d0c5e2c829fec1e31c793d4e25c8f529f7313147dc53fba1063cf679e935c9e7318bc79c53f9898a132c470507f898a41fa9fbc30b02a649d404581731e454fd62878580a7cb0a949f2537383be4dca9f9c82327574eac9f85131a2621a8203cc07909594fc6093830b215e12bc0429300a70f3144619862d270d4eae21e93aaa7df12e42598c3aa7db195c32a8ac0a7d7078c9b853e98cae195464353e7815205629e9c2af05ea4f4a9f2cf4921fa0ad29f1c2b9279b1c1435c53ad83fa152a99acfc90ed63ada97bcf33082a49ca93fc30b266a1a825c0cb8108e5499e20684e290470c2c9d68822a2934c8c868483183c645f2411d0bf104620c460e509583b22902418c82322924ea485f9095099a2fb45828831024e10f491f82a517f612bc26e84df0c6a499406988c924ce4f8c15a5095a75219549eb927e9047452485f93d7275242542598823152e4f9c0f193db0bfa457a411d0bf0c360c2c84a8667096645249eb93a910464f9409393cd09ba137c97b9143087a12bc98f926507ca034c00d838124ce1a84189867d054629a415a87090e0a1e143908f491116232c0f190f4a7cb143c259924f151e4dbe15281e322be0aca411c61b0616199c9d48b6516c2208c5728127279a10f41528b6309be12bc31a936f24ce22949f1c703062603ec38782c0a12b452485f93d7275242549f293e30bf24f9e5f88c0b16124f6c91f870317fe12fc3ad8f1311994f8e9d493e2a7cb195c9f1c7ab1e3e4f6a9f0c1151f914f6e54b935f1611425685f93d727524f6c32a87ab1e3e42549ea53dfa6be2a2a84ac77b0e42064488684bf212a49ca9edd3a90caa4f5c3d58f1f26df299c9af8ae4a29315bc9d49148a4ff2c1454993db0f55452622490bf25ee49fc60388c922922c1293fd3d726de49fc5e888ef158203740f190dca4ff12e432a88c51602037493f536fa7ae195c25c87cb0f561d5c78f936f27a94f7644980fb15614f6e5038f1f19454f6631b9112a5ef0c2c09393ab277e42bc25786a109ba137c15883e525ee49d2354c2a5086e1aa29ebd0c522954f56464888b26be226a223c6a10606005c00d844703954f4e79993d184f208a29dfc00d002e4efa9e7c15302aa00d40775149854a45229e6c12724aa12b275bc6551d6d4f2e3139074a793023c13c9166a78f032c08251c18b5e47029c2c191270a197a9e2c40d1f214f0e0c8910ca7830f9400793bf81de3d2a9dec6570caa302a9d5c12706164eaa9ddc4bf062649ca9dccf4b02af00e40ab514981ba45248a753b7951e2c049ae81d914054ed62298e3722194ece78693b185920bf29d7d301095d43a618190e905fd4cd6006801726694eb6921812724894dde06e9376a757185c22286a1001a4cd29d4c33b1dd54e9e04184e8a7431dec3ed866ea4870cb4921539f868a3c8a9cec6530caa32d29ccc40d07c94e465b6936715c94d8632591650f86034c394936102a54e2e093830b07ce424406987291e96054c00681830d420d3430b8313095e49741805381810241229b7c0dd229d292656e82a905fe0c4c79f85f50566076452453639d62445c9b1534d86164d329b4c4bf0d054d261859348a64f06441a848bfa64e22fa9b3c655222d4d8e9358b34822f045c9aac6c70d1d) (ReplayFast.packedGroup 6 0x2ada18dc18f0be6038c9ce831b09721f243b1865f0e1a1dec3ed885306162e4c65a8c9126be131489d8b4b022a29225c9c31b09724d6a429c8531723038c42ac61727e1214e093830b0d42003417f8313031e038c18d8c2d1e96034c0798c008d0f1bc439045f38b42167456e44c99eda160218dc18f17e5038e18d80e3062b42fc60840e381c60c6c85f830b062a490c08a812727d217cc9eb84c88be74d3418a45198b9a2e6a264c4c9165a4f2c59044c9a7de445a18ac0e3063642fc5f684b9062a2b4c32a8ab127ae45b218ac0e3217e0c6c5f684b906160c5428c93e9099217cc2278b428be712e49eb911689934fa425c859f09920cec31f8dc7195a045410a916d1f6a17c42f9868718bd132625c84c88a330c2c0938dc70a3231c45a186271d760a943dc93610e0a4d7411a938a8a331954264c59f062f445c8b68b20862b12e45c886550b3e45b45bf40e38636063c85f830b19362b546278caf097219542cf80e3248604540938c891d9e3f2463940e3a17e063c56a8caf0b3e195464d84b906161f2c3b580e319120c546e393e118e50c5656a8caf0972038c6448435062a19542cf8b45054a45dc38a8caa862b2e4c2cf86551d6d038e32a84b90b3e1dec39087cb0ef21d5c3d58b9310aa214c18581271b8e31cc5a2843320061e8c06980e301ae145c28c81530d1a060c1a684f506a20c5418b84c9050e1ab275bc3131da60a145214dcd9f821072641c115042a1a1e75b87c90ed61e4c24d86870b0131be25c926098db027c20f4c6b8b4230e60f1926298634d7c5854b118f0a47d2343c4bf0b5e1a1a550c09f04c63d9a18dcaa106160c6c921812718de4d2c9a68b11240e30c46358b1f18ba167428782a5096a3e72618c31b269a31bc1859243024e2a84588934b086630c459d8b2b0b3a12d48b64c31a6963cec2878acb246a2cfe2d0911696234d2c0c790bf194a31b47c28c81167a4f5c287858495430c2c18d9243024e31bc9a5934d031e311c6248aa1186230e4588850f240e10dc59f4c6f86364d341859243024e31bc25c8c831b9a3ca455a8b2518c6168432b91169e5319542ce850f1e5210d479d935b14ad3cee31491ea9e53445c58e4dcd89720c2c9218127022a189c83a8dcd0b4216745604dcda3062b0459881e3054a0acc3869090990731bc25c831b269a0c2c9218127022a063c85f926f27ae320c55b8ca9164d320e25c8433172f49bc52d850f22de324252dc7ab0f961e8c3b58fc9166514be259917c889f0c2c5cb431b8636063c185852f089e2e5c6e686550b3a296c6414dcd95964dfc59d4a5b8cb6481c287937903c62abc52d843323d5320e3d5916d1e3e2abc9af8b1e889f063c1858ca5159a31b40f1844f167a2e5e6e381272691113e219850f0b3a19541528635089e4842297cc4718922a846188c830a1e078c3138eca863742fc9eb831b18de12e42978b9724c6078c9f6911722da4d2452b4b9789724e2a297cc6f1b9a12e40c7926f0f563c7c9a48ad91e5216fc287852f172d3ca625c926f0f563c7c56c843516164d743d181e3156d37360c78c29031e31bc18581271b8e12e432a850f0f563c7c6e681e3156e4bcc5304dcd831e0c2c0938dc726ba2c2a18dd0bf1b9a168418d8a729b9b3ca46378dcd09724d249c84f29a17e4f5c18581271b8e31bc6e684b9272137360c78b6e98df063c5f98c831b9a4d246378f2926fe3d4a789c681023e4d1a6e6c30b024e371c57e82a50c52192c3e18a8b03c6434a641c5a10b3a2a9a637d26303c62a9c9b38a54984f1bd45fcc21504792f265a58a61164e4cd45994b818c6a03ec5c04b9b8b9e3c6c859809097032e0424d4b8f87122e92576c2a50a1e10cc59a431da4864fc20c7c18f217e0c74608476f856a2f24239431d831e0c7460a45b780f61dbc268431f85522bb491d431d863a143c32a818f06160c7c9cd92450b6e30145fc850f0caa18b421b8a9116062cfe0f18a6d854a4742227c50f0caa10cc348877f0e0643cc22782b68b6f320c5368ace863f0c742ce818f063e16dc7758313167e30645c78a9117f2078c3168437099e3cfc3ed87dd0fc61c143af872916fa231a5c7c31d031e301259fcc27167d16de0c78a91031e0c742db4b7d869a0ae4085847296eb0c2c00b92ce967f2e3c5c1930316f929b659f8b7518dd0c7e18f831d023e208c18993a9031e29b42dbc50f0caa2c0c0f182a526ba1c0c60285b717f129b62878655157629b452d8aaf054a10dc31a87a30d221eb439187030e220d3415a82c1021622425bac1e3054a10dc59ac6351fb24d72574c6910efe4552411d27325ee138a2c2c7a30f55111e31a82a51fb10c7e30d831d0b3a1954185831f0cce111c15193d306024b5c9fb8313067e034c15a8f3b0e0a1c84613834d0306161482445b7886e18d434844478c364ea4185863722624bfc22e9112863f0c7430d830b0cce18dc22393d306020cfc158831f0b0b020c27185d903250c7e0d793ce863b049c185831d24864a3218ec1270b3a063c30d830b063a10f48a193f127ee18dc069913105460ad4384878512ba455218ed3ab0a1e19549d4818f024e0c2c93f92d705460ac49e993f7279e0c04069818306260ad438187050e420d345ba8ae916fa18d49d141d5854a4bba0c7c5852736208c85f8b3526ca3ac45cd8895031e))) (q (q (ReplayFast.packedGroup 6 0x63c60b475f8b3a1f6c38fc78122a90b36316843706260b241668f3f15861f74381871f0ebe2df23b5c4370f964c0c3b58313209e126a59ac1e326f12b0e3ad8ebf086e133c2398f3f01ea473255bc4cf155d00fe01f902094c712cc561423f886e2b6a03cca6300f208fc85f8ab69623445c52f4ab78966195c6358ab5229645b2531c079047e2adc53146d98e961b6256dc24f0c952ade2ce84b324d5298e03c823f0b3a12cc32b830b156e295c53184b31b8e04549e589c703be498a55bc59d1871298e8b68ab894af195c51ad16d222e295a127c7b90f6e1d9475f824f09351a765888534892716740f1937b1ea64d8a03cc69d047e2dd403c861f196631cc24986a921f64aa4786811f204e190451a8ac1191a078c9c94a358c46447c0f18ab68d53188c35486230cd2143c80789c910a74dfc9279362892708fc34e80791966187c63984931926319c2878627201e28d2249c23f0d3a01e4659861f18e64d345c984930d53214c56044938a1e403c92c89c880f31a7411f8b75092601e435490fb25523c3408f90270c82298c64c8ac1158716849354a638c46298c55bcfb9255a2afa531c59d24b11aa632986a919322b0459f8b3094b72a7c52c8aad0f8b10cc79d46a98b3a188c287900f265212e45094079847e124c185812705fe038c9f88609062610c403c8a6318e6049c95486230ca6143c79d8ada80f30c4c07193f10c1210c4311865300f212e45f88c73024e4aa42878f3b201e275a34ec23f0d52188c34e8cb314b62b042ce850f0f89296e0f185a10d5208fc31181b68d3b08fc35486230ca61a7452d8ac1153e1674536c4b91f69296e45f85a11f691a7611f830b024e0bfc189869d14b612e4935859d14c72ad426581f494b7188c7608a9c8d3b049c311830b0b42078c03c84b90d3a2de4287900f13d11a768908e37261501e62d081270c461a7425f80788f8b403c4e446a9892632cc9a186a9047e47bc7588c670c4e1f147da48f194b62b0454f859d097249aa354c23f11e2188c3298a6319661aa45608a6b14b216743d3853894c723c43348653047e241c52d8ac1153e2ab42ce84b922d9296e63584b914c5241e185812721d2021403c48f1892608fc65993430f4b14e432d8a8f17261aa60f186a911e2143c3d284310c0211a41c291cf21e523c65c98853a6fa2cc23d2ca6d16011aa65c9858181a64c2a29ccb9318d64fb47da44c9897e4432208c7831e3e0ae415980d30bfe14e4234423f847e12cc32b848d0636063c2f98b75099210449a690fb25523c3408a811f204e183c2c084c50f961dac96287a503c617f430091608b0312cc32b916f18f5148e0f182a51669132611f84b30cae123418d818f0be60c2c3d587c90ec61324262925b042a148c08a92c50f4a078c21885fd25d9148e32b877b0fb60c2c17f831326063cfc55b85f527f913260c7823f082212cc32b85f3099204540c784b30cae12342f987c90ec63f249a48c7a89930c2c6e382ff173a0c4c32f87291e92241a208c23f031e132408a8410899312cc32b848d0be6148c26481e3156e10dc52d45238be617f42878b9718ed13262598657091a17cc3d5903d179110460c7823f0966195c2f9830b06060854264850f0822078c53086a9156d13262f98add1c7a2d2a208c4b30cae063c2f987ab1e3e10449ae8a6088230c2c97493fc847f08fc18d818f0be62dd41858cb324de2b0c6488c650a1e10440f184cb0b02047c2918b3321f6085478690270c82323c2d884c90f35148e28791950a461eaa2c0c62d25520bfc5998313054a2dcc3394411831e0c6c6598c910a1e3194561926f0be60c2c0098c9503c63bfc196934d023e441c17e8b33042a3c349e482a5232a08a44298797037e06842c088f1012216bc07d86850d023704208863d1b92151c6474b738fb61f7485287ac847f08fc0938b72847f08fc18d818f0be60c2c17f8c8906263194265862d0a461a7218fc33b0c7e0c7a263c0fb1b7908fe6558eb70636063c2f984c7024e49bc5618c91171228cc5998c652612143c1429195047d131e18d818f06160bfc644831315862e245198b332612131a655ccab1d6f0c6c0c791ef19663252655c31b19564c24659c127191132ae0c782eb217e07b46558147024e37e45c4819111e132ae18d80d3031e0c2c17f831319122e2447893e51665322618582ff0c3e10f491f93f10cf644c2639c59b23212e4e313862916392dce0c78ac3171249bc2f98a3311e2148c9c24a6389663d4c3d38b72906b2b1421a86759e76298a24ec59d1069124e18d80e3031e124c758849d256e1674637449d98862aac9ad8c5889270c6c07190bf17ea12e42498adf106a30e2249c0e317ea12e418581270606085432a859d0f5649b43a983d9095e495c21884bf27690c6e071818f217e0c2c9ce831b1966326c56a8c4f195e12e42cf84930c2e0a8c30a82af05522d14317877b0fb62e4c6448435093a3f9c33a4b93968a18bc657830b024e42bc25784bf0f3619bc65585af263e29a2249c31b031e42fc071939d1966326c6278caf15aa167c25c830b0ef61f6c5c98c89093a19d42bb849318e52e4e185812705fe0c4c3398c7294933c3408f90268637063c18d8c1690a7085417c83610502414c159431b831e17cc071939d0616214c18d8ae115ba2b0c287849d0926) (ReplayFast.packedGroup 6 0x2f9c25a85bf071215bc5d047019026049c758830b0e021f2c267862d106a3bac1898f3f1516078c3af4835886e143c57e852315151c0621b8813024e2fd49a9856f0e022eba418c30b203e2fa40f6856f07320c5c5478b6514064c241428e228f9316fc3e483890ec62ebc24d84bf2529204e18591c8810b0c2c08f808488e712d4219863501f62e0423981150eba054c3a891728f9712d406b47c58c5a18bc59347a7992612d462c476b8a1e078c1528ae8847f038c11f876b0f4b303425a8bf28ed715f4071830b00261daa3ccc1a5065a0d842ee8f328ed701e431b93a90cba1dac25a8bf115162bf45f38635062a10dc25f88c113fe03ec0ed847323ba45523b5d3a90cb62fa46058b0117ee2a3c28784330a45161628785228afb0c2c19f811f05fd15de1c48bac8a33126c3b38753241e0e245778b81116513263278dd4889f0cf42e78680888f2ccc2238ad8863b1364342423fa7ae08fc31b8a9901c618dc937863d184a1ec43c2922f141908fe18e823f15320c7411f818f0cae4f5c1858c290a1e197c3868c311b8e32b419d8c82847f195c9eb93a90ade113c11f84c922922a9a264c23f0cae143c2648a8d14a618d471f8aec899329542c28a9c889f4ea49eb86570cbe1c340f182b927aa4d7c06e8afc863b038c547935b18150c6e84c8508862f0e245d14315a14219fa11fc4351c89063e21a8d58822f162c34040f3867a48cc17e40e380f2135492b92552549035e267876a80f301e418a8079217e035c07184b30972321c0798c4c81c742fc03c80d718e242fc0c7807901ae32bc31380e301e64fa48a58fb481e742fc0c7807901ae32bc18d8cb281c742fc0c7807901ae32bc0718cb10c4631341858c710866132c07982a9022e2b6c643411781e60aa406b8079217e3134638843301c632c40c78caf0616049c17f831321da38dc94540f3a17e063c03c80d7195e2b4c5a1909523c1035e06b80f30c2e045c03c90bf063a133206bd0bf022e03cc86282a90c220a8c30b80d700f20c74561865509920c5c2278623112a192c21b86550f721edc3b287950f5a3afc759857d0aee3b32079c23f00f242fc0798cb3099903ce03c90bf01e613ee25c8bec8993195455e859f222e2cb218bc65515ae167c9b5411781ae01e485f81170992215486283168993045c06b8079217e0c2c27d823f0cba12cc2648cb31916317c311864b0f721edc3ca8ebf220a19cc64283130c823272264c4b900f242fc18593ef18a230cc0938623256508fe08b80d700f242fc18580f3196613242cf8ad715622af47dc8623047d132606b865500f242fc8b68bfa81e7045c06b865500f242fc18580f30992167c5518ad715622af421986231f722b6a264cfb524d64baa079d0bf00f2045c185812705fe0c4c264859f15462b5c55880f31c6e43b2264c30b024e0bfc189811727e210c418190bf00f219543e593870eae114c06981531c86060c264925689f7045c06b8079217e1464659879909f612cc5c287a719151e6628c8cb3022e035c32a8079217e0c2c3cc859f14ba2b5c5588abd099610dc1278eba8f331dec8b687db18be31d45bf91b91641146608b80d700f242fc28c84b918a22ddc3d38b128a3342fc03c80d7022e195418589070a32167c5518a5d15ae2ac455e84331d76132c1274519a22e49ac5a343178552133418b444fa22e2c8208bc44f217e431485f8079022e133406b90bf00f20c5e32a8316822f038c06b8079217e0c2c21e8127196642bc6e384af0546137493280d3056a1c343e18ebb1609035e85f8079031e307a03cc18f00f20a8c15480d7022e32945658b3b03c60acc289c70d0f863aea249c30b065a490c340811f0a31045e55780d700f20aa4548937f1605035e06b849300f20aa408b831b0a2612cc354cb3126fe2b02289c0790926035c08b831b05520a8c85f914b0717424438682b303c64fb4588431b85520a8c30b8127215e12bc206926501a6459431386291649045e249818f1851035e03c82a90636124c07189c102621aa43cc8eb10f4a2b0456f881510262a9c52f8435098a3cec32585110a261ee43db87510eca3afc907845322763d6c1c580d7022d1e9675885a119522d345318b308f332e4403c46a989722c5c9be8aa6822f059408b45398c46403c4e2452f9e360d92249caaf0b3a01e415486110546185c29c831d1586124c29786a90a1e167432a86750c46403c5298f3b086e271a33acab9086e19d2354c6a9158914be287859d0caa266c2598852892701e430885390c2e0c745618aaf0a1e167432a82a90546124c2978623201e26fc4e387c5138914be41a8aaa8927167432a81e30a5e2e4c24945398a721e64557850f0b3a195403c82a90546185c3d284b31336295a29cc799155e01e415480e30a72310c25988f08a731e64557859d00f20aa4151853914ae167432a88308f332abc287859d00f20aa415786150546185c185812717224fc485784af09ba0f6493280d3056a1c2438687990f8615fc7ae85af263e29a475d8b06967f0c4c89e4ac386160cb49218f1323950c76185812706392abe557818f15312abe03c82a303c616749b8407980f230545618aaf0c461674287900f00f22812557cac300f216742878b3f155e189c80789ca967f01e460c81e31586143c2ce807923de481c7654ac380f2)) (q (ReplayFast.packedGroup 6 0xfa63af8f3e870748fc87384ae8637049c87f422380f2049c8a1923f09fe06720dcc07901ae11f42f989cf18524ba49b841b381ae01e423e80d3139e0ae43848785185217cc8aa419d861605542df8f22822f020403f834481c7035c30f80790616199c08b80e30366185c30882af08ca113c34082290bb6067418041b380f2187c185866701c60bfc0d9860f08ca118c0a383cb0a1106ce185801300f2113c341868109b2176c18d40e38c3e01e4185866706760cfc9ec80e30c2e184415882f5091e06e408484d91f063e441c140e3867e0cf403c861f0616004c07184650366051c111850483670cfc19e8079061644c433d857f0a05038e0d9807906760cfc5ba810901c60c2c30f93d90cce183c21f845f03720fa47c1836905f20e0e1728ddb1d4a3a74738857b169631dc07d890286d30c2c350800d1e9506ce03c833b067e2dd408480e30616004c19e861f0cce118c235860f087e0fa40dc911305ca376c74e8e9100b20da40d98147044741c428441b380820c2c0988f010d4237d471881b3221e02f401593548373140c2ed867e833b051c284414b8a06142426c9098822f01e406b830b08f6045c30b8611055e123c2278229033a1c543418301205e136427f805d1f22052c30a861701ce11841c192b8833b045c308807906160bdc0dc92b5033a054a0dcc117067e0abc03c8611089e08a430b848f01ae187c23e91ef05ca0c2c880866701ce11840f98539037213647c18f910f9106e6098918f062a19fc105805b102e17740f181b8822f035c03c847d23de0b9423d830b002615f420b90a3022e13fc0a5d1a702b1045e071861f00f20c2c009857d214613647c8847b0e2a40bc27e82fd1e1a0bfc8f7910108fa199c276813101ce117423081470296045c306838325a606fc11180930bce1e8c4e780591b86385c7108e271c5e01040b4825f07de40523d1ce2d1ada39dc7458e5d1c160d243e644178afa038c185801301ae01e48f79101067a15fc3d1841702a6141c17c84d91f063e4423e82e503da14e43e4c9cf0f4f386c71a857b1c59105e19e847b033a13fc84c860f0c7a19e406f84171eca11a23d1c07908f6039c02641b99c2e38846ab8e1b1c5206e40128fbe8aff109c21691188a732b745a58c77109a240a24ec50f0afd124e0ac803708e705643ec80772012141a11fc4cf047d0e2e03c81a506160e2c305861108e6199a1c5c07922a20e2c3028492871701e48a881a5061615f419683610bd23cc492040d78a72127415482a301ae1e8c8a586a9071612d45f845398a72167432a849d0552035c3d187a703c62a3c25a8a348f4f498c8f08701896a2c022c2c0fb1bb514e624e82a90f91127606b88130a722fc4380849d0b0a1e6625a8c0a8b0b4f5c935449d893a1e9c2c245399026035c2ce85390e021e6441884b524d62a6a418c59d158a188c935930926f11e6606b8539106a035c40985390e02167432a87990c462cd493447998b3a078c931930526f114e6287859d1026035c3cc853915551e6606b850f0b3a1e62409c0d701c61f2c40988310d52195c25a843518d6297c8f08f3b0a5a445a418c7cb01c6167441884b514ae20d625a8c6a9063143c32a8a5b18d6078c5c9937890271f2c3e4c7c915151f2e31f833b19391f2606b81e323c22bf23ccc1e30d391dae19d87148ecf078c3a9d2db0bfe1a72301c33b2351161661c8ade8a33194c32a8c58888f0c641a5423f886e3c4206bc0790616035c305861105620aa428c8667088e06942398bf30b0a069411f8c2c8b0b06941858127279d11ce19683610bba1a02223c5f30552185c223939d0f461e942c28c290a1e303421a847315c2401c53044738a1e2c2c616847316dd16165548ca91631111e03c848f24de1614614850f088e2a6421a850f1616148c60045bf810201da223cc650866111a2c2d26f186e2aa462b8b19188210dc2c2451980f20c2c80f856f0732166c15482b10c16180c28c81a5279e07b408a82f7024e214c1b08eb10bd21dac92084b5086a12fc24d87670ea6483c229838901ba22ca28cc6030ade0a8c3d185bf0a32302c991920f0eb21c3415982b503c6037444b45198616407c30185bf0f4615bc2cd82a90a3220c22dfc7a305522fa42df8c3518b22de45538b17099e078c9fd45bf8616407c2cd82a30b7d180e03c830b203e1e6403c830b203e0ac430193cf05ee464a301c2a90c22444c18582b10c0618440ce47a38562185c03c830b024e42bc25784d3278106760ce84ff0629180e00480ef256916fe9b881e32719146628c84b503c61954151917c8a3310d425a850f0caa16fc3d5838914fa1e8c528448f89aa42ba239c1e30c5e43549af93fb054a1c342478602847f303460088cf1616133c23940d7847e4f5c28c830b01ae1c04606939d185a1f2c60040d7a73a0c2c61b8c5b0e021e9406b8c408e030c2c09391c88a334f5c03c8701034a4e6c4098115024e3ac40f688350732214c3b58435096a069441a87c90a3250145d04519886a12d426785188f9310d425a87c88ed72fc45f3843710aa18b4545876b15f921565558b1b0c6a1daa429ceb117d20c5c4298a3103be38a43278e4090a72fdc607862d08662a3c3b58b00906b12047d24701a7ae0c2c40981271d621c046058bf118561f2c5ff47019026049c9eb88310e02) (q (ReplayFast.packedGroup 6 0x2c0254c7598ea06440c6886898eb22a40c589588aa315448998542979316945e44c738082010c16146b78b56406207fc2c301fe010435b4c7189aa12aa635c27d0411319e06e91c28cdf12ec88643818c4a16c433741698c2612ac2578381273103fe15f82c302d203fa632c40d07c5316e95085c70b21315e2d78a7098870c347ed4c418b56464261bc16f00ba02c47bd4c3583023ffa618c0a90a11302602f827501212f2628e8592973b17142c94b97a28e400a5c9c31326d12e4629086de971318b479286729703049c30b82fe96fb12e42bc4b798c22183c09390af061641ea5bac12716e70c2c17f47c787fe06d43e34b4b8b1a0f925a1ca7500f12cee2f08360966b03848ac4ab5854a2ad2598c0dd1af52c967d58f5c87234b8c1c88f0696230c248474aeda3f2150a253c6df0442129a36fc5a7212507fe0da86df03fd0a4613182908d93042c36448538b46214a24ec59d09392ba62ce93f495bf16748c44add830240c256dc30924352b6604b91f69597025483247c78a8e1f1c8d746c982ba1b22562cac5046f196411b8239193d2b163bd87ab0e423c7c604835085330a641498090958700f478180ea9573136c28340cd8d0209e40798301019a04ba55ac0d922c92abe2e6909e9553136482b4a9d86ba29a6139912694c70cd4199809094c3069c1b04a5f89aa141a52dc307251d295e0c684bb09e928d687d8327048a0d82518c06f25392706751846f1d2d266e63c8ca70982324a483c0a100ed240e18781a502b123ce25f850491e32e7c25c8ba491d316a498a48958a3e0e6a2e4c5c90b25215630e91fe887f0e4c21f846890a7170c2c9484d8b3e2db241ac05d00be0c0a418cbf30972305a1cdc5a90735205e38e85ec902739b46b28e1a8fb339c473d822f1ae1117e22f8c188de7018437947cb83020bfa3e2c7c51cde35ac1188e248f93060c0a847c58f8a08b41198d668f8b357c1178e1e8f4f00c402647a389722d82043c07d010e0a820a1c14307c91c76047871c8f2f00cc026475f9c6235c41198e7a8e3f022c7ba471d81060a8238dc025243111ce040808f08e51c1e00b90688de70dcc00e439b801a006c1cd46eb8b7a1c7438d46c9816e03fa354c29b04b11a6e17391d68ceb0b6482c82d482a71c1c159411d84f60812068c11d02a605c4068466b8c5e4302092ce8d1d4619b47524089888a049404485e9a73212ba044c4a909560f940928088831f063c3358c408243048425545dd8c461a6c7d441cd839a19c2155c2ab0c31176e0ec820e8b7f032c30c457f8af617b2249cb491f690aae15584928afb00e43ec457b8102020c2eb4539959e2b142608ab889270ab400e436986d249d2239c42f0bd9117e25c8bf481cb3ae400e80e508c911769fc88eb099e238a20bc8f30823130447443918e261f721c5c0dd23b50e0e15682d486d305d40a9432b9e7a4b8a194c1fd1e0d0c6e3218618859b28ec0fe8ca084470bac98e41b78c923ea437541b38b4e3b420cec3190f510536194832a828f0c44037829904a9035e9a98bf480db078c960401380f20c2c06b861f002606946398667028e01b419385e706c101b6036838b033a188c32587b70eb606cc354814d01c6297a0a6c62326fe05320d9c623036e192a0ceceb118562c34287937f0cea2b12036c38b00f20c2c0d2843d024e48fc03681b902a612fc15182af01ce4c1c111831303ea2a6c9f58c2a829b2ad411f8896828f01e406b861f0616004c63981a50716051c15490fb25520c9c9cd806d042a047c1b08281052e17a41148509001a11cc22e8a9903c61044379823c828f004c03c80d70c3e0c2c3338c73071606940a38509085a412409381b2828f0e2c03c847d029a185c151819d181a30b40a38a98833b0c2c03c81a508fa0e2c30f866722a2049c18d80e7033a0c4c54c81e305661c0c38793eb169632d463b8f39120505360368c0d185a2a6497481478f8a078c15987030eb63004467823f1615004e06b801306d2185c154838308ca118c07393d7028e0e741b981b90599051e06b801306d201e430b838308c6119432282a905ca0abc07382b102620eec1c8808907ca3a742148fa51d3e051c0a68f7107de37d46b88ddb221e0264364874b083d0e0e1b482a90c2e004c06b861f0616199c9eb838305990fa65aa8ae301f6228a0dbcec9036d0e0e03c830b024e450c91f848f010a13fc9c0939e86d3035c9eb801306d201b416683830ece2a5a1c1c64d0f6e3afc3dc87950f020c2c8aa81e31536188c8828a950c8232741898f3f151e133c54643698026035c3e5806d27ae0b3632687b90f021c149ed81b78caa143c8aa81e3151e2a3452984371e75038e0f181b68027035c00980e30c2e184415782a908ca039c88981f305ca273c71841b9824e12ba071c07901c6004c06b806d0366068c0dc8ed908d506e60368ee1036701e42828509010a109c275406d80f20c2c21e81270d42006c1c1401381c6035c03c830b08fa17cc0dc82a91852273c0098c9d0c1e190420887970fba30b48828c248027035c03c81b9055206cc1b482f9066e0c4c18580e308fa049c61489cf023e004c2bf841702b211cc249850700da12fc275840d206a1e9c5b78c2d07d2300416688ce87d3319431683e8882f01e406b847d03060c4c4e785f318522dbc1a6871f0e41) (ReplayFast.packedGroup 6 0xa443568737075e094c690820d04f10a4602b87fd1a460834645425b9e2634941648d331a5a3e54698825b1a42341c14842c98792154c1e482c90ab634d2164cf951a623cc41fa837f1a3201047898d25038a3c1c68e815d09e24052129c3f1077a094a12dc3d71e0e347412d8d2f07e2485c027804d075e34940408083001a003c39c8263040a1dc42a28cca852334b41648d2119aa151c68f91b10dba1bf414883471f86349a164c3d705921bf439b83af87e2013c7b5804d010234ac00683bd06ce08142a283ae85933c1c68e82910f6a0d1c6948d2705923f721e1c51d0a850dc61b883c286ff3ca460440b381660dfa794c00b1df634ca792c67d20153b5e8da8f0d0609346e33f860d0b2132e60b08ed6991734842ab913498133ca40814aa18a8e0eba2a9c0590aa509e679880431e0e34741eb8f6b1a5609e41de8d350ffa3b5a1bfc2731f3509e67838d1d04b634bc20680611e5209e469280ab1fde178469085471a6d09e62a282791f2e347c1068d21009e01340408f2484f33c1c68e8d1b1e72071414085451e0e347412d8d2f07e23cc40228cb903a209e47a98d2306fe34dc2a391351a410dfe040840d0bb216342bd837f0cee072c114827d8612096213cc40d00c20fc479880451e52024413e8d210a8e34dc81a82791a52348c1a48c8a84fb3ca4604827d1a4634dc02b822d15413d4e02b822d1ecd3cf6056804e8ab740a40078edf001e3e1c69283791a5e016469883ef1a663c1c68e809b1a36156c79ccf971a3d3cc604e8f30875b0ef41d64f319e0e3472794c07f009e0f5c6994f25801a08122dfc0c90b7d3b5e1f98ed69e4702ac0484f1182be098439e425b9e223c4c12d8d249e27485c699425b87de02740228059038a096c69a81611dad096e12d8d1b82ba056c68c90b91a35096e0e2804500b20fbc04e86ab0e7e1cf469983ef00b20f5c7cb8d1f0ab634b412d84ed1ed6013c695807f01060df41ed455ba05e15142ad939684b70fbc3a28f6b1a560ef420e41c584b6097412f82631a4634840e28d369e230ef4695803307760132783d2211a650f9613c840f0b1a0f9400d8a7504513b4e7db804a9d93088406f8d7d881a0dfa683c20d1a3e33567cb8d32999716ec2b983e48aa73ba4697454f8aa6153a1e1c3c30825331699990fd1ff932ee0488aaf200a415a653c5a115352b2e6538d7c911b3aec5a3441f86123b221d0c87511bd0e6e1cd80d901ba24b21cdc88d01c221720cbc01b03920e6c1d040fd8c360a6c17580fd19aa488468240fd9da6187c63c85eb0536186c07e82bb05c633141158f7319763b4c68181971996341c3a1419795961a9c3a581390042025430d82e30c3e0574085819709da1d0c24183c7077633fc1f8841e81fb03f4769829d05363dfc6838f018c360bac6824d078306198c7e98f0107a63dcc7708d070a0e32ec6818159027213c44be4f018c360baa07ecf730c360a6c1758ed30c3e08ac65d8ccb01fa31e466240f1807a03c2775c61b25cd1d0e30d87429dc3186c1758cc490b721f4070885a9da7002c14e80469d9f3f0420f4ecd8c3a187c1cc4ec99de605e417e4ec190de03744c7487f90fe27b64f68191031624324f6c9ed0312246243fc87f10f2063442d4eb78ed227ba74ec0ab00a13a2e055804e9cef12f45f74e7381c242a26a3c06100be01741828617095d32ce6a38cb29ce311ec7d24e6f81b20f9a736c05b00be40e26a4c47b08c9350e6a49082906b0c1c41a4cab897639ca363cd431955046e363811a9c8b017c02e833b1b5d390e02f805d1c7f0c1c1804e3d83be4aec7d44e378b56407a71ac30f21b538b62ce9372848f0c241238271060605e40484e238cba35aa70fc01d025a4bea70dc05f00c240b20f4c5ad072e07a2705c22106122b6c12b8deb814a3de26f4c4bb0ef5125e0548496958f1e048ef85ff0a6d06ee0da81bb056525764ae9169158d37262ff82b29b83049c9544dbd94e201e26c6cfb31eb91d9e2d08766932706942824733844243ea396cbb301c225c2303c7330e59172630386610b91117606e8992882f117420b88fa9b17190416e4d858c664eb22edcfb10bb536060ba816f255d2a7619692f724e63ccc1838a9c8b170bec251858a8f170a9431981fd1ffa152c3c58702953b2a7452d4d7f80de0962250c61f1da10dfe1bf84a107d535b6196835c9ad7077c3a94a69882a29a26b3c415081a1b523e5c17b0f950666278819881c7188c2d080e29acb187c3334d4b832640dc7994907898a4792016c02d120d32a601e846290a714844294ca79a96329c6544d598b861b526a5c1391951101620283b69a93471c8c04d41897a1dea69fcd3f026e04cc6a54d3f9a8204e46f54cab995634b265ac00f009532ce6998d85026a3642658cd7f026a362a655cd8d026a3602654cd49026634fa653c1371bd132960ef81d914b90b3e1048205059e3d82650c6270c8e3d647fe41c5838a3fe264fc48d025d32661ce801901d1324e1ec84a8991b002c6464c9182fe041a641c1830066320c056850908f60132646c0190739322e02b825d045a3da2641c1831905322672d82bd1d11320e01983cb00960f3c28447318e621a9a1e9c0ad07a525864d5886f0322258213ac949123207f44d54203838a09d41014c79805e03ba0d7c0a9035d31de083810500fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafc1408f4698cb195c16d8b570caa2f4441485ef0b8a168c8438313067e024470e8db6953b149463242db8caa195c196903705b613545e89087206e0b6c26a86570caa2f4426c84db065a390c18386112036089404881a71e390b6e32b82db0caa2f4481b8a9d0c22183433b8eff1892448a54ec65705b619548468bd085b740dc1968e43060e137426f8a9d1e3617142d1836105b617b254ed03709be137425f832d1c860c1c32d86550bde2f5c54e8be520fa3d5254ec32d1c862a7416f865511762f1457c810701f6193c667503d8cb619545eb8f85178940e65cf80e112d140de19683e50caa195c8098bd087cb472c302860f065a1a14183924907ca12a2282c4d50a0940d67f382b48f930c4c17c87c90699092e237824a8b7f16fc08147c786ce1f1a34cc5ef0bf21a627c6c30f1f1938ce1868f709c5f37e471984f11c5d40c67a280788edf03ec152876ea0570c2c8f840bd817a123408c5029854a4dda31cc6390ca1055e01e81569f8b169c85b90ba82ef10f406740c7818e441c0bb90269f830bec30c4dc9860e0cb497a8dc89cf344d491d4e259c42193c7124d8f99223bd49394d578cba49e26a7c33b210d04de6a78137026a363a6a7c1c50266353a02ec05d2501025e04b8d6f013e35a204bc097013239e2303c07d009508b61168d568ac700941de836704a6181c1c743ef8062158c0258081225e06f47e2427f8c4e09fa034c3ef083a3f040344445888a110c00e45638062011c040912f037a158a708c10b1c21409634084ea9d5f25dc4c289791aa245b2281c3f107ea0fbc757442387ea108a058c6830a0a02c42814dbb8826103c36f4db7885a17b26a6cd4d02b6058c6dd4d4d9a9a36da3eac30904421f52683cd0706092d2e2078b4a8497092c833905c80bf017c92647d180aa1f42810cba917de0e2460d501b865a406618382fca01f3f4c16e4a7d81be429a528ca7d111229447988928a0132fcc25e89848b3314941f08598a00f0cb41645005983e168454c45f38be62b542cf8cae9fff020c04681a89ff3171433f4fef8c56131479f4fe78e0a0fda146c26105193f7634187791e9312fc52b43f78eea1c840c883f71e913f6e7188e7b041a39821fbcb9309e9018e03183f69f7b103c1f14875869a3ef47d443a190ea0e8406c899491e7322c07088d491bb060c479445d91ba036422e48dd91ba03844394fd99d7e44aa7e8c59d18553f264c38dc517e9323664684689f87218c4a9819112e12ca68cf84a8856f451c15b410181920402238c437099e11c213fc6290c462ca2058c0b104fd0c8e0b683229ea718ac7a94d23855a348a7dfc62d27293ede18790b298db0fd46364c5b8b46316a044c017011128c61878a30802714ac0094fb1897a425a1fbc4bb20ed0eb61fb91e284970fc41d641ef849607ba769c0ab1da51ade14d86b6973b168c5ce46a98b561aa26acc5a31ab1033619e80cc98df195c637428d812e0a32044c00b011128d61868a34847f18b411f4fab8b42491a354c30d0d513e9618392429f3b137c812414981460522624c4a51891258e07480ed007a4392191c26d064509ee13d820890e321c40c5819112c521c643888ae9ebf3c247af44a18b5612827cdc713057d3e462658f789f0f172c9184f859f563af27bfc4dd20ad3dee2d5829b1d821aa27bcc18d1a853dd623e81030182032c2324c09861e43dc60440f781f203dc7bb4f718c3a47527b6c313265909fe204827e9ed31a142f183609ec312f406d929e9cff128c1674e75887a070e75581c28ffb0c343fe4d739cea35cc1178e7e9eb316742d08a729ea714542d8854a9e970c2c0938f4a9e730c2c80f4f3181f604320e7c227039d0b6616b82d904f6096a105c27b041537261968a6994d2472a1e1c5a5078535b60ef865e8f630c1c6b647318f1e36121c6c025071a1cc4033465f8f62197c3c2870d1b913ca62d081e30f021c146e4cdc90a693c4e02081108fc71f8c79f4f0786160562762cf1b05913b060f681f10b563f42713d01d2055370e70b8e27057a370a69bc1810cfa34dc20a812709d534de185815492af036406e89569a6b155c63546fb8c4a1bea534c35f06ba29a43404d319a62281a699c063045e204a1bdc37b076134c691189fe9a5f3b0407080d911b134b62e292308bef100c1f143f987f24442299c7ab0bee14ca695c30d0ab534a6061812e9a4f00d47624d2582de04ba086c0d9021a4f348ac4d1d83be347415c4095804a025409a90550231095e2d382210612095a691d2a921f60c9c063913505b934862e18b909a3f17dc7654cd5a62e33543138629163a188419d86809a3b457429b4cd599aa4c5a68ccf0d1b15341e8f982fc99ab189c31285cb18c1332e00c800f01d1322e06e80d913153206332835c989305ec9334c09861e42d23fec29b06b91dc631d8739a1720b5a37ec23b20360aca2a9c30b0aa51b7604d8f668bbb03ec2ee407780ee05422a9d0af0aa606e2356c2a518ce1ee475e455b8b5635922a9c7cb2601104e2d382210b2d0ebe640932518910dfe1858d6485ab185430682d484ff09fc89442c9861e0d82148c09d20a1096e7b08204838b096c69b81c51a5a0f2413cc413001e01320e2c25b1a6e3c4c69281c51f2a34c47988f071a3a0dfc68c815d00820fc469983d70f2e3e5c6958d1f077a) (ReplayFast.packedGroup 6 0x1eac3dc8f1f1ce5149e0a9867e873b0c2c86b8f4500250c5618a82af073a22f443180e1253e22d21cec527062b0c2c8b5831511662eb41ce86e8862b13545bc8f9d0629149e5d689691ec22e8221fc4d5265d0ffe93b91bc87fb13047c2439d896a2e8a1bbc56505b629e43d58783175248bc6988dec86d33ba42ae42db8b4229e215fc59d17550abe25e8968854318fc34183430629072e2e284d5062e072c809860f173a0be4638429583be09ae2868265854a4e3c73e420b8a624b6a0f9c5a10b3a2a1a0dccaa920e24b320b2c0a502a9054e8228a9d1739046e2d185211ab2359c76a83e3003644e2088c3091f89007e00f8653175d00f61858b810371007e01e8655003e2ee432d85fb178a4ddc45d401f803e18dc01e82a105b617ec2e285a31e72421c18b81930ad20c4c19d84bf0222046c5a9896b176a27d40c681df02a5046e4b4811b16a104460888bb28237196c2fc80e1057d044632d865917aa25c45798b8f0e5a4cc459a401f82220a8426a84bf0caa007c5f2803d17721ddc07080d3023640f2088c655003e2f9401e8bb90542196c2fc932f15f23aec3dc875108a2114c0b28bdb0b5204420b2c655264504469528110823725d40c191c4822303844ba401f803e147401e865b0caa17bc32981110b8a157c5ce8f1509063ba468b8d1107fe44d4678826b0a8e17045f08bc3176e1e7c32387370f722a843a883671e09044600f851d0221007e01e82650906007c06983991a1e0a545dd857717b9007e132803d055e120c6648cb71e8a29d400f871505da214a00fc5c51a2e410c15084df09ba00f432a8653205e34441ff81f3001a007c08d904519ee2e7425282670c2a0e641828cd10b7a343c19d820b01721e741b391fd19e1046e1ff80450cae089417982ed01223344685809300aa059405c826d023601ea0f9c03d061648942e28d17196e0da430a860d0a4e40cc84381f31a1e0cec1058ce319e2077c3e343698b8a345c1ff8045007a0c2c9129043173a089c11282f305da0e640f9809119a2342c6878ce3012601540b280b904da00a41b381d71eed0abe15085c50d0a19fc307860509560bbc7a24265854204440e5c4d50c2618342548589062d044615084d50b8a168c3428b9d062e0bb4951403d8542044421e803d006611a2088c2a1007a195413281cb02222f9431b87128223072c32a88bb05b62d74150803d0cb6196484886bf0e2618fc5bc8af9178a25d407d81890221072e32a88bb054200f416d82af0f9218dc0e580d912ea0c2c0938369247d0abe150803d219a11f43e44265854210f401e8469219a450c30f82db0cae0abc1bb85a50a3a10fc95c86191eca18fc31b848b09da13546388667214e3e7485c82f305de0f7c1728bc919ea340467d8ccd1a12175402b8265008a05b439183fd0122024c2db43778542187c21e803d08d243341ce837306ee429c25784d5091618dc7e09044856329944448a51031224a2157c63d0a42174430c82af05624ae4379859905f612ba413cf4114ae0c4c25f9012904b12fc53e47c98caa2f6c5f2861f0cb6196453a8c39150d1c4e21e84692286187c21f8397233a4ae400e8619025a05a201ec2a1007a02c431b80d305b622cc5a8865b0bf60ad438283f71749072e16d865b0caa17ec5ae88bb206a2f5a058c63708fa02c201ec0d3054210f416d865b0cb22094774803d09aa31c499790b905ca34046848ccd08de0f9c5e3403d904a0a848a1843d0c3e122c231803d06e64ae4389830b024e48fc0e593068e270a848a1843d0916118c01e882506e64ae430f82db0caa06b466c8fc30f92422c28e86190c7e3ebc667871307d12096150843d214e06e425784d5025a122c4b147c990e22f5a3bbc65b0caa19641f38be483974bec181867b039502c626a915301620c5a391cd09214e11bc7748d008e2706340c488b689ef17445c8431789aa19fa15fc4531e86295a150c6570caa2f442d182bf05422f2c16d8b570cb61c4c3918777104a0a042f68419062e0c4c1a484f720250c5e38987230cae19545e885a3057e0a845e582db16ae0d340c6896f06fe0c5c79984831a150c5e32b865517a2168c1bf8bb1057e1c4c3918825050217b420c82a117960b6c5ab865b0bde0cf419f831717a61a6478580d3097e19fc68d860d1efa164c05387c8862f195c19d8af1067a19545e885a306fe2ec42b48565179a27e41048bcf07320c5c0fe8cea8e27195c15f85fb0bde1eec389864917a63ccc2b28313067627e45e78f3515e1209632b865517a2168c15f82a117960b6c5ab834b06a20c4c0c69087202625bc308860d16e6174e6248590857f195c32a85c517a10a8632b865517a2171415f860d0c22195c32a8bd10542022c047833d044a445400c8d0685430a8432b88290ba61a1426d809101260afc31e83b70caa2f443068bcf0c7e2bc430284ed05b62d5c41388250b4647fc5ce90711b6e25bc75a912713f207f46798ced19a633a467783ff030a09b480a45d38542195c32a8bd1057e0b6c5ab863717a620a42f78313067e024421685a31c3a17b2150c6570caa2f4415f860d0dbe0b6c04182a118b50afe32b865517a2319415f84d90ba5319619e85d50d010afe32b8c6517a60b6c5ab865517a220a42fd85ef0b8a168c843856513f20c4c19d833f179e2bc404881fd1b6e)) (q (ReplayFast.packedGroup 6 0x1c8e33e872289f713ec6084bb1994629ba5d7cb0309722bf25cfc2e706b92e4e4a084bb16052e464c384bd17e92e3e5b084bd12a92e2650284bb12212e0625e897e96bf194c5af4b4d8ca619545a64b5f8caa26f25aecafd097a25025adc9ff097a24425acc18d1f8d2d5e14d85d096ab12f40708458954318345504b5394f2167c5d545b9833a0c642dc81f495f3135457c4b29a016141a57cc2f70d052bde25b8c068afb3c9c2be89028b7316e436e4af583b2478236ecebb0f861ca40ce840125f2111c0b086dc95e718a415280dd22c92bc68ac866b02164be2571c59f13052a8630984d516520c5a54ec3111ee1173e14c81a7061a0d8201bc037007605621a0c3410b9e46a2542c4450951147e154910485b32e6425f8c928183183430a86130c3a0b640608103011605f428f4a83811a10549874697a1721a5a28fc51f040a0b5247bc9610312063447b4a7fa732037a530c4cb14ad294631f8cad1e1a0c123b7c63f06861dba4fdc5af235127e652b8b931e81094689a912f04a127de30984a892eb3c344ba49f5897228124b8c2a9064e01e44b8499380fe4e9a4bad2a90256409a4b9c30d1ef525c695490fb25be34624b7c61f087a18624b6d2cb1fed243e212842b01210cde19b833901211ce6154873891e30aa491d87398e723b5a15fc2bf174d22f665484649177188c25984c51e15070e21e81c2916f461c20a923087fb12cc1fe430585520cec99782dd09b642e40818305002e46da451c4bd252521c625e84b51341093e2678437096a093c75e482385520c2c6e3833b0e9b42e416e46d5867640aa0e1c61f03851a5e0608cb2856f10cc07082b708a519be0c685d989963e122c1c6551481129e18484a6855f0abc5cf455d854a3cba27bc30d1e89131e6488dda87ef02c45d7436981f62e2218ac4c51a850b960d282c885af06948a88c0913250b3e1b486d481630c5417280b1060e0cb479985d91ac902c61728637062a113c058833b265e1c5484383f7098e05fc154833b0c6e187c411843d0d5e3c5c08182dd059e0b5a0bfc2a902fe05ec76b82dc898f0aa419d86370c3e11f426d8edd1eea0b7473f8ed687ef464c1bf41f3a5be0b72058c2e50c6e0c540f9861f14ea39d405888631f3a041c34b82b107ee168417081ad098e007c4fd855d121d07ce33782e50c6e0c540f6911308fa363c43184f70d2e0ac40f983f7035a0b842c184c783b637e47e1818d098d13de2d184f68d2f2bd445c897317aa1f1c5e0466f862a174e30f8a7487ef2b8c1fb89528b07007c4fd89f913ee21fc48784c10cdd15760c6855c87ef2d545ac87c711450fa619683070c7e461c1fb923087cb17142d190872026184430685d305fd0b965d682e5062a187c183832d0e9a0f9443183e90c7e461c91892a907ef162c87d43e985ca0c5418383e9065a1c543a683e507ee218c3c1801f0f561eec7ae85830d2d0fde17283150e9a0f94431830707d20fda1f2c32d1c860c1c30f866707ca3d147d288710b823e84067c0cf025e34a46464871865a0c1c26d8d810d0a416c1b0474d862a34ac1724697803e363457b4583803e160c54245778c3e46421fbc97317aa12ec73788b887d3166c6b2831485cb22cc2bb81310d2e06b41f48bdd16be2f640c484bb17b22d7c00f848b1c1e0b9431f833b07ee421c2ce8be487d31a5c2bb81310f0615dc0988697035a1d345ac818b07d11d362bb818902621a5c0d683150916383c172863f06764cbc84384bf116e1d34438830903e522de5ea8f8517810fa65ac848b16aa3e141fe84bf16ae4cbc7ce83e88e9b21c42cd8d648d2f15dc18a8697096e1d3445a8bd28e9b0c5430f8a750aee1a5c25b88b5179a29fc66a874c916b072c444c4d514f91a5e18a85770c3e1a5c53a8bad11122d5453286270e9b078c3a6488985b621c600f81890ef61f4c3dc83131d7a3d7438a8bc28d2f0c542bb861f003e2d6c5ee8bc10312189c75e8fb50d2e1ee438280d9057229d411a8a8290c7187c250830b206120a62458e0e8f930c4c8d1457792d20c5430f85768f8f062c798479d8efe1e4c57443e987d2041c6df44c7916e2efc5798189098d1e0e4b484bb17491dde0d0819b1dca017c0938e3e8edf136c3414737870a3d5c79d43f78ef60fda396c6350edd1c8e26d85c114c22aba042c32d1c860c1c5cd819b18860212389c4dd0d09170614f85c0863b0a7c14b819f155e0c7404845fb87ca18fc95491871a46136c09745f98bc61a122eac7150ae117461968e4305923edc2e8819b16f22abc34045d1865a390c1648fb703362abc2cc91670d0a18342038c5b1b79170678d8aaf0639166619685992395052e4c9814b09b640021f2c4d507c9157633793bb19550c5618a8b9e89ef18dc22785c52086142c8438193067e15721bbc56517510c5618a84f7174e23c400f8377003e142c15f8d6d13e5157627180830e3a32ea293c5c50442149a285c5c50dbe088430a860d208a3bcc624867e89ef0c544788ba7174213dc1858309175a25a416d855c89ef23c400f8433175a45b475e82bf05b61edc2e2822109ee1b7c6568ba915de142c9c745b78c7e0cec997902b0b334d1c3404315862a038425e8ba711662e841ff858983be27ca18acba7062a1624157896d10c603741ff81df121d162630d8577873a2e9a2aec01f0ef6) (ReplayFast.packedGroup 6 0x16a42a147ed87122a2a3ecc5410ae11dc600c839e8e87298c7b44737840634d45e447019cd2399c1de8e6a80c3164c2ca8061203915660d38aae86f715641bd424b8fb2376c7518d711d2e3a7c1258e908ddb40bc89281928d3b275c07d8a108d331b84109468f978a25da345c92b096e2a3a01ec65d1f8e0a1401e45e9887a07741b984ae8b7312dc4be45b3923212dc51545858c4e4b72299c4bd129512763808afc8923493c581448f9272038455344759946247a239c6490f721eec3c0853288af17f422b446d8b3e4982220c5150b62361221dc5ab22c50dfe7368ff31afe02421b7c65d17750dae3328aec867f31f425b89a885d32aac6518a1c85a326244c783a912d50b0e3458618856319542d942678caa4c6a0eec43d0bd248320ebc59f1115001e0038b09000e23340eb80070ee1075e85f81d70c52191c3dc8705000e004c5208ca315a5075e47486290c8e1ee438281d5000e128462680bb1431067638280bb83be4d7201ec13b03b2090a003c0071136067400380bb007a275432687c10d7a035449281d3831206d606c8112833b00f405d8007127e274c52780d903b2179201ec0bb000e00f206ac64d017f1efc37180be807b42fc01e40bf850a0764109403d807a19343dc87bf0f021b8c05f8ca523d22974068c285042502fe4ee8767137d00f64e9803d15d502ee474800713aa2c1401ec50f0b3a077c34e402b809e469c8c693e6800f02ec003803d005623a405f86290c8e1efc3c887b90e0a1edc2af80d119460ac406a915b1115035649b80d5125d0346382855f10f619548ad81b5123a14549c7819d122a10dc49188b5122d00ae47486290c8e1ee4382802b01a1035628a80d4836b456c0ea891281ff4aac4ab88a681ab07f41d4854c8057328c01540bf8abe03540da81ad0c8a0ba441486290c8e1ee4382935d03a6077415287b70e1e1efc3c8865511ee075c28a81fd271e153416180bf06de11b43f680fe83af0a9447b8fa3257d06d60d6864505d221fc41440d58c8a0ba431486470f721c14322848b08ea161445240d190f2456c48640c5a45a31ac2f640bba17e001a044d22d041231ac239403d8ad6001a013c1d123c1001e31486470f721c14003802724fa18a432387b90e0a4d742e9921d22b6224c6518880804f009c003864505d202ec03c86290c8e1ee4382915901a60a943db870f0caa43147da8bb30882022416081050626376c1858f4b018a049c01e925d09fe494205dc64504ce0f5c2444027800e075c31486470f6e1c3c3dc8705054a12840138ffd1562224c9ee914d0cd60b0c1898ad703fa1c54568402783ae001c25080790c52191c3dc870522b24d743db864505d2201c4408a23004e03540da82d107520342003c0070e6e18a432387b90e0a1e048f481df017621f48ad8912800f075c39b86290c8e1ee43c091e915be1e54865850f0b3a1edc38787050caa0a947da81df26be3cec05d800718e616e42188437143a284c24789f483af18a432387b90e0a075c19f8b8b11590cfe31486470f721c140eb878123d21cdc0ef915912ae21e210bc59d24bd075e31486470f721e0438281d7042d099e3a190d6842f085c5d889ee842f1da48f441d78b5618a410b88ad06fe075a10bc6470f721e048f481df13cd075e4548b7e81b7036c25e86991a8102ee2ce8ebb0f6e195431482a5067e3ed2015d159110e036449340078056432c28786550c520a948ac81d71e7631cc1b580bb000e1a3c376843b092212748378267042d2e2e8ad895e96ef0e2422a48b9897a21922c2cc770b0901de08391071f5e01fc0b8807691531ab45bb45b38b3e37a223ac8a922b625621d5c5150b660eac2a442d18f6e1c3c0098475054a0b4445c83192299034628a86550f721c143db830b22b24e3c5c580d3086e4ee4068812701f623b223ac73717f5009e01391e081a31edc3ad87b90e0a11d42188f571eca375c0828107019203425c5c7b90e0a1edc7ab938e804f009c8f64af9978625ea42fc85f127d1dc655a898282532be4986927b17150046008812882ff0ce40bf4423813e108a238c62d08e106f62f78bd4832f06f40cb4199813a0662345c6110d15022600c808885a302c45ef410185a2040207bc04101ed162e17c858a85bf0b7c3b841ff808607fa5cdc30f17350d3e25d834e848f016c12340cd811603325eac6591a3d2ad63148ab497a30a046994bcf81363c42148c1610521065e0068196979b351c70f4bcb8b4e382a0ccc1610331230e2d088c281ab0a94387854501f64534013866b06261c5442b4027804e1c3c1528c730caa03525e3c16f20d52be64af886d032226a242fc9490322217a39bc64d0f721c143c086550a1e1cdc56f46dba4c21a6499e44cd899a3042345c61715f231c228bc389118111065828bfb01f6232219fc50f1b2e112c348433d896612ec4d04201867e0cf488c40c5824e47149e78017018a1a820dac47b0882161206ac0d50e1e03ec8a682c3036a09a410086db0d16145c21c869093eb27d44ff419d8b620672220c1051f5e11042324af795ee25fa5ddcd5117762f1625b8be8978712cc4be4bc19cee26025dfc983097a2fc25ddc65b1d5d2ede59b84bb12952ed648088a1063222b25a0c6290c4a2d02094c3090032002c99592fb043604a40484bb39f3e2fb25c0cb8117d9))) (q (q (ReplayFast.packedGroup 6 0x1b6e30f84f6865f11ec14d8ada85cb241c9b688ba84ef1adc14d830d0db60b941898277065e07d41bf84bf084e490236dc1a50c8a1a6a23dc01d08f61b6c1f087671ad62742374c1bd11223ed236dc47b003a1b6c071861f13860c1c3798d6a8db711ec00e80e30e86388c6b5801d123a1ba4445468f923a38f4070892a88f70074610868f003a11ec3208737003a1ef430f830f1e8a1b6a39bca930c823ea43dc87650e0a188c32987370e723ed45038af71ffa0a8c4b790fb255204b429089748e73190432e93d709ca14846ac83d91ffa1804151896f25523bdc60347378e72281a36dd0fb2552048c524447b8d1e0074549882908f6213439b886288f71a3c00e8a9310523ea43dc87050c46194c42688a90db63ed423d8a0715ee07644dc48a989ca25fc0ec82b910ab0364464484d803a1b62414c01d140e1ce43dec7bd24d637045d947bd8cba247437488c88e733ea43dc87050c46194c5c08fb5123a25fc0ec92c68e6f069473846d98c8a15c2347c01d0db21a3c39c87368d1f007436c879d003a1a3c36cca070db22d1c57a8ad68f3b1d9c54d474d954624d459a8a5c8e87281c39cc0e313851cde4e8876714891bce7a293d68d1f3ea43dc87050d1d1b6e88e877a8db33ea43dc87051526328c582468f8bd235aa32dc30f173d190e09392a51e1e12fc30581f506262dca2fcc6d90f7917a605d8aec8aff390c1af819f1e3515668cc81e3073513965718a06895b23e44454445980e1684547431f86160c7a1e6c30b195900762af801c87071bcc54240db9de2017a06bc63f1a9d007685f801c81830aa43a682fe80d30264034401d803a0e0c06d86450ad6111406b848b087a433487288bd077e03a200ec64d0f861ca43e0877907060074060863f05a21914222833f0b3e0f341758380879b0e541e6892a888b03041c1801d05a219141a0863f06760c14175873881af4ef4326926101ae1ee21e6c9f926810cfe3e187290f821de460a8b6d13f2260a060c0db0b520b4400e86451aca03041c185a90ad60cfa060c2eb01810efe09685e8872b213453340d781ae2be21c1c0db07860e5c1ca804c870318fc184833b1cf232b21b7c43f06dd0dd60c3898281b7036c184861d23aa036e1b5864501b63e9c243838324c203b432a88db1991036e1b5801d0c8a0e0c06d865b177e2f041b7864d087e1ee43df87b717221e543c88ebf055216c47a98b9907021ea40fb83d9097e0c4c34784ad0c1e1d3206dc36b07060074935926106ea193432a843f0f7226f462c80db12090e0e32e93510dd2061c43243758db6498432b865525624cf21b5c56b0f2e0f0a063cf0d018e362a060c82901820daa169c3831fa60b4a19fc3cb0afd00762d4885500390ca62138742863707646518b9324c50bee2e08ab909b617e200ec01d05a316a430e9190839f067c2ac40d7a77a22a43bd405181b2222a00ec0070786007401ccbcb0072095a00ec55f00a2001c1e181cf112a15ac7818e1b0c3a3d14019801d0de6111417984ae80a3001c1e1864505c6073c2b58ac3067e3c0c28e861d00a20dd4151832901ae0c6a028c0070a3a073c1e184e50b8e46ac816864505c615ac561833f1692191c3dc87511e0645fc1c2861d0cba0dd417d805101522b2c4b483bf05a22624228433fa2fe1cdc2e284e503960f3419f44938c8625ba0e7c00707860e5c1c98e1b2572073a18dc49324d6195c60741cf8c8a001c3ce83c3072e147470d861d039e3ae418d479d800e0f0c8bf85a50a3a15ac46687370c8a0b8c5ce85c509ca072c6b282f309161e721e6c3cd090507ce0f991b4839f1cdc0e743758c860dd25aed135276115fe830857f00a11a3e7d487b71d7e188c935868f177e2f049a284a8922b10cc48a44e59e2a169427285ed0e3a46aa272c5df09ca3c52576c5a114a52b8e2d089c286533ea493587b717822d6c5ae8b8f0e1e0ca256fc06f25c12ac66db809084ab3dcc12a4aab8cca17b4214857084ab3bf412a496195c624aa203c409080e1a12389cf1b20b61c4a167c5c50c7a159c29082ce8f3b06b47308e0f1ae23a9474b8df5026a151c4b04687847a1a1c99945958f3a47a20dcc5ab0cf619f40dc452784421654293441f883e04ba527c4b915150dfe2d5837e90bf217c5024a238b4644da4e9c985096e30324c4c9d3131210dc4c541719dea041c0b88c4293a710d42198996921f0ccc19a890f14e121fe88e926090bf12cc50141c9840e080c0e48b9c867f06b46b88e611b52383c43f813910be07f44b0433d867a0cfa49dc93b09762b3216cc2d90f35071669f8cb1038916563068b9c80eb01d469385088a4b164c2ca852507c500d65e5803504ad1a3e7da8d510d1d0dd61ba920287c3329c610401d803a0f8471349af8b4224aa448c5f11dd904fe0c4813e90bb224425d885c91ef168454848b191ee22c40c889ae8af715ec6db498fa67e30a24b5c6530cae32524b2c5a114cd22c645888f712c9255e045822912ad0d1617e834512af0bf40bc8302919b43847ef859090e72334439492fa14e105a221c12708860f84257462f8c5e19c47cd87dc924f194c9d0491d97da168454542db85b62e9a47cc5a1119123de0c581891719233647c818d116122d66018aff06322d8a454c4b7114f12ec60248a598aa42b2443c16b1bed21e69d784aa9053) (ReplayFast.packedGroup 6 0x168c05288531ab2170c0f681ef061a0a6c538821d12e636dc7be800f033e17dc621866709ae0be496c40a5806a07443a9803503a2478401a81d1160e2bb47ae86db0f72162c6f3406388d200ec028c76101d100d6051801d006a2da44bf80511822063488e82e500c630845fd8f85234212fc7b6406385ca028c00e803516d225fc0288c11223a188c935933b0b360aa40318a93050a281a028c035003a02945c08af702de095c01a801d014a2e0457b816f014619143118fa90f6e3afc02882c3183901460b780a5003a00d40518b6912fe3ea43e187290f721bc40288a93007a281a0b7c035003a029457b80a316d2001c58281d317f5029600e803512fe0b94052885507cd029600e803512fe029419f861f042d02962cd801d006a0294610897f067e3594184816e867f061c5f642e5803a00d4167c97f160a2ad446440a58146007401a8b6912fe0b3c582926b1f521ee43828bfb11462fb430f8217014a2a4c17282b903b21392172c01d10a90b3e44288c8858720943cd8f3f18360c4c32082eb11e1095e610863f0585074e0e981cb1841074e00e8035054a0c642ee88c882df19a41724051855214c201cc95526b22d8201ac16f00a200d46b58039171235ac23983e7070a034c86493bd04ad00e60288767006a05bc01c857f152212ec23983e7070a034c86482ce806b00d41548051014600742cd859d067e4f5c60a8b6d1306074c031c18d0612188c7d4887526761ee418982810d9646d412c811500c50cfe0b785a10cba00d40518051003a00e4172857f12ca23dc0c685d91519095e7da86271401074e615863f17fe0cfc75e405182de187c01a80a3003a014412b82170ece074c31f82c3277a498453a868a83a72dc44c38c0311a23af43e086bd03a5095e028816f006a095c01c87670f3a18fc16182cf951a189c2c14257806a007401c82e480a305bc30f801d00a2085c3b385d324d6388c4e1421794ea4f5a028cfa90f821af40b780a3042e00e412b8767111601440c4811284af1d9c5334217807215fa0b7c16f1f4e095c10b83e11305095e01a825701ae3f2212bc16f1f4e0b3a0b7c0350c8a05bc12b836f1721095e0b78257006a19142698987130610fc32a859d1d5d134e2698d6b07ce03844ff44d38b3a0f865f888a317fd05be12b83e10cba05ba1f0cfa90f721d44382926b0b3a2fc41f1898284af00d412b87670a26029615480a484af00d400e82cf05520294172857f0ece0f9c0708a8a814b095c5e590bb16222b6c052800b02f204bc6dd84d307be27da172c0d707c10b3e01a80a3003a188c9358fa90b421f0c39482a9059e0b94298868f09c914c65888f5115b50f8e07082b90a6242f2172cb6101c238f44f342cf814625544958b1115b60c4c70e42c38c3e10f455082c2806b16e41f180a30c8a0b8c00381df1ad60b9401c80350b163652101c5a310a6080c16745b993aa18a40518911000e19243dc87050ece2cd44e1803913fd162e4a080e115f911ce23985f10bde44fa2c1c7670d162534547457f8ece24aa297c8b91181145e28b88b28a272a2c25e892a88c7119445e8c9908c50ffe06e83fe875718c41d5447b896616e220ac4150eed046e2e1811a85e70bcc2c5407d80fa173a216c08315050fa604e8cb8846f197411b433387d24aa2194c63f10450ade25e82b6829745440a54247826223ca04ac15b01290296052824686371fb48cb412b873616848cc40a3814604ac18d8085916e48c46968085230d0c6e00e80a30256191418d85ab05364504518865b066a0ccc5578cbb121e18f42b8431b82560c6c194807887cb35ac3b389c286530c6c051812b065a0c3c1f2431b814604ac8a8831b066248c445b876f17350c6e00e80a30256191418d9151061e1c8c194431ba2a20c6c19a81a5061e0ca426c841f85ce14ba194d151034a0c3c920842d06510c6e38a831a87c7077c8f0412b814604ac13bc6b704ee1aa2197d141065e073c34d432fa2820a6c2d58a711b6e109c2148a630ba909de196821b1886360483585cd080e29c2095c2770256028c00e8307065a0f949eb8d6b17121d9c4e3918313990c6e34284d909b63c6c5558b9e85cb17a42898aec8257028c00e82770256461c918863f0c8a0c1c87d92a90b16187c0769199090e331a095c01d04ee028c1968307223a19141f2871527ae3e945a0831b02560b942c1887e86372d049f48fb48257187c1968e43060e04ac6b2871305ce3202172c6470f721c1418d874c84ef19140518307065a1c5472185fb04ee170404682e70afd09de17387b08293052450740a3865e028c507801d184205267e88d6a8147052423d80a30b5609dc14d8fa90f6e3afc3dc87810c46190c4318adb07c60b9460587e114050f8e3c083e3118e3eb460243e3988e1f8450a4149814611ec2d5827705363ea43db8ebf003a190c431814905ca301a0a4c623188a31f47d688f4807308845e58039006a002c00790c90292185420f90ba8293104c6dd83e28147052423d86450d6e1aa405182e704361cda051d1d70ffa3bbc05191848e6f0c9c9548c431dde2f1a379c59d141602ec584414988f61adc0a486a882df35ac5ad926a82930a6c2d5864504361bcc17383272552310c0a4816f20d6002c950812f14ea134c30484a88de7475c3fe819f20d60c4c2138c570f51)) (q (ReplayFast.packedGroup 6 0x380472a8d631b9e116c131804102ba3e220adc0ad1cbe024c72d80ab014202a402283f1077a39546b18e011cb2014c22d8f8f04323994131815b0d5508660558e55008a02b472f83f1015238040508d6300a6116c34f8bcf1cae1a9c3a5872b01260fac73182191cba0eb424684e709da3b8a10cc0ab1caa02a470080a11ac6014c5e78e5719ce0dcc17a8e530432115a1f5c0ab1caa02846b180ad1cbe02a4700845b0d4e1d2c1f8809309e2108217ac58d05ea35f42a791ac8433008c3738053015a397c041825d04323e2c14885731be6398c25283ea88b72b6422bcf971c2d030e09881351be6030c90443038a5602c20adc15b02ba0c066f990b91b9d0a4e9d2922e843718fc8079272804f086c4fa81d90436009c22d89f5117e3e9c32e8293175e0c2c154812720560c0c18982150b9d0a4e10d802708b627d414288bf1f4e197465190230e120c4c37a830b024e2fe41804027804e3e9c1878293203e20c2149c5a3043608ac03c8fa68437086c1498fa721b220c4013c8bf1f4e37040148baf09f6009c00e421b9f4e115c1498831117e15dc36a902b08be0c4c0fa84bf215e086c92b4577917e115c41882931f4e001c088c1270221116e3d18b6688af0a4c86c8fa6881b1b94109440b85ce116a201c91301b221f21e6d10b00be4092194c33b0c7e0f3419490871e19086e764925280230044048812f043638fa1f6c75708ad0f8606e8d5721b90f7e2b5855f0d1a0ebe5a98fb2864728340ec8a98853f0eec1db4227801a4132112cadd1a6d047e24684e0823b01e4046c73305a207b4051808d21f608949548307064e168c14f858d055234b4113811d0e660b440f682df0d8e0c8c08f8d6501da11746cd432399be199a16ac5ed186e0d8208fc5730576068408f4227906a0c1c3e591b31e362ac20d0c26d08023f8c33686ea823f3394333408d823a0a7c9548083011a0f7c823812e823b43ec14f858d0b1e1ccc16881ed1a5a168c1128227042a0aa441a92a9064e0c1c16f8573068e0aec6e0811f0aee06841f68c5b081610342018281014649044b586c7075e0b541f0811d1ca239341918dfe87c337ec71d8e39064713c456683e119350476136811d0f421c5c190832302be37f208ec26d0b7a16ec33685451c9204742a38e1885ab44b466d919083433b140d08090853f0c1c87d82270552356408e8327053e183434d82d4853f168c2c88307064e0a7c19383070b8e43ec11292a900ba2cea14fc29f01520d82363c9cf1486076456a438b83220e2a35bc1fd0bb7328c14285da8d431c143a886a087c712f41f1469b860e1a6a350c2b50c024b9234dc2a916ba0302303c0090c0d1a3e0548ed88d1b19247d4862517c51a1e69c82bd1ac5190e9e384aa8287050c2fdc5c50a3a0f2e2b585a90bf6150c1e590610bd917ee7c08edb0bd9050e30e80df081a29d40a1415982b205540618c788be31da475b81d914dd17be2b7918c87a30f443cb45e9894217741f2c52b27ae0f922f1c029000d177630f85d986163d122ebcc8f166607f451945d58dde2ba2209d0bb0c2a104a2b1c1e3207d094e2b480b083b7094c39a8f8f20ba076c2b14047820a041c005807f008d174e0b9817524e5174663a88e28b9f0a1434345c18bc6352a2dcc00b0ee1139627289ee8b67276c07d8a208b07013c0568c308aff255c09786a08a7b35d472382331d010ede1db83b5010632d229dd02f224a19fa275c3b51d2d0ab61568f20880b369c6d183bd1b49071620283b7224a205a09bc1c50d8e0ef409b8def026e35146c1411da26a047417e445b8a760d7a0cfc4c5033d07a630981e91d710aae31f861d0a7a0aaa1cbc71f0e3a13aa0cbc5a90aa2065c10243938c7648da155c39708b60e4c15543818ed60e022aeca3b0976248229dcff106b914460f1940089cb27a41c489e488f7194c990442d83c6077c43b42df85520c9c16f92a8884b19941b2415781ce055c23442c18b420b02197c2a916210b060f18eec8527293c5484217884e10b42f641fb85520cec58841f998020ea46124167887a21e20b1caf908f6229a0a6c63f067623c20a5c08b011a175a0a4c149110e36e20a4c16302ce377205bc0b70526052a0a3c01b254d02de0d2900680530294322852b005211cc14d832f0ba100a6052864509a60a6c0a380a30cb6074418981490c463ea43d481f50f721edc20087810e0a1c3c8f48a0b16121bcc152933925e24e4c765853b18e60b040fd81f9005202dc28885bb0f3e20dc34641478a56029418784d308760a6c32280a30cb6085c0a38571084a171c0a64425861e10ec53884250299051e2d58221028d134e295847383da028a099c4c50266126a1f0c5a103c63b1a1a2c22106890dbe4778c6918c50cfe0ef891e85cb16cc25d92d485870b0c25984b712650b0e55d84bb126104ce09990ce84af4c243a940a58a5602920cfc4cb132d05be87a8fd90efd02960b780a5006a07448f0803503a21d4c2cd8767000e2c0c4a08ae514a6067c37d8f5d05461f0c110834e82df074c0b7421790a608840f641d38c52157401a416f814a00d45c9894103a237143748afd1a562bb2052c0a5006a07448f080070b4600d40e8875315da05bc0cfcd21160d05be01a81d11eba1ee43828309057235942c540a5814a00d40e887530b3a478458440a5806a) (q (ReplayFast.packedGroup 6 0xe5c85f89d30abe283461281950202052c2f684fd1d0a2dbc142892715c104067f48feb0bd903160ad85a90abe0b440c28397018a05ac2f640c582b60614805801d05a2001c06284271fd6022c0bd9085020106160ad82d1000e157c00e8645018a16a426c84db044a0d04048912f030a46b411785ec830b1c1c111416b82963fa204ec09d018b15ac303409d84c605ac11782d10ad216a412e855f184a15ac0ad93c502ba40bc1478509013a151c0008551018a09bc1558196813b16bc2d4855f184a05740ad861d09da3a547048e930a062dbc8ff8059013a30a441c89850b6a061480a428f82d60b44474839684c70b44825425d8bd605aa117c56b1db600720b5c5af0b5205aa112c4db068241c210ccb15142e328c5524201971e144c7e38b5a82bb05742b58496835342fc2b582af07be2eb20ccc62b20750656315863118f505760ca815d217e23a4820419582ba0d6486d415d85a216a40ae816b9f2a17b20aec5a90c3a47fc054855f02ba16a40d484db02e61a0c3068ed90a8505760ad85a9217e15ec0a581a882b7056c018836a82b715ac0264135952e16c454a4119984a289c1d489fc82030cdc6d740eb994a26fc0f189dc818737c452281d915ad02f64dd89b712a238b44904065885a019205cd21d12ba06342f840b58b56049c53a8dc716f2182c07e8f7f254a2dd41008f8315be17b2050d1a702b1026e0c691a10c9a0c4c7ee87c0813307f400040958f8a2a62035c5e7203d01a619d80c080cf441c648864280cb224c0ec888080831ed45e786f880430fc41de80208047026c7fd402181323b3c03340058776013a000c001009e0f5c73040038d72044a000c37100ca398c0548e01015a397c27883f30082024c029841d0e8e1d143a48f8f0dae000c0cc80670002008c1488e171dfa3954141806a800700846ce80a91c02000c03f8131026a0012010c0ad1cbe019473180a91c0213c41f980410126008409c8dcd00cd000e2468371000601a409880a9012a3802034c2190142358c0568e5f00ca398c1f980030082024c278816100d2395c0808dcf016a396405c84d10eda1ad43648d9d0186398205cc0651cc6020c23782f51cb502d66e6871a80d3019473180ad1cbe01a40cc8349078101a60328e63015a397c02085f880cb01a40548e01000602846b18065012b04e46ce802f1df101960328e59015a397c0508d630156395400180a91c020254020871b0d3e1a9c360874b18da399405a810105ee3c946e780bd1be502d60568e5f0142358c0328e590e361a8c36b80ab1caa01a400180a91c02025430a8611012601fc6738e5706c60d244ac81950b7e0b4c6e780fb127d01a60328e590152380402080ad1cbe04c40348df30156028472a8d63004a1c6c353874b18da39941128e5706c60d24130881f16a23e2c1f88e61078e396a034c13100ca39640548e01008202b472f80930156028472a8d630e3601a435286a70d261d2c6368e65044a395c1a4828e80cb000c0548e01012a01040568e5f012602ac05080331caa358c0298e6124960f3c72d804507e202d405c80c31b3a0544010806900ca1a7c0b5873d1cae098c69b8e6481870f3c8c640b98152380401980a11ac6398405a83cf0156395400180410172040417b8dcf1be63b0c22d40b99caa380472b83631fd902d60988135027237cc6ce846124e102560af815d1cae04046e7406980061854308861719ce08bc7e08e528007000c73040059a5237ca001c00500d2396c0508d63018639641eb80ad1cbe02ac72a80410006399463687471f1e116a001c045015a397c1f880951cae000c7924095815238040558e5500a601040568e5f012609840af8688800700940568e5f06ce0fc40228041091a02546f984a51cba0f6c3a0872f00060c0c1c74095804a02a470080ab1caa010404981351f1602541c68261016a02e42248e571b3a089401780ea818702ac72a80a11ac602b472f80691cb60fc402080930186385c7678ad881870f3c0508d6300d2396c0028041000615040584003815238040568e5f07e20104049807f1326402c276848d083a1d1c361873f1f1e056c1d6911b000639746ce84a501863f546f98d4d0231056e049807f2236019c1d6815a82d70c4c1a48bcf06c62072034c0050106339c1e2837b205d00160028e63015a397c2788218800b398c0028e5b0142358c10c8053008a02b472f804107d201a40568e5f07e602ac72a826104ba395c72983730e8e1cfc7c7816b1cba0db41fc83b082d7024c040858d15b2385c842822b05f20f7403540699cca0f040298045015a397c1f980410126098c21187450e7a1f440b58300800b398c00280691cba0de40558e5504c609747328b4b1ca50f7609a8df280d302b472f83f306e61d1c39f8069078302ac72a4069815a397c130826304ba395c7328e5300d20f6c24a83b185f237ca1b9c041015a397c049841c800b00141b8c0a11ac50bd61e08e60800b001410cc0a91c0101a61b88e58800b014c0568e5f1cc60fcc020808104321cac1488001000a02ac72a82f51cba01a41ee822b046608bc2b98e17210a394a17ac3c91dd1086602080ad1cbe024c7fa4041808239820adcd9d01863972020c15b077609e473280ad1cbe0fd40ad83bb0126020c03f8ee91cba0ec402c8019001e012405580a10206) (ReplayFast.packedGroup 6 0x1840928f4d068e0d4c1ad90d9202e04c443d81ed060a372c6ef8dd304c20a247b98d3a860b03ec4ea42f783da35ec6cc80fb01d504960928a0083d345746f641258aca04920f3c30503d904962b7812481d30414074800b1bd505de0ec8a92826f14fc0f441259e9a018417b889d17fa18cc0fe812503ce04dc8c68d9e826f0c4c191412585ee04944348ba101a6038409b88d2802b0ed47b2801480e73ad48fd8072826f1e5c8d3804f076e3cf4233807f015205dc09b42f797422ff40928f4d05ee0ce40fe8797009e0edc79e808104121c0219cc0d912890bde7a68e8b009e46343d38047010202a410482f71b3e08346cc43239d6a47ec80c43178316044a16bc797231a11aa092c56f02490a7e7b98fd704b1092e2b48398824b0c3c015408f81f60ea414f8de31f5e36c2030c56f00c246346d4408b8ade160a030c12500c218e45f780dd1195018618b86510c2218e47a6808f00c204940458a10824b1944069860f08c9018632880d30c1e1194030408b83fa022c000406180c204c404783170ca2184431c8f4d011600040fe840281173ad4039c27b20310186047865101a6183c31c8f4d011604941258d351d6a09ec103922d0212003400b836319020c34039806108ca24b44c885b11ae5092e0458125062e00040fe8910824b023c18b865101a6183c31c8f4d061e0b5c2328beb0996042400081fd10fa1a74191408b811e0c5c32880d30c1e3b7409282d708ca022c50e4125811e1944069860f1dba11944ca410984f648b41ae408f9dba1124092833901ba049418b8edd1106022e31c8edd1e9a07f40008eb504f60824103922d0102022c047800d002e006c1b18c8106ba3b6427483b91dbe042497e807304950ce616b83a0824b03740708125062e0ce41a2856913310d1685f88e4867318e47a6887b03fa077c00092271c61049618b80dd0c723d342b788b3075221ec0fe80011d2e34d413d902f02490c8e2638ea2862f034c328860f08ca3d3457e85690ade0e642b4856f1e9a2bbc58283891d210c167b9803112e50c0e04e81ec81b718fc1848dc7067632b4997817b01b61a02180c16306063ea43dc8301060a49ac2cf896c860b2adc55d43039d6214e4236899a8603067c26584c51f720ac46314271955e024434082710bd906be2e981ae85ef38146e9810b1b4107768c681dc85830e241f041e98b5607b20f3c2a50f9e45620ebc50d058105ae28680bb03be457a0b3c16b02ce16747dd87050ae6075c01a88c90fd621940e881e71f5237148f082b30f6e230444d82a31d7e07a488488cb0b621e6c48384bf14fa23120b5c1670b3a0bda0b3d357097212cc0b5857306023ea43db8ebf0bc60aa427686690606049c5ba83130672059c33988d2860717a446a43019f760c041818893217e3eec180830309da195442e877a86071954464801d03a22a7443284bb0d290c0615888651e520bde85f88c882d7188c32a816a85270a4c99942f5a206222a16cc1df057234741f6870a85a7037420142cda3320eec1c482c78a2e03644bb42c58ade27ca0c2d38903090a360c680e120061d6439486d10e1a0d441a692c9051a0ae2011c15f004506162d08562819303240c241b989b606e2157c63f06090aae0d28414852345c41c1428f86220dfa137c2c516b901f603f807c804b02344b84021804a0082131c4bb046608d44b3425d81b212ec47342439d7a2e82112c2210c161724112422f859a2cf20c3c027030e2faa112c3090689086e9d980c084031cec86441f983a200d20eecda70c9e36ca0d4c1df050a3ca434c4173835205cc2ef8a5e839749dc22a4173835207740b9915301522aba0d4c1cb09aa06a418b41dd8396135434181a98c1e037c254419589ba103c853416ba2f621920aec46b0afa01e2065c6af06760aa490080cb04350536175814c82b70234014413b8612147a074d0171dea0d8204ec15d013a15a42b580e90a0a08bc24440e981d215a42b58bad01d215a42af81f901d215a4616815b01d215a4614861d14ea157c0748569184a065428a85b10a921e443ef878d0f2a027409d815b22ae0b6209dc09d01d215a4309843d027616a42a1815b11d242fc8ab8385201210c49ce816a827702742b4856b087a12240ae8f810a1103a685f861d14ea157c07482250caa056c322809d05a2001c21f81a903ba1fc400e855f0caa074432387b90f7e1f0c37887910e5204ec5c8877a827719547da8b5b0a262e3c1008bc1050a090c94c813b12f107760ad80e9044a167c9a8812d9b8a24aa074c01d013a3aac21e815b047a11a466580e9025a077211ec541003908be04e815b1111089604e815b044a222404e8225087a00740e8855f0a821fc42c08468844b056c00e81d10c3a2efc53a926306ea4d420f9c5e10d09065e8c88006830b0b1c082416ba1a22fca04ec09d02ba052e7ca8506813b23a404e4101855207ca062c1fd141902762b482d1018a12fc0808b6f013a19f4606855f184a056c600863122ae49bc2d4861d086e28346148a990646145414291ff13a626140a582b901b2233a0a5c7090e061bd43b18691047a126c151821526e902760628c01013a0314080855f184a052c28a8a0d15321e2c3018b0a8297157c2b5902f02b6027406282d1184a2f941d482eb1d3504060ad80c522ae0b4404e84bf0b52))))) (q (q (q (ReplayFast.packedGroup 6 0x3e607c882a821b197424f40f981f2016402a876520da1b2c0828053105a3ec408887f281f30434092880b03a21bc407c805300ae08ec14287fe821b20bc378805300ae041e7d5880a820b20dc08280df2102432a082c0df01f2041c08288591f521ee43658851013a213c83c90bf0fed041e06f9081020a041c419855f105d041e02c805723b220fa082c0df01f20d1c003833b020e0414419810d0f721e5406f80f9068e001c31f809d265a46a40bf85af0b6e04f43fb809b109d04f602c80570281041e0828833021a1ee43ca80df01f20d1c003805900ae214428a833b13f6161a082c0df01f20d1c3b5800681f3037c082813d01f206d40ae40f981be05c40ba8105104200a407c8fa9020e21620b8c82101be056c06f813d036a05c20bac13d01be20840ba819b036b037c0828fa9027a20840838856833707440ef81e301be04147d48821101209dc3fc413d820a04f406f415781be188c0ab4175805205c6082815d903218a40ab41079f0e041a0abc64901bd04f62af81079eba20ca082c8210f720b4408386f100a6015c0ab861f1a5604f440883071e8a4f5c0828240827b1e54378805300ae432c09e41578f2a1b2c41790cb01be00a402a80531b82056c3fb8fb11085041e3dc876501be015402c815702ba05c40148107109105c602c8053011a43ec0f781ed028e29fc65e8c4082bb1ee406f815d105e00a40ab879521963ca49548815245628d42508d2482bb1ee40ab81d10e0a023406f802926ba206209ecfab0279055e05180de828314542c3413d81be056c40a4125803a037a086c64d01bd03e68f490df2195037e07c80df024a043409e880f20f2063436686bb036a1f9a09ec0df021a1f9c06f810d013a2044092805500a6062406c813d0d9a3c7c91c82b881bf04940ab80df03121f9206fc157024a20ec02a805301be41e40a0813d100a12dc25e80d31006438c40040df8d9a3c7c0ab80df0ff604948ad87e482af076414280df024a014c02b823b02ba06240ab87e882bb1bd43928fc681bf20ec2b480df03c604160ec880681bf20ec0ae8565021a07b441d863b0c36041402a805900a6015c41981711aaa357469e91351aa6037c6b085471ab615bc87040df8b1a0bcc06f4171821a04147cc415d8ad220ea0abc2a500a6015c14281d90df9049608287f2821b440c41d40f981f22082082c1051075041e8368840820b0c2c30d810481f303e441d4105a47a199a07cd23d05e103a60c890ce81cf00a407480f90ece2b9c3dc810514ce1d942f180a5005204440738b64820b03a40148b6681cf4f2c0738eb281f300a45b180e981d20294185861f1e8a178a077cd6b139503a6074864d0f721c143b380ef14a602ec4e140ef8a16178a074c64d0f6e3afc3dc8751004e178c052876701d204440778c19161a2fd46018c0f054a3c141058c6e81df009c32687670f6e3afc074926b0bc6029408883110c9a1f0c39487b901de4b6c8f082a315fa2bfc1278b0081df194c13f85e3005207442968adb0a620a041518c53088e1eb445a843315f903a654d8a9114a62d3c54640e7822a0f6420940e5874a0fea03bc30b087a110c093855302ae4ae203ac5931f7a165a039c45d1b11019645888728043066c164401982ea3b9a00ac5650ad20054092807700423d340238061003203ec1e8856f20423782030c56f1d16487c8df4015824a00847a680471ee600542b780c90ad246343d3921f04a61aa41d482f71c22378a00ac56900c204940108f4d008e005400c80fb03fa01cc6e840199ee6079c3548125011600847a68047002a32942b780c91b964634027921f1c8e264c2378018804315bc7a68f7300ee00541a38797009a46343d38f3d242a22cc00682070e0203943548569095a019403a8e471c82357c098802081cb487c79e8e8b1ee607746bb8e4b1d06384c09c87cc81930f2490a408f92ba01940c5921c80ef15bc16b40759b32162c697919903fa084200ccdb51bca042c70a401590f604947a680c9011e034c00a843101ca275407d872d11ba043200ac019011e01dc2b687b3002a039403a86a881cb0324047801501ca034c43d81251e9a275415287c722b228ac38184370e1e1d6c396914d047e12fc1899273147901de03b8015003238cc231408f802a0c340648019011e032443d812501d2032403b887b024a3d3406c8d7b01f2039c6c8818b0b66320c23540e780c221ec06480d9002a08ac1a3835306b636ac6d0826106421c5c37f828a802b032403b801910f604947a685ef01ce03bc06c82f70ac215b44ef89f3002a4a42077cf4d024a006403b80c90bde039c43d80e981f603646bd40e7a78e041480b869722fe119a072c01900ee186c4b190e509ee0efa064c019122101de0928f4d003201dc43d8b5b237a1d6438682d322b22752047cf4d020a405c074869680ef21ec16980ed12261a744eb810d1af6060c08281070d2e002c7f040199c6a0c3c0308f4d00320b2c88380c905fd006618280e5003201dc250808e81cb281c0f689c303c6372a047c87b01de2cc44ff40778aca2824191887b024a3d3403b89ff01ba023c1624077861e186c25080e71e8a057200ccf4d00ee0c141878289228a005c005801901ca40446f0856f1a6101de082817100ed0c8e7a689d480ef002c03b430590f604947a683048513) (ReplayFast.packedGroup 6 0x10ac092801082fb02cc2cc417b8db20cb438a4069865a351c1838645015e05ec34082e7011a43ec15480690436087c806417b815e29a206fd0bf13c6027451d892101be29342ae817b14360a34513417b91d2022206fc0df1ef1057e01387d6823325f40cf898681bf132c513409589420222043c1e3010d01ee2868633033a1c443c68f3723823612011c15f04c2008c36b807a805b027431f85fb0c3a01e41998e45265e0cec0bf91a9155e1734778855f011217ec2d4809d0ad615a429d8483005a10bc13884df0d060d0c0be800705c6376c61289c102f500b62b587a700fe0204044856b013a15a424185fb112a0074114802d1e460252044c56b0112037c079c00d0099037e01881ea811316a40448569013a150c309931881130b442b4808901be00b42af85a9038a1f6400e8bad184a2a6460083a90a79037e2b4809d0915022604482d10bf616a404e85e125361c7438f86810cfe138c21e8d6505de12ba044c5a90c7a0b442b581c50bf618fc00386370c1e027494d80f3095e429c883867b01120b8c61280df000207cc08c83a903fa2bea0f9cdd719122c2a079c5fb05a216a431e860d0ad6071431f863705c6001c04e83cb0c7a18dc612863f0cee31ac5d680df00020ea40798e9883df189c23b41e79272371455340c78c8202349548327018e43ea0eec7a70f2e150a0a3c3250e32051a029c1ed0069010602980408393014c36e41b580a61b4a07bc05301ed05e602981fe80f7014c03d414780a61ac2090c0531ecd00ee2c481c90076187c7a281210f72090a01dc03b0ece051c7d487b9036a379c06e903914f606cc0468eea828f14ac0588bbd01ba1792090cde701b20c2c4b4403b807614ac36c403b83a214ac0e485a310a635642e181bf028e07b40f88249043a091401d855b0bda36dc2fb8f7d0cce135c3048121095640e40bc82d51dc1072696881b58f0247a47948de7150e0374184855b1771065604e857082f7151413d80de810f168432f400582f6018400280870b821c7c38e8194833717040cac6370bce02ac138417b8cd2017c1dd8565000a4c240bd81950dda14ac0f680611c4a06d40cd8e46836b0014295866903da4c24712805f077615940bd81950dda01843278e2b03370ea450f828516f506560028195111e193c334800500c229ac984852b03da017c1608a9f244211f46fc81911575065633480052612017c1dd888f05820b5c54f417b8aca0184002852b170e2afc0f181ed145e0a1471241758b424dba0b8c171031606245c1417191560634475415d82f205ec93941578bbe064a002c66900be0eec2d58005053a469c3d3827c8287121400a9112828311f400a4085857219743848785266d017e607805f010a02c409ec56f181904966c091be810b15ac2b48bd280bf0494168805f010a301c014863f06620d046968f87027a0c3414d81010b56094209ec767058627249898ac0810b02140148b2d11da28b41528ebb18be1ee4356870518763ff42508abc80bf191404e80b10852017c18781a522a249043918ab909b248c420f405f806a074404e805f005247845964125824a2e8c2b5813d000e19142d1856703da0b8c0e4803502824c2466d91fe82832cb46428099145904f606b93d704ae301a092c1250c8a0bac1c041258a4e001a08ec05f023a0cca086cbf7160223148148be88213037435040f990262f441188e2081670c1c057c63f0c6e0b9c02ece430c1e0d7c1ae80af0166031414b8143020e1a1425885cd00b9031631e863f0212000431b80f90ffa07b405180c51849041e26e912681f302cc3088b75016605cc31e863f021200041ae835f0c6e03e41178b4513c62c9c0ef810d0bce359207cc173015e060c31f863d005203e4590894b176e3e146e284bf16261a14906819504e60172059c35d06be390c18e80b281f3325c51b81fd166d02ce059835d097e07ca079cc250bae08bc26080de816718dc07c8a0d0c7a18fc31b810900020d7c0c187fd016603cc0fe8106821b2c6408680dd119d04365cb82b8820f18dc07c81058c7e2c2a07cc35f030618f431f81090ffa18dc05980f3000203e40fe810509223e12082c35f030618f431f81090ffa18dc05980f301f200040fe8b0281f30d7c31e863f0ffa060c31b80b3140a217c7c240f38c6e18fc31e8c2501f203cc51c83fd145d03e659c83fd165d03ce31e8637184a0a940798ca1159103ce1fe8af5157d02ce08480b301e630945128ab315ea2c8a079c00101be28040fe8b1f09662c9206fcb270132289a059cc61163a026450f407d865a1a1405991be80bf1dbc9188331230e22dc31f830721f6023415480f300be01f45284073813a263a008d2f50021016617580ed035a0194039405796220884189834f0fc5014e06f80530f72192431288330abe015c06f80530f72192431387671089015e06f80530f721924313880d00b204140fd80df00a61ee402b405980a61ee406f8ebb00b2014c3dc81571035016608280df00a61ee47ae82031065015e7d486490c4e211a02ac5410401014e07c87650e0a1bc402a805900a6015c092813d020e074415c82b301a61804864880b048204344164107824a037c378805300ae041a09ec12501be1bc40298057027a041e00e8107105d04f61c281d1158e15044174125820a03e418485a71ac9)) (q (ReplayFast.packedGroup 6 0x38dc01d406fa0e62e9a030c06f00e20cbc1548337217636ec091901c80772eb4030809901362e9c01d85e28137027404cc099174e02c454e8783013502c6030809b00f21e0a04dcbad00c2026c00f83af0c99026e04c88e9174d02665d680610c9a1ee4295801f057e1dec01388630f05018604c8ba701622eb42d1809b005201841128aef26fe29e204dcbad0132026c05a864d0f76007c05b87ab017a0b6c6908194817b0b6c4b48ba5175a19343e185a3055208841a78b50816f2eb45d38e2313e502d65d6809902b62e9a04dcbad013202d404d864d0f6e3afc53c83f7174a0cbc690811106262ea47f78ba2816b2e9c01dc03b1165026e32687b91e522e9a04ccbad0c9a1f0c3948099013a42fc4f98969174a0b445ac8b50813317ec85f809d175a23a45408a89125212ec1688a650cde2e82030cba723fe029202cc0ed1c520b346ca40218042009c32687b90e0a1d4404d809900b203841f183e680b3008401b809b00c2009c05a8655067e016205ac021006e026c030864d0f72009c3bd859d1305026604d80610c9a1ee401b8021004e026413389908137018404d80a7816623a4016409b80c219343dc80370042009c05340998022008400c809b17d5018603080370042004400c85fb016a02645f58b61131a312c0c686252112427204cc5fb002202d4322803700c2035c1718dc5129626cc4af891b03fa176c04c893504f6081c0e38b10816b00dc06b80a480fb061c4d440618abe00dc010802700c219343dc807d014f029c4da8655269e1dea053c011004200640c38dc50137026c5b0407d80c20084008801900fa2fac5b0809b004200dc01389912626244a03ec0610c9a1ee43a887810042159c0588037004e4a5c6e2918b133901860108567016200dc013864d0f721e043a88061014e0e2403e8450814f008432687c30e521f043bc803700222fac5b0882712ed01f62fe81f90a6d018632687c30e521f043bc80610022008401b8beb16c2209c4c640618042009c2bc80e1006e25fa02ec64d0f72009c3bd80598cb2498a01bc019006e02cc2e2867f210e0604821844f061601640938f7f0122017451186b3014e055202ec10702c9016601b8019089e004401080e7016617ec00c85c50cfe12fc8438313004e046c5a086490f821de460884f30832288c140920b16d100de06b80370042004418880b501b500de03c80218042006402e864d0f7201641a0876f00322aa404e8311051e435c21d80fd2132024401b806f1d81017655481730166171484385a30cfe149426d82f9079a068c6db830b02c9016602c8781013a05cc06b93d700ba4ef43bd405d8f323e7c05b91e880b302740b9891d00b21dec32b8be880b32ecc7948a8a804300d418180211c8a16ac010834100322aa43b781731fe602446db85cb006a44bc19d8100804305cc00c80b3210e2aa482185c50cfe136c0dc81530102442a00cc05d00b201f400c863f017a00848f08b04804318fc0108173003202f48f08aed00c102f602e85a3003218140e891ff006902de5d984b52611018693191e109390066010809d0031017606086370c7e02cc03e805d168a02dc0ef89e280bb008430290d70c6e18fc05981730c7a309403e806124de063c02e938f0e062cd405e40c18c6e18fc059863d184a01f4030802102e649bc0c786c704ca02de31b863f016600840b987a500ba2c9c1ff88ce81670044003407d813a008202ec021013a00840b986370c7e18f403e8c25031e2c64627805d143501f65f6863f0022188432587b9000e18f430280a500fa06cc058891d1e520c6c552407d804218fc0088007014a18140d9891d02e6188433483bb00be192432b87b91f6a1c149ef849c8043008400880b30c42192c3dc87050c7e039c03e8b1326ba0744619876517d6001c30680350b8a168c2c883d91d662de461d40b3804e008431f80e7016618846e2864b0f721c1403e8c0716f200d4863894a816718fc00880070bf610d431f8011000e188432587b90ea21d942298c110b4610d43108fad01c218fc30685c50b220f6424f84991d6612fc59086c520260a9459f407d804218fc00885fb000d0166306861100b101ce00b8a5a80c3143428a8cae80b32c4433c86de8043006447485fb00f2008431b80588033006431b8c1e8033006403086371419018631b863d184a0174030843317e5018631b8c0080bb0a5432c816a803318dc0824017865a390c183805d02e606940d3801723961a040668018802f01740d28061002205cc03e8073065a069c6c083070c1e184480d8eff002e1174008926f13a622945f9401782e604bc00b8d291aca11946a481ab019e1a142d693d080bb018419683070166461c8e5805d1b020cb40598307230e018420540b3865a0c1c03e80b30c7e48c447880c10aae09ba059c061065a0c1c05982ab0d02017602e865a81670cb46c08307081502be40980f9045a35a203ec07d0bf60cb418380c5210d01f61a98357015e421a008c0111c6600846e480110c3a04747e64021865a02ca008c47300422d5c00840699e1213d202ec35b00b900860089151034a11cc01080692482136414c91be80d300442398021016e06948a884fd00f900860d29151066a0bec010401188e605ec0348011065a390c14d8a71188604940e7817c80230cb418384070536) (ReplayFast.packedGroup 6 0x940518c0f181a00dc2f4807d004a028c6078c0d006e0254596876b190902de01280a3181e30342f4803680fb006c0128c0d00fa0aec2ec80068147303405180e3181a02dc051822b0ae601f40128079013a2e1406a8a2c8147028c54740b7816e033e00d839d004902de01290bf190e006c2ec80248147006c86b802480fb028c606815b00f9028e606807d0c9a1ee43c080a303a247a4605407d80fa026685f802480fb303403e847280930e2400f4025918a25ec012864d0f721c1406c81f905710096012813d003d00960248c0d016e036466a80cf004a06243258f2b0f81009604c8025013a2e12067c01b016e0364012864d0f721f0479486bd0226062453a8a6a819b006c53a40b7922e006c02489a7004a256c06a8a751261012602480990776160a024c099004a11f402480b703122d844f580c5819e02f62b48b84816f026423e89171316033c06d4049804a026423e80ed1916193c1dd8d891ffe14040d880492426101204cc97b118a00940b88099017a02dc2b480d9018a31f451582a903be0ae438587050d9e1c841a68fc706262aec8da8163022a04fa062c099017a00940b880b7018a303c0668a0301b2077c9f18316819b036432985690552033408940f18ade007a066c4bb01b21ae435e86cb1bd21c9c12e92c9046e0d3408a92bd1579031604c80bd016e15a400289a118fa23b406c83170d7e1df47a4932e817b02dc04c8569017a001431b89a118fa0cf44768b2d1fce456a05ec0b7181e02f44cf894710d60a9418c8369132d02f660780bd1656227c58e80d9019902f60128171181e02dc44284171a85026604c80b7804a2d9204ccc05181a026405b80250046303c05e864d0f6e3afc06289a10ece24c419790eb132d031632687c30e521f043bc84bb031a3d04189832f2186317c3b38aac816f02642fd8c0f1f521f043bc816312f606348618bf6813302dc4bd8c0b0a5619343dc82b1013102de0128023016e197425d80f0816f3ac432687b90ef6303c05b859d134a06347fb8068816f19343e08779134206348618c5e804b009460280f90ae602c405b80c5181a19343dc8705006a074415982a3060e43ec0df87070afd03e605880c5181a02dc0088c0f013a023456080e3190d02c600d8c40804b03146068011181e00942658bf6804b00940628c0d0c9a1f043bc8011181e07d42aa83130b5e310c5388183083213e2012c4ed016e0314606864d0f821de43db8ebf0022303c07c8301004a02c40b3879b1ebe268a07cc08d016d03c64d08d6b05c9031616f80b6818303241e88f95080902f605281d3165902de05e80b7181902f601a81d123c22c0205bc015017a11f405b801f01822c744cb8c2f054a15a45aa838918bd030606080c510d6227c1528569056e23b40f182f4818b030405b801f018a15a459689d9019f077c16040c58ad20312060c015017a11f44c58b0f11aa091c06040c581ba10cc0ea90290e1621c43ab8b76817b033c05e80c5181e0014078856911d903c6607800501e215a459640f1981e00143e380db8ad22682067cb1d18ba265c470915b0316036479640bd818a02f446280d912f502f646280cd128e03ec05e9158819b132c31686530976062c3e38c6921de1dd418986cb0e0a239c0a282b5022a08e415191b514b103164cf8b2b11d60364060d15b01f602f638586bd021d02de00a847f0902009c08640b1934a0dbc63f40a98b3a04ea04cca8f00fb23a4603406f935e25fa011c0210046035c19d932d235218fc0bf85cd006a01bc271801b14ea070a037c33b0e2a0d0406b912f055d008e01a8007004207b428585c50b4e05cc2ad824d0492085c292401b9f2a006c04c86610bd9006e30e86630cc2006c01881ed20c606fc12a401b80460f5c00d80990c3a198c30d866119c21b1c7b982588047487c00d80990c3a198c30d861f0cc21e9c8d380a104b2117405b806e803702f400d80a901321874331861b0cc20a7c23982ea8037187c01085af003612fc03e855500460e8203ec07d0cc6187c3d380a1006901f61eb802300f9006e00d80238c3e198c058401b80360f540a5861b0c3e121c0a5861f004216bc04c807d19f2335c68a8d13013e0fcc9148beb01ba03843fa89b100461ea203ec0b7198d006e0a5861f0042187400f80c1240a3454689807d245234345f580330b720e7c078801b198e0a44070811880fb187c30e8d1324522fac1c4807c818302b4204842e817b02f41eb8d04817b177c05e827919fd02f6681801f1d9a0ef467e40b78c3e03b205ad0d513c5026604c92171e020d6c68240998cc6187c04c80b19ee6056204cc61f01da186c04c845d015646ec66340999dfa00d2037c6c7198100ee2d08510803f00ec2b2801f1751015e30d8ed0803f015c184801e80af00ec037901e807b0aa402b401f807615a401e8ba7003e27cc16d8d6c80e3197499b81df239d00f601e803b0c3629d453c403d93e600ec2b48ba7245e1e2437b872900de0bc480f830b007a06a44a9403d80de00ec178803d16a101be332803b00de14ac1fb809916a200ec2d18bab00e216c41bb40718cca168c5d5807114f2078c1958aef055227cc14280b10bea40ec18982fd042a175446140b1850a19942cd8cc505660c4c3848c2705f9026e3278e28813300ec00a864f0bce488421240718cca))) (q (q (ReplayFast.packedGroup 6 0x1284059864505d60c7a011c0a70022008a003c06900ee001c04f807700a213b4003807900de292c4e8892305624b4204fc02d0165001e03485fb013e01bc028801f00d215cc85f800712460aec32682d1003a1efc3e087c313e207442af8a290f221de439492db1e82291c3f88a570bfe0ea40d08548813f15ac034406f80d223a4037407791d201a2037c069217e2444311806900a212ec00e81d10c9a1ee43e087050eca1de46e2930b056627fc300806f02660012037c069003a07440698f63087a417c100405180a201a60098a0680a302745024037a1920012009c0cd09a6004c073876707ca00dc028865d01dd014601384b3097600148a1892b0daa01da01bc52b0ece00dc02880690c9a1f043bc802300de2a6c2568c69151901a60098767152101460098767152200dc29584ad006e0144002801301ce19343e187290f821de435e82bb12ca42ac8d19327032203a404f826100d23c4c0b684c3028d014600980e70a5640ac47b89650f9212b201bc01301ce19343dc876724d61dec374865703a2001401a86d52056226456787c914ed004e01b830b0112004a01bc0bd018a10f429580351d5600dc0288d48818b001432b87670c9a1ee4382852b006a1a2c0e8877b057212b406c806e815b1edc3ad8ebf0f721d947f284cf015a09b47ad40bd8c9a1ee4794803503a206f42958513025a247493040ad886e11c47a780e5070d0286240801480b30164562896680b3197411b92c90d9a1b3c78f87270572098c1a84009818e136426d80090902181c0cd80090902469c05e80c709fe02b400f847d019a193c7cb80c9018a013c026918d015e02040068405014208a41e1805881430c2c05040c58012193c0048481234e02f406384ff015a007c23e80cd009a4634202800b073603140a840c7801202b4240921f0a0d01662ac8058817b0024240847d049502b605e8009801215bc90f40098c6e142476f80ad0012177c7998193089e30d2062c17302ba3c1c09740c185a6216a05ec4fd02ad02de0f18184814b40ac002401b803606ca051c01b1e31026600d82ac812b006c12d409380362d0a048c01b0739022e00d90d68113006c7a2407d803647fa03ac01b06a9018e00d8618807f006c333403b8552031a014c00d001e14a2003c007013a00ec85f803f11d200a428d80210c9a1efc3c887b90e0a009c031807d1b8a01d428c8a1908da271203ec02116be498403e894f08ea079a03ec59f01122422031c0210c9a1efc3c88187135a24644d889ab08822522014c0070abe001c01f88e9007642fc04e85a90116150c0e880211692191c3dc870500fa018c9ae802913c101f60108b490c8e1efc3c8807d03ce02240c380759b8a01d203ec0211692191c3dc8705004e328c03182b9169a01f493080e10b3e253a045c23d000d022649e89370882249203ac7b90e0a086403a807d962e250c1588a5480eb1efc3c887b90e0a00840fe82e923da328c7a9848e80c74d740c38948807f001c28e85a903b900ee00385a90c8a00ec044855f007e147400e8f6300c646943d78fcf0382124c03a40638a823d8c28e85a92192017e03a80311f9d00fe00d80070b52065a01dc8e9000d00a64df82b112150096529894116b22c0a003c01b000e0e740524007805200940038b050bba074a012c029004200ec3db870f0f721c1402f80250456018c01f8b1315e22d82031c03b0f861ca43db870f1d7e1ee438288a10fde2ed4456908326ba4ce4223825f041a0722012c02100be188c329803b0f721c1401281310f861ca43db8ebf00c622843f78bb511ae224c456908326ba0d2c3d4909b02c208d41438283080229b40da4063804200ec3e187290f6e1c3c3dc8705007e2d84589866b2302042c8ac403f804200ec3dc8705007d017e0108b4712022bcc628403f83aa2c12012d199004a4564299857880773ea44464037887a00d401f8062805311cc01b8029059d00de00d830f074500968ac8b12800b00dc2b48005004a033c5c24005806e0054002803b08fa2c045f48bf7118a0a9406e80fb18ce1ae4087403b813200dc00a80930909001601b82df004a024c00f803713d622ac01d8005012600dc32782d6807703145b04005804a024c00f88ab006e00145c1839316c203748c680c0800b0094049801f00762e1c01b8b7b0752017c60780050179017e276866920fe13840648e988077159401b402580be231401284ed00fa0244329803b0b4202642768653004e4e14509402580be025401b8565118a024403e85a103c600dc045802501460b0407840a3987a48bc5094025803600943bf87891d7e1e4c38682b305720a8c06e8c3d061644147a28c3e811700dc23e808a812b01f446280910ca616840f1809517d602664318024812b112406e815e80fb009403e90d9006d01f603e8099012219a44628025157a2aec2708aad1f720e2c54f830b012a4c240f68e4e812b009401b847f005501f60488669006e15bc03e40938ade00da048c037181e001402f407d9e7a013c90f8b2880bf02646034037804a30340518c0f00be00dc04a84a100fa035431280b710962cb455e864d06821ee43df87b70f761c143c8875b01ae111464393e90f561454266876f054213644768c5f097e02441d485851e9e0eac21c80930a9a479c0f785b503760acc0f080f681ab) (ReplayFast.packedGroup 6 0x1a01dc00700a600ec2b4801516c2221446b403b80a627fc00a800716c222142b2801516c20c6405d87030e1e00ec46c405395fa00f64ff8007007a2fac01cc56917da0054029805d16c206240d480d90071017600385690012235c46f805d05e900e600381df00720bd201ec007002a014c5f38b6109da063400b80ed035a12146c880130ad20e84049862d08f6132c2ce859b025600f446d40538a5e00540088b61031203645ad8b8103be00e679682b8806b4c4c58b4015800e005432780070ade001c01a803901da008400a848500be01463cb83d3009e01346d18da70106003c02d83b31b4900fe02482d88073001c00b830f006a0054242806b1f1900d6003801508fe01e2012c135153500160028b728007037408480028047008c20888fa8047133c26288e28043159400340178ade001a008c569000f03340298039000e0274009802300a201cc029803f006a01940128a610efa1ca47e38020800f033c0668051000e004402e801680a7004c0294061823e3a82029c073002202c40298061000d014e2af82d100a602c4031405380de02c405980bd000e143429a87890e1a4d74029406f811a02c403780b3000e02fc05880bd0a1a14d43c4870d00a201cc03a407b854e05e203cc0150c9e487c90b830706c901de2f8895d018603ac05c831480eb031c9434073a17e033a036c0dd016d00a6286802903ad01a628b88c880bf01b40348073016201b4034809d00be00542ac81ed2332017c1cc809b00920b1a039c0a100bd01b60698f73120501a60a0809d000e02440a080bf01b2050401240679bb2042c706406180a2008c02ec653010d007e1d3801e80b70ef400f40578836007a02ac3a9003d00160938004807718cc79b402f80b6018200ec009035d005e0098022802301a400e80a7087a009400b8641055200442908169017e42e401d8039005e0c4c7e5403b803a005c066803a805f03640c493830699005e0128053054a00fc00b80a7017e019c173915b110a036407d8703007235e438783071996089c8a68313005e2f32014c65d00d9007602e809d017a001c28680cd0cba014401281e30a6a1e243868089250d005e02e80a702e6008a009c01d0ade18dc0098019002e218c0a14017802e00742d580570025007606680130032015405e8079002e17ec003850d00e5005e1948013803a00a40098017019a015401680750ad202f402886b700a501d660d8a930d6e2c12016c0390ad22da200ec02d0052004c00b80cd00aa14ac2b88075003a2dac03d8ae480eb2a5403d8a52803b00a402a80cd0026005c0ef80191e520a1437087210eea083c00e81fd1c5a304c4c08827184500b600980cd002e015400c856b0ade018c0f680bd00ba001c05982e30a1a337477640298052005c4f34029802600a406280cd002600a400c801700ba018c016407380a205d4029402d81660b8c0f68cdd016900a60148013019a15a44ea8a070a1a05d44e1402980aa282200bc073002e46fc2f380748027180c00980d7019a00b402a80288027035c066802d00aa00642b780bd0026001c0598095235248c49888313013e01dc14980ac812b0334016856f0166001c06b8013068218fc02a85af0b2a0854051833b265e36bc0bf84a30132025411140a3860e028a014c571009a0034014900d0195024e07681ad025246646c840558e2a0cb42af80cd0aca015406b820280ab018c38a83130032004c32a8093019100660b98005001200fc21b80cd00a2027400380190026143c32b80550a460534029405580120154196801705f646fa067c091000d022606c80be803300640b98526803317142d18173000a002404e80070032359401f80d700a210dc02981e301122aa484382ed0a4902260b980050cae002431e826b0179006600c8ff902e6002404480050cae02740038063007e035c028805303c6319431a82a502363dbc05e40c980ba01943e98038818f03640124059831a0162003c007183d02d600380b4818b001c06f40bf800e233a032c00700c902f60038c248167001c36340ad800e1572053c00713a5027e003893a8113001c0c74077800e4a12037c0070be501a6003900880c7001c802405f800e117202ec00725110156003883c80a7001c5854051800e2a6201fc007180100e60038b6e806b001c60b4025800e2612011c007185900860038a0c8027001c61440118552018a003c0070616022400840078022001c1848088800f014c003801303b20b4432687bf0dc6008404e8027002217ec00380d10071008604e8013000e076432687b90e0a0ae40698645004a00d47b180210021004e04e803503a2004400985fb036e1ee438282b90736074400980110bf606dc3dc87050572034c3228023004b13bc86640239ec6008628e85a500bd00760128ae48027004c2af80110b4607b403e8034802700442d38853011600fc12480348023004c1688055003a014400988e900224d045be80e112c1004600988e900aa0074326801100a20e549a8856b003e008c8cd93410cba1f043bc8301000a295c010897880ab42fc009401d802642fc0288013003a074402e926300aa058a028c09d0025008e009801d03a20152010c7b71d7e1ee43b280ad099e0e1c2ba8fe4802700847d480cd000e004c2398b69017e2a4a010c0131842004600880210046)) (q (ReplayFast.packedGroup 6 0xa1401d4007800a001c0088a06800f0044006800f003203740034019800a2322003c019000a003c0038313003600140bb4007800e18ac0cc8671050a1f6c3ee88930e0a1e3c06e82b5057217fc9614019801e001c315800500320c4c00880a100e603740e6401980220014050800f003201a403980dd00370ae43858757229e029200cc007000a0a940fe83910059003e002801500222fb2002c0150a56001400c8653003e006c48e93371ada1dfc0388ebf0f260a8c007830b00fa44142d18bf080370054002801b001225da00dc015000a023400c8007003e009400d859d15fa2fc4197802f0faa0c4c1408198803700540028019003e4cdc3bf801b1d7e1e4c00680a917e1007e00a800513fd0066002801500262fd2002c027002603744688029000e194c00c801f03be0aa403e859b02de197c18984b5000900a601380e101ba219200cc02701c200640488940804f007c0138017007d009e0ef8084803f21ec06e801f0cba005c0248ded0f0e1d5c013860108a9007e43d8013141e006400b80dd000e18ac286804923a61d543a787850f223afc29b85490a96079400f845900f619c2013c04908aa009c22c4025800e07f418c92e30c5e1f742ff8730800712f40c48002801f0054005800e802b005c00082d6800f00342d780070b46005c7ca8e8b0bd9001e00b80070a8a00ac01880cd000e16c400a86530022009452089cd005203641548c9d123d0096008866d006216c40668007002a18ac329803303be00d40518061042235b41548f2903ee151c038875d05ba180407a8024806707b400082d7006500d60d48a96806316c4066806b10f6225c00881a911fd00ae00087971f2a0edc03b4007800216c41898a0b000e005c16b4007802e004406681ed005600cc0188061000e0232019c001189a2b4c06e81d9231a3662018c50d052600c4553402b80d600ac47f40318092037468e402b8526225a013c65d089a112c0f482b4804b11e401b401985760032000c0670001005604a800c801f0024496400d806a0002005c0150032003c006800b045603b4008801703da00940298a0f0ca600ac25e8189004e00c411a8233216100c600080671b3100ae48d921d009224540e54027897a06241a881090e410096115801103da005c007800d001603b4142801d243a06249c18fc6803b3a2c6c94015801e003400580ed004e01d4008801d004a08ac0478014804b08ac0f681d91b0d007611581ed004e027c65f8d87243a01644ae401580ea08ac0f68cc31b0e029c2d087d6801f005c0008035002a21ec0058011001d005601e8866801f076415c87090f0a003c436804922e9003e25e803f11910036005808d001a21ec03784bd002e00fc0088072801b002c046822b001a021c25e8017002202840589278801b002c0ec801705721c2c3ab808d006e10cc8bc81cb0092004403c400b815a0084697801101820a1411591990ab248bc20687888003008400b8001012a013c0268081001a002c10282a90ce900060238000800f01240364001804200947c98015000200c40088013004a0f4c00e8f731ed63bec006800f040e005c8dd808100fe020c04d828f0766001c0758e2b00b638a200ac001005600cc00a403180223dcc01881ed1dfa0c447604033802e487a00ac011004a218c1eb887b004a3dac0288d311baa042c703400180560094020809300ea008490a91a7231a3a2c0278f6b0f4e01341e98039012e020403f80830016007464f837d002600441048acb0292026c00082750066010c02b8e031c5e09a4106801504560482003c00103fa00946e18033057a1a1c00381db1bad010600b802b090a0092015c021004a017401580410b1634bc04c8045000207f40604045a34e3ad41f78ed3015e053c1cd4041804a017401580ed01320142019ce8700b63a22015c02501320c2c015402580420274008801700ca02540258e7b004a177c13c8d35003a3a5c1f8804500b63a4476c80330d1e03cc04d81f11c1e3a347ed80408097005c2f5801d01563a740258e91001e016c27540259d4a005c04e91a71f2a17b42d581370ebe168c01240779d523ab402d8ea6802b005403b402d802a00b2058c01509c902b600a80fe814f005409440078992001a051c0151eb1028600a85f0813f00544f6409d9dba001a04dc015022d02662408006812b18ec003409388fe001a046c01516c1022600a8b6a810f00544864079802a257a03ac015035901ce00a88ac80df0054430406b802a22ba034c01515d5019e327800680cb19440034063802a29ba030c01514e5017e00a8b9480bb11f4003405580122632029c009122500de00a8b62803b001c2b7801c8047004c507401d9d3e001c2b480231d1e007402980688047001c125801d802a001c8c68da700a611f4010805d1d2a0f4401b8023234e00746b78e0d02723c1c00a85d100aa21ba011c0530046018202ec0071dd211f4029902f0dda24bc75040539d3e0f5c029918d009a013c6d3800b00fe040c0334053a43e0f5c74f403b85721c24371821280731e5c8c68036806b0054170400997ce00f40048039002a2fac5b0818d004e3e4453090f10ee61df41898ebf0e523efc2d789d7002a001c5b0818d1f8e29542b484a7006a2c4a01cc013007a2c6c0048beb17ce1f1c46f4009800e002401d8a1d0072) (q (ReplayFast.packedGroup 2 0x54001839901da002c0048049002a002407080008017001401089808007001400180211365000e0028003004223f2001c01500aa000c003c00500420222000c0011b5900160668015000e00140088055001624d403180031125002e00a800b000f005400280070046004c0088ad712022fb402f80c301ba) (ReplayFast.packedGroup 1 0x17002200840028003000e024400040078002022c00288fd01ba28fc00381ed15a20764142918d0039000e00a8bee8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31295 : (runProg 6 (evenMask 217) (s31295,get4 s31295 0) p31295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h93 h102 h107 h110 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4151 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z940,Z940⟩,⟨(R u7 Z1997 7),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4762 u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨Z2285,Z5821,Z2285,Z2285⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7714 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4893 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5456 u38 38) u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2498,(R Z6543 u28 28),Z2498,Z2498⟩,Z3550⟩,⟨⟨(R u71 Z751 71),(R (R Z5007 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5620 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2741,Z7061,Z2741,Z2741⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4427 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1058 93),(R (R Z5158 u84 84) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5742 u38 38) u102 102),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3018,(R Z7512 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4807 u76 76),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1229 u84 84),Z5270,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2332,Z5845,Z2332,Z2332⟩,⟨Z3373,(R Z7760 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z629,(R Z4919 u84 84),Z629,Z629⟩,⟨(R Z1574 u29 29),(R Z5475 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2544 121),Z6888,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩,⟨⟨Z798,Z5030,Z798,Z798⟩,⟨(R Z1763 u102 102),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2790 62),(R Z7124 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4567,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5179 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z7542 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4849 u38 38) u76 76) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z5288,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6114,Z2402,Z2402⟩,Z3441⟩,⟨⟨(R Z676 u30 30),(R (R Z4955 u38 38) u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1597,Z5494,Z1597,Z1597⟩,⟨(R u116 Z2602 116),Z6924,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3665⟩,⟨⟨(R u65 Z845 65),(R Z5060 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,(R Z5674 u107 107),Z1846,Z1846⟩,⟨Z2851,Z7202,Z2851,Z2851⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4738 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5220,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z5791 u107 107),Z2177,Z2177⟩,⟨(R u126 Z3204 126),(R (R Z7593 u28 28) u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4868 u76 76) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5312,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2448 u107 107),(R Z6386 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3509⟩,⟨⟨(R u7 Z714 7),Z4986,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1656 u128 128),(R (R Z5598 u38 38) u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2694 116),Z6958,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3722⟩,⟨⟨(R u26 Z881 26),(R Z5098 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1914,Z5700,Z1914,Z1914⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7268 u44 44),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4187 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5143 u38 38) u84 84) u102 102),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z5727 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R Z7446 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4772 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,Z5257,Z1203,Z1203⟩,⟨(R (R Z2292 u76 76) u107 107),Z5826,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3318,(R Z7734 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4904 u84 84),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5460 u38 38) u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6559 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3568⟩,⟨⟨Z770,(R Z5012 u107 107),Z770,Z770⟩,⟨Z1726,Z5630,Z1726,Z1726⟩,⟨Z2757,(R Z7072 u28 28),Z2757,Z2757⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4484,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R (R Z5164 u84 84) u107 107),Z1072,Z1072⟩,⟨(R u120 Z2073 120),(R (R Z5748 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),(R Z7523 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4829 u76 76) u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5275,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5852,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3382,(R Z7778 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z637 93),Z4925,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1581 93),(R Z5480 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2556,Z6892,Z2556,Z2556⟩,Z3619⟩,⟨⟨(R Z805 u76 76),Z5036,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1773,(R (R Z5658 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7133 u28 28) u44 44),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3830⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4627,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1107,(R Z5188 u84 84),Z1107,Z1107⟩,⟨Z2136,Z5772,Z2136,Z2136⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7549,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5293,Z1372,Z1372⟩,⟨Z2406,(R Z6155 u44 44),Z2406,Z2406⟩,Z3449⟩,⟨⟨Z680,Z4959,Z680,Z680⟩,⟨Z1614,Z5502,Z1614,Z1614⟩,⟨(R Z2634 u52 52),(R Z6936 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3692⟩,⟨⟨(R u65 Z853 65),(R Z5065 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5679 u107 107),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u120 Z2855 120),Z7208,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3873⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4742 u76 76) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1146 7),(R Z5238 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2187 u110 110),(R Z5796 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3211,(R Z7614 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4875 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5436,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2452 u107 107),Z6415,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R (R Z4991 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R Z5602 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6982 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3738⟩,⟨⟨Z909,(R Z5117 u84 84),Z909,Z909⟩,⟨(R Z1922 u102 102),(R (R Z5709 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2920 120),(R Z7297 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4231,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5148 u84 84) u107 107),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2021 71),(R (R Z5732 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z7470 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4777 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5261 u38 38) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2300,Z5833,Z2300,Z2300⟩,⟨Z3325,(R (R Z7744 u28 28) u44 44),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R u126 Z1546 126),Z5466,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2515 57),(R Z6639 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3574⟩,⟨⟨Z777,Z5017,Z777,Z777⟩,⟨Z1740,Z5639,Z1740,Z1740⟩,⟨(R Z2766 u125 125),(R Z7078 u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4532 u38 38) u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R Z5168 u84 84),Z1082,Z1082⟩,⟨Z2083,(R Z5754 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R (R Z7527 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4836 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5279 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2347 u125 125),Z5859,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7831,Z3388,Z3388⟩⟩,⟨⟨Z652,Z4929,Z652,Z652⟩,⟨Z1586,Z5484,Z1586,Z1586⟩,⟨Z2579,Z6896,Z2579,Z2579⟩,Z3641⟩,⟨⟨(R Z810 u76 76),Z5041,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5664,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2836,(R Z7154 u44 44),Z2836,Z2836⟩,Z3840⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z4679,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1124,Z5210,Z1124,Z1124⟩,⟨(R (R Z2157 u44 44) u58 58),Z5778,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z3120 u128 128),Z7565,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z436,(R (R (R Z4858 u38 38) u76 76) u102 102),Z436,Z436⟩,⟨Z1379,Z5298,Z1379,Z1379⟩,⟨Z2423,(R Z6279 u44 44),Z2423,Z2423⟩,Z3458⟩,⟨⟨(R Z700 u110 110),Z4964,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5587 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),(R Z6942 u44 44),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3708⟩,⟨⟨Z864,(R Z5072 u84 84),Z864,Z864⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5683,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨Z2862,(R Z7223 u44 44),Z2862,Z2862⟩,Z3877⟩⟩,⟨⟨⟨Z290,(R Z4747 u76 76),Z290,Z290⟩,⟨(R u71 Z1163 71),Z5242,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u44 44),(R Z5803 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3233 u64 64),(R (R Z7648 u28 28) u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4881 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1479 93),Z5446,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2463,(R Z6435 u44 44),Z2463,Z2463⟩,Z3528⟩,⟨⟨(R u71 Z736 71),Z4995,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R (R Z5607 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6997 u28 28) u44 44),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3756⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5126 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5713 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z7303 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4347,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5153 u84 84),Z1046,Z1046⟩,⟨Z2030,(R (R Z5737 u38 38) u102 102),Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z7498,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4783 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5266 u38 38) u102 102),Z1222,Z1222⟩,⟨Z2316,Z5839,Z2316,Z2316⟩,⟨Z3337,(R Z7751 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z621,(R Z4914 u84 84),Z621,Z621⟩,⟨Z1560,Z5471,Z1560,Z1560⟩,⟨(R u57 Z2525 57),Z6884,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3611⟩,⟨⟨Z782,(R Z5023 u107 107),Z782,Z782⟩,⟨(R Z1759 u102 102),Z5648,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2771 u125 125),(R Z7091 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4545 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5173 u84 84),Z1095,Z1095⟩,⟨(R u57 Z2097 57),Z5761,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z7534,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4843 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5284 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2360 62),Z6030,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3433⟩,⟨⟨Z663,Z4933,Z663,Z663⟩,⟨(R u93 Z1591 93),Z5489,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2585 u58 58),(R Z6907 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),Z5046,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5668,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2840,(R Z7178 u28 28),Z2840,Z2840⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4719,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,Z5214,Z1128,Z1128⟩,⟨(R (R Z2162 u44 44) u58 58),Z5785,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u62 Z3181 62),(R Z7589 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4863 u76 76),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1391,Z5305,Z1391,Z1391⟩,⟨Z2435,(R Z6335 u44 44),Z2435,Z2435⟩,Z3475⟩,⟨⟨(R Z704 u110 110),(R Z4982 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1646,Z5591,Z1646,Z1646⟩,⟨(R u116 Z2647 116),Z6951,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3715⟩,⟨⟨(R u26 Z875 26),(R Z5094 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7252 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4755 u76 76) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1171 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2215,(R Z5813 u107 107),Z2215,Z2215⟩,⟨Z3255,(R Z7692 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z500,(R Z4887 u76 76),Z500,Z500⟩,⟨(R u93 Z1487 93),Z5450,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6518 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3545⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5613,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2732,(R Z7043 u28 28),Z2732,Z2732⟩,Z3762⟩,⟨⟨Z919,(R Z5130 u84 84),Z919,Z919⟩,⟨(R u7 Z1992 7),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),(R Z7401 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4159 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5140 u38 38) u84 84) u102 102),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2007 71),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7434 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4767 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,Z5252,Z1184,Z1184⟩,⟨(R Z2289 u107 107),Z5822,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7723 u44 44),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4899 u76 76),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5457 u38 38) u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6550 u28 28),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3563⟩,⟨⟨Z758,(R (R Z5008 u38 38) u102 102),Z758,Z758⟩,⟨Z1706,Z5625,Z1706,Z1706⟩,⟨Z2743,Z7063,Z2743,Z2743⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4428 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1060 93),(R (R Z5159 u84 84) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2055 u56 56),(R (R Z5743 u38 38) u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),Z7514,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4826 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨Z2334,Z5846,Z2334,Z2334⟩,⟨Z3376,(R (R Z7763 u28 28) u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u93 Z631 93),(R Z4920 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1578,(R Z5476 u107 107),Z1578,Z1578⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨Z799,Z5031,Z799,Z799⟩,⟨(R Z1764 u102 102),(R (R Z5655 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7129 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5181 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),Z5767,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3069 u107 107),Z7543,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5290,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2403,Z6115,Z2403,Z2403⟩,Z3443⟩,⟨⟨(R Z677 u30 30),Z4956,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1598,Z5495,Z1598,Z1598⟩,⟨Z2611,Z6925,Z2611,Z2611⟩,Z3668⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),(R Z5675 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2852 120),(R Z7205 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3864⟩⟩,⟨⟨⟨Z247,(R Z4739 u76 76),Z247,Z247⟩,⟨(R u7 Z1139 7),Z5221,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u110 110),(R Z5792 u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3206 126),(R Z7594 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4869 u76 76) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5431,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2449 u107 107),(R Z6387 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3512⟩,⟨⟨(R u7 Z716 7),Z4987,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1657 u128 128),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2695 116),(R Z6961 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3733⟩,⟨⟨(R u26 Z882 26),(R Z5100 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1919 u102 102),Z5701,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2914 120),(R Z7274 u44 44),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4211 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u67 67),(R (R (R Z5144 u38 38) u84 84) u102 102),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2016 71),(R (R Z5728 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z7447 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1204 u56 56),(R (R Z5258 u38 38) u102 102),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5827,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3319,(R Z7735 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z547,(R Z4906 u84 84),Z547,Z547⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5462 u38 38) u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2507,(R Z6587 u44 44),Z2507,Z2507⟩,Z3569⟩,⟨⟨Z771,Z5013,Z771,Z771⟩,⟨Z1732,Z5632,Z1732,Z1732⟩,⟨Z2758,Z7074,Z2758,Z2758⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4515 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5165 u84 84),Z1076,Z1076⟩,⟨(R u120 Z2075 120),(R (R Z5749 u38 38) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3029 57),(R Z7524 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4830 u76 76),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u121 Z1276 121),Z5276,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5855,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3384,Z7781,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4926 u38 38) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),Z5481,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,Z3620⟩,⟨⟨(R Z806 u76 76),Z5037,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1782,(R (R Z5659 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7141 u44 44),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3833⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4628,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1108,(R Z5189 u84 84),Z1108,Z1108⟩,⟨Z2141,Z5774,Z2141,Z2141⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7557 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z5294,Z1373,Z1373⟩,⟨Z2407,(R Z6194 u28 28),Z2407,Z2407⟩,Z3452⟩,⟨⟨Z683,Z4960,Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5504,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6938,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩,⟨⟨(R u65 Z854 65),(R Z5066 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),Z5680,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2856 120),(R Z7211 u44 44),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3874⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4743 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u110 110),(R Z5798 u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3228,(R Z7623 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R Z488 u76 76),(R Z4876 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5437,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2453 u107 107),Z6419,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3521⟩,⟨⟨(R u7 Z723 7),Z4992,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R (R Z5603 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6988 u44 44),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3739⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5119 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1923,(R (R Z5710 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7299,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R (R Z4008 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4237,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5149 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R (R Z5733 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7479 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4778 u76 76),Z334,Z334⟩,⟨Z1210,(R (R Z5262 u38 38) u102 102),Z1210,Z1210⟩,⟨Z2304,Z5834,Z2304,Z2304⟩,⟨Z3326,(R Z7748 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4911 u84 84),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R Z6674 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3575⟩,⟨⟨Z778,Z5019,Z778,Z778⟩,⟨Z1746,Z5641,Z1746,Z1746⟩,⟨(R Z2767 u125 125),Z7084,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4535 u38 38) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R Z5170 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5755 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7528 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5280 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2351 62),Z5862,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3422⟩,⟨⟨Z653,Z4930,Z653,Z653⟩,⟨Z1588,Z5486,Z1588,Z1588⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6897 u44 44),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3642⟩,⟨⟨Z811,Z5042,Z811,Z811⟩,⟨(R Z1814 u67 67),Z5665,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2837,(R Z7163 u44 44),Z2837,Z2837⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4685,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R (R Z5211 u38 38) u102 102),Z1125,Z1125⟩,⟨(R (R Z2159 u44 44) u58 58),Z5779,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4859 u76 76) u107 107),Z440,Z440⟩,⟨Z1388,Z5299,Z1388,Z1388⟩,⟨Z2429,Z6299,Z2429,Z2429⟩,Z3469⟩,⟨⟨(R Z701 u110 110),Z4979,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1638,Z5588,Z1638,Z1638⟩,⟨(R u116 Z2644 116),Z6946,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3710⟩,⟨⟨(R u26 Z866 26),(R Z5089 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u68 Z1862 68),Z5685,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2865,(R Z7244 u44 44),Z2865,Z2865⟩,Z3878⟩⟩,⟨⟨⟨Z294,(R Z4749 u76 76),Z294,Z294⟩,⟨(R u71 Z1165 71),Z5243,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),(R Z5805 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3234 u64 64),(R Z7649 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4882 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1481 93),Z5447,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6447,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3530⟩,⟨⟨(R u71 Z739 71),Z4996,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5609,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,(R Z7000 u28 28),Z2719,Z2719⟩,Z3758⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z5715 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z7322 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4367,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1051 93),(R Z5155 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2035,(R (R Z5738 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7502 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),(R (R Z5267 u38 38) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2318,Z5841,Z2318,Z2318⟩,⟨Z3339,(R Z7753 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z625 u29 29),(R Z4915 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1562,Z5472,Z1562,Z1562⟩,⟨(R u121 Z2535 121),Z6885,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3612⟩,⟨⟨Z787,(R Z5024 u107 107),Z787,Z787⟩,⟨(R Z1760 u102 102),Z5649,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2772,Z7094,Z2772,Z2772⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4547 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R Z5176 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2105,Z5762,Z2105,Z2105⟩,⟨(R u121 Z3048 121),Z7536,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4845 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,Z5285,Z1341,Z1341⟩,⟨(R u62 Z2364 62),(R Z6062 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3434⟩,⟨⟨Z667,Z4935,Z667,Z667⟩,⟨(R u93 Z1592 93),Z5490,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6913 u44 44),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3658⟩,⟨⟨(R u1 Z825 1),Z5052,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R Z2848 u56 56),Z7189,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5215,Z1129,Z1129⟩,⟨Z2164,Z5788,Z2164,Z2164⟩,⟨(R u62 Z3182 62),(R Z7590 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z453,(R Z4864 u76 76),Z453,Z453⟩,⟨Z1392,Z5306,Z1392,Z1392⟩,⟨Z2437,(R Z6362 u28 28),Z2437,Z2437⟩,Z3500⟩,⟨⟨(R u7 Z707 7),Z4983,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z5592,Z1649,Z1649⟩,⟨(R u116 Z2649 116),Z6952,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3716⟩,⟨⟨Z877,(R Z5095 u84 84),Z877,Z877⟩,⟨(R Z1893 u38 38),Z5694,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2907 120),(R (R Z7253 u28 28) u44 44),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5248,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2279,(R Z5816 u107 107),Z2279,Z2279⟩,⟨Z3256,(R (R Z7693 u28 28) u44 44),Z3256,Z3256⟩⟩,⟨⟨Z503,(R Z4888 u76 76),Z503,Z503⟩,⟨(R u93 Z1490 93),Z5452,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6535 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3546⟩,⟨⟨(R u71 Z746 71),(R (R Z5004 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5617 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z7049 u44 44),Z2735,Z2735⟩,Z3763⟩,⟨⟨Z922,(R Z5131 u84 84),Z922,Z922⟩,⟨(R u7 Z1993 7),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z7402,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4163 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5141 u38 38) u84 84) u102 102),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2010 71),(R (R Z5725 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),(R Z7440 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4769 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,Z5253,Z1193,Z1193⟩,⟨(R (R Z2290 u76 76) u107 107),Z5823,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7729 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4900 u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5458 u38 38) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6554 u28 28) u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3564⟩,⟨⟨Z761,(R (R Z5010 u38 38) u102 102),Z761,Z761⟩,⟨Z1712,Z5626,Z1712,Z1712⟩,⟨Z2744,(R Z7064 u44 44),Z2744,Z2744⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4481,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1064 93),(R (R Z5160 u84 84) u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u120 Z2062 120),(R (R Z5745 u38 38) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3020 57),(R Z7518 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5272,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2336,Z5848,Z2336,Z2336⟩,⟨Z3378,(R (R Z7765 u28 28) u44 44),Z3378,Z3378⟩⟩,⟨⟨Z632,Z4922,Z632,Z632⟩,⟨(R Z1579 u29 29),(R Z5477 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2550 121),Z6890,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3617⟩,⟨⟨Z800,Z5032,Z800,Z800⟩,⟨Z1767,(R (R Z5656 u38 38) u102 102),Z1767,Z1767⟩,⟨(R u126 Z2803 126),(R Z7130 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4599 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5182 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z5768,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7545,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,Z5291,Z1369,Z1369⟩,⟨Z2404,(R Z6130 u28 28),Z2404,Z2404⟩,Z3445⟩,⟨⟨(R Z678 u30 30),(R Z4957 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1604,Z5497,Z1604,Z1604⟩,⟨Z2613,Z6927,Z2613,Z2613⟩,Z3689⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1852 116),(R Z5676 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 Z2853 120),Z7206,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3866⟩⟩,⟨⟨⟨Z268,(R (R (R Z4740 u38 38) u76 76) u102 102),Z268,Z268⟩,⟨(R u7 Z1143 7),Z5235,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u110 110),(R Z5794 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3208 126),(R Z7596 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z473,(R (R Z4870 u76 76) u107 107),Z473,Z473⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5432 u38 38) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2450 u107 107),Z6390,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3515⟩,⟨⟨(R u7 Z719 7),Z4989,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u128 128),(R (R Z5600 u38 38) u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6972 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3735⟩,⟨⟨(R u26 Z884 26),(R Z5115 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1920 u102 102),Z5703,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7287 u44 44),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4219 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R (R Z5146 u38 38) u84 84) u102 102),Z971,Z971⟩,⟨(R u71 Z2018 71),(R (R Z5730 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7448 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4774 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2295,Z5828,Z2295,Z2295⟩,⟨Z3321,(R (R Z7737 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4908 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R (R Z5463 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z6614 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨Z774,Z5015,Z774,Z774⟩,⟨(R Z1734 u38 38),Z5636,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2761,Z7075,Z2761,Z2761⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4523 u38 38) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1077,(R Z5166 u84 84),Z1077,Z1077⟩,⟨(R u120 Z2076 120),(R (R Z5752 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3030 57),(R Z7525 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4832 u76 76),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 Z1277 121),(R Z5277 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5856,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3385,(R Z7787 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z644 93),Z4927,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1583 93),Z5482,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2567,Z6894,Z2567,Z2567⟩,Z3632⟩,⟨⟨(R Z807 u76 76),Z5038,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1787,(R (R Z5661 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R Z7148 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z4651,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1113,(R Z5192 u84 84),Z1113,Z1113⟩,⟨Z2143,Z5775,Z2143,Z2143⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7560,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4855 u38 38) u76 76) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,Z5296,Z1374,Z1374⟩,⟨Z2411,(R Z6195 u28 28),Z2411,Z2411⟩,Z3454⟩,⟨⟨Z689,Z4961,Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5505,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6939,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3703⟩,⟨⟨(R u65 Z856 65),(R Z5069 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1858 116),Z5681,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2859 120),Z7212,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3875⟩⟩,⟨⟨⟨Z284,(R Z4745 u76 76),Z284,Z284⟩,⟨(R u7 Z1149 7),Z5240,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z5800 u107 107),Z2204,Z2204⟩,⟨Z3231,(R Z7633 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4877 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1475 93),Z5442,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2454,Z6423,Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u7 Z725 7),(R Z4993 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5604 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2706 116),(R Z6995 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3753⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5120 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,(R (R Z5711 u38 38) u102 102),Z1977,Z1977⟩,⟨(R (R u120 Z2928 120) u128 128),Z7300,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4015 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4239,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5150 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R Z5734 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7483 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4779 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),(R (R Z5263 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨Z3331,(R Z7749 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z599,(R (R Z4912 u84 84) u107 107),Z599,Z599⟩,⟨Z1558,Z5468,Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R Z6690 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨Z779,Z5020,Z779,Z779⟩,⟨Z1752,Z5642,Z1752,Z1752⟩,⟨(R Z2769 u125 125),(R Z7085 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4537 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1089,(R Z5171 u84 84),Z1089,Z1089⟩,⟨(R u57 Z2089 57),(R Z5757 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7530 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R (R Z4840 u76 76) u107 107),Z387,Z387⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5281 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2354 62),Z5871,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3425⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨Z1589,Z5487,Z1589,Z1589⟩,⟨(R (R Z2582 u52 52) u58 58),Z6898,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3644⟩,⟨⟨(R u1 Z814 1),Z5043,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5666,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2838,(R Z7167 u44 44),Z2838,Z2838⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4687,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z5212,Z1126,Z1126⟩,⟨(R (R Z2160 u44 44) u58 58),Z5781,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4860 u76 76),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1389,Z5301,Z1389,Z1389⟩,⟨Z2430,(R Z6310 u28 28),Z2430,Z2430⟩,Z3470⟩,⟨⟨(R Z702 u110 110),(R (R Z4980 u38 38) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1643,(R Z5589 u107 107),Z1643,Z1643⟩,⟨(R u116 Z2645 116),Z6947,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3712⟩,⟨⟨(R u26 Z869 26),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5687,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨Z2866,(R Z7249 u28 28),Z2866,Z2866⟩,Z3879⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4750 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),Z5245,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2213 u44 44),(R Z5806 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3235 u64 64),(R Z7651 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z493,(R Z4883 u76 76),Z493,Z493⟩,⟨(R u93 Z1484 93),Z5448,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6455 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3531⟩,⟨⟨(R u71 Z740 71),Z4998,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5610,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2722,(R Z7018 u44 44),Z2722,Z2722⟩,Z3759⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5128 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5716 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R (R Z7358 u28 28) u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4423,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1053,(R Z5156 u84 84),Z1053,Z1053⟩,⟨(R Z2052 u38 38),(R (R Z5739 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7504,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4804 u76 76) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1224 120),(R Z5268 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2319,Z5842,Z2319,Z2319⟩,⟨Z3341,(R (R Z7755 u28 28) u44 44),Z3341,Z3341⟩⟩,⟨⟨Z626,(R Z4916 u84 84),Z626,Z626⟩,⟨Z1571,(R Z5473 u107 107),Z1571,Z1571⟩,⟨(R u121 Z2538 121),Z6886,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨Z788,(R Z5025 u107 107),Z788,Z788⟩,⟨(R Z1761 u102 102),Z5652,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2777 62),(R Z7097 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4548 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R Z5177 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),Z5763,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),Z7539,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4847 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5286,Z1358,Z1358⟩,⟨(R u62 Z2367 62),Z6078,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3437⟩,⟨⟨(R Z673 u30 30),Z4936,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1594 93),Z5492,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2589 116),Z6918,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3661⟩,⟨⟨(R u65 Z840 65),Z5053,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z5671,Z1819,Z1819⟩,⟨(R Z2849 u56 56),(R Z7192 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5216,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R Z5789 u107 107),Z2166,Z2166⟩,⟨(R u62 Z3191 62),(R Z7591 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4866 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1393,Z5308,Z1393,Z1393⟩,⟨Z2441,(R Z6363 u28 28),Z2441,Z2441⟩,Z3501⟩,⟨⟨(R u7 Z710 7),Z4984,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1654 u128 128),Z5594,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2665,Z6953,Z2665,Z2665⟩,Z3718⟩,⟨⟨(R u26 Z878 26),(R Z5096 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1894 u38 38),Z5696,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2908 120),(R Z7254 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4758 u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5249 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z5817,Z2280,Z2280⟩,⟨Z3257,(R Z7694 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z514,(R Z4889 u76 76),Z514,Z514⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5454 u38 38) u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2485,(R Z6538 u28 28),Z2485,Z2485⟩,Z3547⟩,⟨⟨(R u71 Z748 71),(R (R Z5005 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5618 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,(R Z7058 u28 28),Z2738,Z2738⟩,Z3764⟩,⟨⟨Z926,(R Z5136 u84 84),Z926,Z926⟩,⟨(R u7 Z1995 7),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7408,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4143 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4167 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5142 u38 38) u84 84) u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5726 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R Z7445 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4771 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,Z5254,Z1196,Z1196⟩,⟨(R (R Z2291 u76 76) u107 107),Z5824,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3263 u125 125),(R Z7733 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4903 u76 76),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5459 u38 38) u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6558 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3566⟩,⟨⟨Z768,(R (R Z5011 u38 38) u102 102),Z768,Z768⟩,⟨Z1715,Z5627,Z1715,Z1715⟩,⟨Z2745,Z7068,Z2745,Z2745⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4483,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1067 93),(R (R Z5163 u84 84) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u120 Z2064 120),(R (R Z5746 u38 38) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3021 57),(R Z7522 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4828 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5273,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2339,Z5849,Z2339,Z2339⟩,⟨Z3380,(R Z7772 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z635 93),Z4924,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1580 93),(R Z5479 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2551 121),(R Z6891 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3618⟩,⟨⟨Z804,Z5034,Z804,Z804⟩,⟨Z1768,(R (R Z5657 u38 38) u102 102),Z1768,Z1768⟩,⟨(R u126 Z2807 126),(R Z7132 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3825⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z4619 u107 107),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1105,(R Z5186 u84 84),Z1105,Z1105⟩,⟨(R Z2131 u107 107),Z5770,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7548 u44 44),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4852 u38 38) u76 76) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨Z2405,(R Z6154 u44 44),Z2405,Z2405⟩,Z3446⟩,⟨⟨Z679,Z4958,Z679,Z679⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨Z2632,(R Z6928 u44 44),Z2632,Z2632⟩,Z3690⟩,⟨⟨(R u65 Z851 65),(R (R Z5064 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z5678 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2854 120),Z7207,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3868⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4741 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1145 7),(R (R Z5236 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z5795 u107 107),Z2186,Z2186⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7608 u44 44),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4872 u76 76) u107 107),Z484,Z484⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5434 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2451,(R Z6410 u28 28),Z2451,Z2451⟩,Z3517⟩,⟨⟨(R u7 Z720 7),Z4990,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R Z5601 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6978 u44 44),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3737⟩,⟨⟨Z897,(R (R (R Z5116 u38 38) u84 84) u102 102),Z897,Z897⟩,⟨(R Z1921 u102 102),(R (R (R Z5708 u38 38) u102 102) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7294,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4227,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5147 u38 38) u84 84) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R (R Z5731 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R (R Z7449 u28 28) u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4776 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1206 u56 56),(R (R Z5260 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2296,Z5830,Z2296,Z2296⟩,⟨Z3323,(R Z7743 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4909 u84 84),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R u126 Z1542 126),Z5465,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),(R Z6615 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨Z776,Z5016,Z776,Z776⟩,⟨(R Z1735 u38 38),Z5637,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,Z7077,Z2764,Z2764⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4531 u38 38) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1079,(R Z5167 u84 84),Z1079,Z1079⟩,⟨(R Z2078 u102 102),(R Z5753 u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3031 57),(R Z7526 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4834 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5278 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5858,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3386,Z7822,Z3386,Z3386⟩⟩,⟨⟨Z647,(R Z4928 u107 107),Z647,Z647⟩,⟨Z1585,Z5483,Z1585,Z1585⟩,⟨Z2570,Z6895,Z2570,Z2570⟩,Z3635⟩,⟨⟨(R Z809 u76 76),Z5040,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1788,(R (R Z5662 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2825,Z7149,Z2825,Z2825⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z4659,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1123,Z5209,Z1123,Z1123⟩,⟨Z2154,Z5777,Z2154,Z2154⟩,⟨(R u116 Z3117 116),(R Z7561 u44 44),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,Z5297,Z1376,Z1376⟩,⟨Z2413,(R Z6219 u44 44),Z2413,Z2413⟩,Z3456⟩,⟨⟨Z692,Z4962,Z692,Z692⟩,⟨(R (R Z1630 u30 30) u64 64),Z5508,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2640 116),Z6941,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3707⟩,⟨⟨Z859,(R Z5071 u84 84),Z859,Z859⟩,⟨(R u68 Z1859 68),Z5682,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2860 120),(R Z7217 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3876⟩⟩,⟨⟨⟨Z287,(R Z4746 u76 76),Z287,Z287⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z5801 u107 107),Z2207,Z2207⟩,⟨(R Z3232 u64 64),(R Z7639 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4879 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1476 93),(R (R Z5443 u38 38) u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2458,Z6431,Z2458,Z2458⟩,Z3527⟩,⟨⟨(R u71 Z733 71),Z4994,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),(R (R Z5606 u38 38) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6996 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3754⟩,⟨⟨(R Z913 u84 84),(R Z5121 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5712 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),Z7302,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4025 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R Z5152 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2024,(R (R Z5736 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4780 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R (R Z5264 u38 38) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2313,Z5838,Z2313,Z2313⟩,⟨Z3333,(R (R Z7750 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z620 u29 29),(R Z4913 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1559,Z5469,Z1559,Z1559⟩,⟨(R u57 Z2524 57),(R Z6699 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3610⟩,⟨⟨Z780,(R Z5021 u107 107),Z780,Z780⟩,⟨Z1758,Z5643,Z1758,Z1758⟩,⟨(R Z2770 u125 125),Z7087,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4539 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1092,(R Z5172 u84 84),Z1092,Z1092⟩,⟨(R u57 Z2095 57),(R Z5759 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),Z7532,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4842 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5283 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2358 62),(R Z5939 u44 44),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3427⟩,⟨⟨Z657,Z4932,Z657,Z657⟩,⟨(R u93 Z1590 93),Z5488,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6900,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3645⟩,⟨⟨(R u1 Z817 1),Z5045,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5667,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2839,Z7175,Z2839,Z2839⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4691,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z5213 u107 107),Z1127,Z1127⟩,⟨(R Z2161 u58 58),Z5784,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4862 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1390,Z5302,Z1390,Z1390⟩,⟨Z2431,(R Z6334 u44 44),Z2431,Z2431⟩,Z3472⟩,⟨⟨(R Z703 u110 110),Z4981,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1644,Z5590,Z1644,Z1644⟩,⟨(R u116 Z2646 116),(R Z6949 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3713⟩,⟨⟨(R u26 Z873 26),(R Z5092 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5689,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨Z2877,(R Z7250 u28 28),Z2877,Z2877⟩,Z3880⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4751 u76 76) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),Z5246,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2214 u44 44),(R Z5812 u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3254,(R Z7691 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z497,(R Z4884 u76 76),Z497,Z497⟩,⟨(R u93 Z1485 93),Z5449,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2478 u64 64),(R Z6479 u44 44),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3534⟩,⟨⟨(R u71 Z742 71),(R (R Z5002 u38 38) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5611,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,(R Z7027 u44 44),Z2731,Z2731⟩,Z3760⟩,⟨⟨Z917,(R (R Z5129 u84 84) u107 107),Z917,Z917⟩,⟨(R u7 Z1990 7),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),(R Z7359 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4425 u38 38) u102 102),Z35,Z35⟩,⟨(R u93 Z1054 93),(R (R Z5157 u84 84) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5741 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7508 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4805 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1228 120),Z5269,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2320,Z5843,Z2320,Z2320⟩,⟨Z3372,(R (R Z7759 u28 28) u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z628 93),(R Z4917 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1572,(R Z5474 u107 107),Z1572,Z1572⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩,⟨⟨Z794,Z5029,Z794,Z794⟩,⟨Z1762,(R (R Z5653 u38 38) u102 102),Z1762,Z1762⟩,⟨(R u62 Z2781 62),(R Z7103 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4551 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),(R Z5178 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2117 121),Z5764,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),Z7541,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4848 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),Z5287,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6111,Z2401,Z2401⟩,Z3439⟩,⟨⟨(R Z675 u30 30),Z4953,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1595 93),Z5493,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 Z2599 116),(R Z6922 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3663⟩,⟨⟨(R u65 Z843 65),(R Z5058 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z5673 u107 107),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨(R Z2850 u56 56),(R Z7198 u44 44),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4736 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5218,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z5790 u107 107),Z2171,Z2171⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7592 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4867 u76 76),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1427,Z5309,Z1427,Z1427⟩,⟨Z2443,Z6366,Z2443,Z2443⟩,Z3505⟩,⟨⟨(R u7 Z713 7),Z4985,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1655 u128 128),Z5596,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6955 u44 44),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3719⟩,⟨⟨(R u26 Z879 26),(R Z5097 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1911,Z5697,Z1911,Z1911⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7261 u44 44),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4761 u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5250,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,Z5819,Z2282,Z2282⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7696 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z515,(R Z4890 u76 76),Z515,Z515⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R (R Z5455 u38 38) u102 102) u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2487,(R Z6542 u28 28),Z2487,Z2487⟩,Z3548⟩,⟨⟨(R u71 Z749 71),(R (R Z5006 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5619 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2740,Z7060,Z2740,Z2740⟩,Z3775⟩,⟨⟨Z938,(R (R (R Z5138 u38 38) u84 84) u102 102),Z938,Z938⟩,⟨(R u7 Z1996 7),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7410,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31295 ok31295)
